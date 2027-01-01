// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Vectorizing loops.
//
// A loop that does the same thing to each element of some slices is replaced
// by one that does it to several elements at a time, using vector primops.
// This is done after the induction variables have been reduced and the loops
// rotated, so each address that the loop uses is a parameter that it steps,
// and its test is at the bottom.  For a loop lambda L with parameters z and x
//
//	(letrec ((L (lambda (z x)
//	              (let* ((a (load x)) (b (add a a)))
//	                (store z b)
//	                (if (< x limit) (jump L z+1 x+1) <leave>)))))
//	  ... (jump L z0 x0) ...)
//
// this gives
//
//	(letrec ((L <as before>))
//	  (letrec ((V (lambda (z x count)
//	                (let* ((n (VectorLength count))
//	                       (a (VectorLoad x n))
//	                       (b (VectorAdd a a n)))
//	                  (VectorStore z b n)
//	                  (if (< 0 count-n) (jump V z+n x+n count-n) <leave>)))))
//	    ... (if (and (< x0 limit) <z0 and x0 don't conflict>)
//	            (jump V z0 x0 trips)
//	            (jump L z0 x0)) ...))
//
// where 'trips' is the number of times that L would be done.  There is no
// loop for elements that are left over because the last trip through V uses
// as many lanes as there are elements left.
//
// V does several loads before the first of the stores that L would do
// between them.  This matters only if one of those stores is to where one
// of the loads is from, and which addresses are the same usually isn't known
// until the program is run.  In L the store on one trip changes what is
// loaded on a later one if z is ahead of x, and V does those two together if
// it is ahead by less than the size of a vector.  L is used if so.  If z is
// behind x, or they are the same, then V's loads are still done before the
// stores that change what they load from.  L is also used if the loop
// would be done only once.
//
// To see if a loop can be vectorized, and how, its calls are gone through in
// order, keeping track of what each value will be in the new loop: the same
// for every lane, stepped from one lane to the next, or a vector (see
// VectorStatusT).  What the inputs of a call will be determines how the call
// can be done and what its output will be.  Nothing is changed until the
// whole loop has been gone through.
//
// The statuses of the loop lambda's parameters are needed first, and depend on
// what the jump back passes for them, which is reached last.  They are
// guessed from the calls that compute what is passed, and the guesses are
// checked when the jump is reached.
//
// A parameter can also be a running total that the loop adds to.  In V it is a
// vector of totals, one for each lane, which are added together after the loop.
// This works because the order that integers are added in doesn't matter.  In
//
//	(letrec ((L (lambda (x s)
//	              (let* ((a (load x))
//	                     (t (+ s a)))
//	                (if (< x+1 limit) (jump L x+1 t) <leave, using t>)))))
//	  ... (jump L x0 s0) ...)
//
// V gets a vector of zeros for s, with s0 added to the first lane, and t is
// replaced by the sum of its lanes at the start of <leave>.
//
// Only simple loops are vectorized for now.  There can be no loops,
// conditionals, or jumps in them, there can be only one store, with the loads
// before it and the same size of element for all of them, and every parameter
// must be stepped by a constant, be a total, or not change.  If there is no
// store the elements can have different sizes.

package loop

import (
	"go/constant"
	"go/types"
	"math/bits"
	"slices"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Vectorizes the innermost loops in 'top', a procedure, and in the
// procedures in it, where that is possible.  Returns true if anything was
// changed, in which case 'top' needs to be resimplified.  'intType' and
// 'uintType' are the back end's types for 64-bit integers, signed and
// unsigned.
//
// The loops are found again after each one that is vectorized only
// because that adds and moves calls, and finding a loop's exits needs
// to know which block every call is in.
func VectorizeLoops(top *CallNodeT, intType types.Type, uintType types.Type) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		// The original loops, which aren't to be done again.
		scalars := util.NewSet[*CallNodeT]()
		for {
			blocks, headers := FindLoopBlocks(proc, makeLoopBlock)
			change := false
			for _, loop := range headers {
				if scalars.Contains(loop.Start) {
					continue
				}
				vector := loop.findVectorLoop()
				if vector == nil {
					continue
				}
				vector.intType = intType
				vector.uintType = uintType
				scalar := vector.vectorize(blocks)
				if scalar != nil {
					scalars.Add(scalar)
				}
				change = true
				break // 'blocks' is now out of date
			}
			if !change {
				break
			}
		}
	}
	return !top.IsSimplified()
}

// A loop that is being vectorized.
type vectorLoopT struct {
	loop *loopBlockT
	test *loopTestT
	// The status of each variable that is bound in the part of the loop that
	// has been gone through.
	statuses map[*VariableT]VectorStatusT
	// The calls to vectorize, in the order in which they were reached.
	calls []plannedCallT
	// The calls whose outputs are NextValues.
	steppers []*CallNodeT
	// The largest number of lanes, which is the same for all of 'calls'.
	lanes int
	// The address that the loop stores to is one of the loop lambda's
	// parameters.  This is which one, or -1 if the store hasn't been reached.
	storeParameterIndex int
	// These are the indexes of the loops's parameters that are
	// addresses that the loop loads from.  removeKnownLoads then
	// removes those that are known not to conflict with the store
	// performed in the loop.  The rest are compared with the store's
	// address each time the loop is entered, as they may conflict and
	// require that the non-vectorized loop be used.
	loadParameterIndexes []int
	// Set by VectorizeLoops.
	intType  types.Type
	uintType types.Type
}

// A call that is to be vectorized, and how to do it.
type plannedCallT struct {
	call       *CallNodeT
	vectorCall *VectorCallT
}

// How to vectorize the loop, or nil if it can't be.
func (loop *loopBlockT) findVectorLoop() *vectorLoopT {
	lambda := loop.Start
	if 0 < len(loop.LoopChildren) || LambdaBinding(lambda) == nil ||
		len(lambda.Parent().Inputs) != 1 {

		return nil
	}
	vector := &vectorLoopT{
		loop:                loop,
		statuses:            map[*VariableT]VectorStatusT{},
		storeParameterIndex: -1,
	}
	tests := loop.findTests()
	index := slices.IndexFunc(tests, vector.canCount)
	if index == -1 {
		return nil
	}
	vector.test = tests[index]
	if !(vector.planParameters() && vector.planCalls(lambda.Next[0]) &&
		0 < len(vector.calls) && vector.removeKnownLoads()) {

		return nil
	}
	return vector
}

// Guesses the statuses of the loop lambda's parameters from what the jump back
// passes for them.  Any that isn't the parameter itself plus a constant is
// guessed to be a total.  Returns false if there is one that has no status.
func (vector *vectorLoopT) planParameters() bool {
	jump := vector.loop.BackEdges[0].End
	for i, param := range vector.loop.Start.Outputs {
		if param == nil {
			return false
		}
		base, step, isInt := splitOffset(jump.Inputs[i+1])
		if !(isInt && base == param) {
			vector.statuses[param] = VectorStatusT{Kind: TotalValue, Total: param}
		} else if step == 0 {
			vector.statuses[param] = VectorStatusT{Kind: UniformValue}
		} else {
			vector.statuses[param] = VectorStatusT{Kind: SteppedValue, Step: step}
		}
	}
	return true
}

// Goes through 'call' and the calls after it, as far as the jump back and the
// calls that are no longer in the loop.  Returns false if the loop can't be
// vectorized.
//
// The only conditional that is allowed for now is the one that counts the
// trips.  The other ones might go different ways for different lanes.  The only
// calls allowed after it in the loop are those that step the parameters.  Any
// others aren't done on the last trip, and in the new loop the last trip would
// have to do them for all but the last of its lanes.
func (vector *vectorLoopT) planCalls(call *CallNodeT) bool {
	if !IsInLoop(call.Block.(*loopBlockT), vector.loop) {
		return vector.canLeaveTo(call)
	}
	switch len(call.Next) {
	case 0:
		return vector.planJump(call)
	case 1:
		return (vector.planStepper(call) ||
			vector.planCall(call)) &&
			vector.planCalls(call.Next[0])
	default:
		count := len(vector.calls)
		return call == vector.test.call && Every(vector.planCalls, call.Next) &&
			len(vector.calls) == count
	}
}

// Returns false if 'jump', which is in the loop, keeps it from being
// vectorized.  For now the only jump that is allowed is the one back to the
// start.  Any other would be to a lambda that is bound in the loop, whose
// parameters' statuses would come from all of the jumps to it.  Its calls
// would be gone through once the last of those had been reached.
func (vector *vectorLoopT) planJump(jump *CallNodeT) bool {
	return CalledLambda(jump) == vector.loop.Start && vector.matchesStart(jump)
}

// The status of 'node', an input of a call in the loop.
func (vector *vectorLoopT) status(node NodeT) VectorStatusT {
	if vector.loop.isBoundOutside(node) {
		return VectorStatusT{Kind: UniformValue}
	}
	ref, isRef := node.(*ReferenceNodeT)
	if !isRef {
		return VectorStatusT{} // a lambda
	}
	return vector.statuses[ref.Variable]
}

// If 'call' adds a parameter's step to it, sets the status of its output.
// Returns false if it doesn't.
func (vector *vectorLoopT) planStepper(call *CallNodeT) bool {
	step, isAdded := addedConstant(call)
	stepped := VectorStatusT{Kind: SteppedValue, Step: step}
	if !(isAdded && vector.status(call.Inputs[0]) == stepped) {
		return false
	}
	vector.statuses[call.Outputs[0]] = VectorStatusT{Kind: NextValue, Step: step}
	vector.steppers = append(vector.steppers, call)
	return true
}

// If 'call' can be vectorized, records how and sets the status of its output.
// Returns false if it can't be.
func (vector *vectorLoopT) planCall(call *CallNodeT) bool {
	vectorCall := VectorCall(call, Map(vector.status, call.Inputs))
	if vectorCall == nil {
		return false
	}
	if len(vector.calls) == 0 {
		vector.lanes = vectorCall.Lanes
	} else if vectorCall.Lanes != vector.lanes {
		return false
	}
	if !(vectorCall.AddressIndex == -1 ||
		vector.planAddress(call, vectorCall.AddressIndex)) {

		return false
	}
	status := VectorStatusT{Kind: VectorValue}
	if vectorCall.TotalIndex != -1 {
		status = vector.status(call.Inputs[vectorCall.TotalIndex])
	}
	for _, output := range call.Outputs {
		vector.statuses[output] = status
	}
	vector.calls = append(vector.calls, plannedCallT{call, vectorCall})
	return true
}

// Adds the address that is input 'i' of 'call', a load or a store, to
// those that have been reached.  Returns false if the address isn't a
// parameter, or if 'call' follows the store, whether it is a load or another
// store.
func (vector *vectorLoopT) planAddress(call *CallNodeT, i int) bool {
	index := slices.Index(vector.loop.Start.Outputs, call.InputVariable(i))
	if index == -1 || vector.storeParameterIndex != -1 {
		return false
	}
	if call.SideEffects()&WritesState != 0 {
		vector.storeParameterIndex = index
	} else if !slices.Contains(vector.loadParameterIndexes, index) {
		vector.loadParameterIndexes = append(vector.loadParameterIndexes, index)
	}
	return true
}

// Whether 'arm', which leaves the loop, and the calls after it use only those
// values from the loop that will be the same after the last trip through the
// new loop as they were after the last one through the original.  A
// SteppedValue isn't, as that is now the value for the last trip's first lane.
// A total is once its lanes have been added together, but only if it is what
// would be passed to the next trip, as otherwise it has some of what was added
// on the last trip, for all of the lanes, and not the rest.
func (vector *vectorLoopT) canLeaveTo(arm *CallNodeT) bool {
	return Every(func(vart *VariableT) bool {
		status, isInLoop := vector.statuses[vart]
		if !isInLoop {
			return true
		}
		switch status.Kind {
		case UniformValue, NextValue:
			return true
		case TotalValue:
			return vart == vector.nextTotal(status.Total)
		}
		return false
	}, FreeVariables(arm))
}

// The variable that the jump back passes for 'param', a parameter that is a
// total.
func (vector *vectorLoopT) nextTotal(param *VariableT) *VariableT {
	index := slices.Index(vector.loop.Start.Outputs, param)
	return vector.loop.BackEdges[0].End.InputVariable(index + 1)
}

// Whether what 'jump', the jump back, passes for the loop lambda's parameters
// agrees with the statuses that were guessed for them.
func (vector *vectorLoopT) matchesStart(jump *CallNodeT) bool {
	for i, param := range vector.loop.Start.Outputs {
		arg := jump.Inputs[i+1]
		status := vector.statuses[param]
		if status.Kind == UniformValue {
			if !IsVarReferenceNode(arg, param) {
				return false
			}
			continue
		}
		if status.Kind == TotalValue {
			// The total has to be this parameter's own and not another's.
			if vector.status(arg) != status {
				return false
			}
			continue
		}
		base, _, _ := splitOffset(arg)
		next := VectorStatusT{Kind: NextValue, Step: status.Step}
		if !(base == param && vector.status(arg) == next) {
			return false
		}
	}
	return true
}

// The number of bytes that parameter 'i', an address that the loop loads from or
// stores to, goes up by on each trip through the original loop.
func (vector *vectorLoopT) addressStep(i int) int64 {
	return vector.statuses[vector.loop.Start.Outputs[i]].Step
}

// The number of bytes in the vector that is stored.
func (vector *vectorLoopT) storeSize() int64 {
	return vector.addressStep(vector.storeParameterIndex) * int64(vector.lanes)
}

// Whether 'test' can be used to count the loop's trips.  An integer that is
// tested must be signed and go up or down by one, as then it can't wrap
// around before it gets to the limit.  Addresses are assumed not to wrap
// around (see test_replacement.go), and the size of their steps has to be a
// power of two to avoid a division.
func (vector *vectorLoopT) canCount(test *loopTestT) bool {
	if !vector.loop.canGroup(test) {
		return false
	}
	size := max(test.step, -test.step)
	limitType := ValueType(test.limit())
	_, isInteger := limitType.(IntegerTypeT)
	if isInteger {
		return size == 1 && isSigned(limitType)
	}
	return size&(size-1) == 0
}

// Removes from loadParameterIndexes the addresses whose distance from
// the store's is known and is one where the new loop can be used.
// Returns false if there is one where it can't be, or one that isn't
// stepped by the same amount as the store's.  The distances are only
// checked for the first trip.  When a load's address and the store's are
// stepped by the same amount, the distance between them is the same on
// every trip, so checking the first one is enough.
func (vector *vectorLoopT) removeKnownLoads() bool {
	if vector.storeParameterIndex == -1 {
		vector.loadParameterIndexes = nil
		return true
	}
	unknown := []int{}
	store := vector.loop.entryArgument(vector.storeParameterIndex)
	for _, index := range vector.loadParameterIndexes {
		if vector.addressStep(index) != vector.addressStep(vector.storeParameterIndex) {
			return false
		}
		load := vector.loop.entryArgument(index)
		isKnown := index == vector.storeParameterIndex
		ahead := int64(0) // how far the store is ahead of the load
		if !isKnown && load != nil && store != nil {
			ahead, isKnown = distance(load, store)
		}
		if !isKnown {
			unknown = append(unknown, index)
		} else if 0 < ahead && ahead < vector.storeSize() {
			return false
		}
	}
	vector.loadParameterIndexes = unknown
	return true
}

// Whether the new loop can be used every time the loop is entered, with nothing
// to test first.  The original loop is then not needed.
func (vector *vectorLoopT) isAlwaysUsed() bool {
	return vector.test.trips != 0 && len(vector.loadParameterIndexes) == 0
}

// Vectorizes the loop.  Its lambda is used for the new loop, and the lambda
// for a copy of the original is returned, or nil if there is no need for one.
// 'blocks' has all of the blocks in the loop's procedure, as FindLoopBlocks
// returns them.
func (vector *vectorLoopT) vectorize(blocks []*loopBlockT) *CallNodeT {
	loop := vector.loop
	lambda := loop.Start
	loop.moveExits(loop.findExits(blocks))

	var scalar *CallNodeT
	var scalarVar *VariableT
	if !vector.isAlwaysUsed() {
		scalar = CopyNodeTree(lambda).(*CallNodeT)
		scalarVar = MakeVariable(lambda.Name, nil)
		scalarJump := jumpIn(LambdaBinding(lambda), scalar)
		ReplaceInput(scalarJump.Inputs[0], MakeReferenceNode(scalarVar))
		letrec := MakeCall(LookupPrimop("letrec"), []*VariableT{scalarVar})
		letrec.Inputs = make([]NodeT, 1)
		InsertCallParent(lambda.Parent(), letrec)
		AttachLambda(letrec, 0, scalar)
		MarkChanged(letrec)
	}

	// The entries use copies of the steppers, so they are done first.
	for _, entry := range loop.Entries {
		vector.enter(entry.End, scalarVar)
	}
	vector.changeLoop()
	return scalar
}

// The type of 'param', a parameter that is a total, in the new loop.
func (vector *vectorLoopT) totalType(param *VariableT) types.Type {
	next := vector.nextTotal(param)
	index := slices.IndexFunc(vector.calls, func(planned plannedCallT) bool {
		return planned.call == next.Binder
	})
	return vector.calls[index].vectorCall.OutputType
}

// Changes the loop to be the vector version.
func (vector *vectorLoopT) changeLoop() {
	loop := vector.loop
	lambda := loop.Start
	jump := loop.BackEdges[0].End

	// The totals become vectors, and the calls after the loop use the sums of
	// their lanes.
	for _, param := range lambda.Outputs {
		if vector.statuses[param].Kind != TotalValue {
			continue
		}
		next := vector.nextTotal(param)
		leaving := vector.test.call.Next[1-vector.test.armIndex]
		sum := ReplaceReferences(leaving, []*VariableT{next})[0]
		if 0 < len(sum.Refs) {
			add := MakeCall(LookupPrimop("VectorSum"), []*VariableT{sum},
				MakeReferenceNode(next), vector.makeInt(int64(vector.lanes)))
			add.SetSource(leaving.Source())
			InsertCallParent(leaving, add)
		}
		param.Type = vector.totalType(param)
	}

	count := MakeVariable("count", vector.intType)
	count.Binder = lambda
	lambda.Outputs = append(lambda.Outputs, count)
	length := insertCall(lambda.Next[0], "VectorLength", "length", vector.intType,
		MakeReferenceNode(count))

	for _, planned := range vector.calls {
		call := planned.call
		call.Primop = planned.vectorCall.Primop
		for _, output := range call.Outputs {
			output.Type = planned.vectorCall.OutputType
		}
		if 0 < planned.vectorCall.TotalIndex {
			total := DetachInput(call.Inputs[planned.vectorCall.TotalIndex])
			RemoveNullInputs(call, len(call.Inputs)-1)
			InsertInput(call, 0, total)
		}
		InsertInput(call, len(call.Inputs), MakeReferenceNode(length))
		MarkChanged(call)
	}
	// Each stepper adds or subtracts a constant, or that times an element
	// size.
	for _, stepper := range vector.steppers {
		step, _ := literalWord(stepper.Inputs[1])
		amount := length
		if step != 1 {
			amount = insertCall(stepper, "*", "step", vector.intType,
				MakeReferenceNode(length), vector.makeInt(step))
		}
		ReplaceInput(stepper.Inputs[1], MakeReferenceNode(amount))
	}

	end := vector.test.call
	left := insertCall(end, "-", "count", vector.intType,
		MakeReferenceNode(count), MakeReferenceNode(length))
	addJumpInput(jump, MakeReferenceNode(left))
	test := MakeCall(end.Primop, nil, vector.makeInt(0), MakeReferenceNode(left))
	test.SetSource(end.Source())
	test.Next = make([]*CallNodeT, 2)
	AttachNext(test, DetachNext(end.Next[vector.test.armIndex]), 0)
	AttachNext(test, DetachNext(end.Next[1-vector.test.armIndex]), 1)
	ReplaceNext(end, test)
}

// 'jump' is a jump to the loop from outside it.  Adds the number of trips to
// its arguments, and puts tests before it that jump to 'scalarVar' instead if
// the vector loop can't be used, or if there is only one trip.
func (vector *vectorLoopT) enter(jump *CallNodeT, scalarVar *VariableT) {
	test := vector.test
	var toScalar *CallNodeT // a jump to the original loop, if that is needed
	if scalarVar != nil {
		toScalar = CopyNodeTree(jump).(*CallNodeT)
		ReplaceInput(toScalar.Inputs[0], MakeReferenceNode(scalarVar))
	}
	if test.trips != 0 {
		addJumpInput(jump, vector.makeInt(int64(test.trips)))
	} else {
		first := vector.firstTested(jump)
		inputs := make([]NodeT, 2)
		inputs[test.testedIndex] = first
		inputs[1-test.testedIndex] = CopyNodeTree(test.limit())
		isOneTrip := MakeCall(test.call.Primop, nil, inputs...)
		insertTest(jump, isOneTrip, test.armIndex, toScalar)
		addJumpInput(jump, vector.countTrips(jump, first))
	}
	// The store must not be ahead of any load by from one byte to one less
	// than the size of a vector.  Subtracting one from the distance and
	// comparing it unsigned does both ends of that at once.
	for _, load := range vector.loadParameterIndexes {
		ahead := insertCall(jump, "pointerDifference", "ahead", vector.uintType,
			CopyNodeTree(jump.Inputs[vector.storeParameterIndex+1]),
			CopyNodeTree(jump.Inputs[load+1]))
		less := insertCall(jump, "-", "ahead", vector.uintType,
			MakeReferenceNode(ahead),
			MakeLiteral(constant.MakeInt64(1), vector.uintType))
		conflicts := MakeCall(test.call.Primop, nil,
			MakeReferenceNode(less),
			MakeLiteral(constant.MakeInt64(vector.storeSize()-1), vector.uintType))
		insertTest(jump, conflicts, 1, CopyNodeTree(toScalar).(*CallNodeT))
	}
	if test.trips != 0 && toScalar != nil {
		Erase(toScalar) // only copies of it were used
	}
	for i, param := range vector.loop.Start.Outputs {
		if vector.statuses[param].Kind == TotalValue {
			vector.enterTotal(jump, i+1, param)
		}
	}
}

// 'jump' is a jump to the loop from outside it that passes the start of a total
// for 'param', as its input 'i'.  Replaces that with a vector that has it in the
// first lane and zeros in the others.
func (vector *vectorLoopT) enterTotal(jump *CallNodeT, i int, param *VariableT) {
	start := CopyNodeTree(jump.Inputs[i])
	vectorType := vector.totalType(param)
	zero := MakeLiteral(constant.MakeInt64(0), param.Type)
	totals := insertCall(jump, "VectorSplat", param.Name, vectorType,
		zero, vector.makeInt(int64(vector.lanes)))
	value, isInt := literalWord(start)
	if !(isInt && value == 0) {
		totals = insertCall(jump, "VectorAccumulate", param.Name, vectorType,
			MakeReferenceNode(totals), start, vector.makeInt(1))
	}
	ReplaceInput(jump.Inputs[i], MakeReferenceNode(totals))
}

// The value that the loop's test compares with its limit on the first trip
// after 'jump'.
func (vector *vectorLoopT) firstTested(jump *CallNodeT) NodeT {
	index := vector.test.paramIndex
	start := CopyNodeTree(jump.Inputs[index+1])
	if vector.test.offset == 0 {
		return start
	}
	stepper := vector.test.call.InputVariable(vector.test.testedIndex).Binder
	output := MakeVariableLike(stepper.Outputs[0])
	InsertCallParent(jump, MakeCall(stepper.Primop, []*VariableT{output},
		start, CopyNodeTree(stepper.Inputs[1])))
	return MakeReferenceNode(output)
}

// The number of trips there are after 'jump', computed just before it.
// 'first' is the value that the loop's test compares with its limit on the
// first trip, and the test is known to go on in the loop then.  The number is
// one for that trip plus one for each step that it takes to get from 'first'
// to the limit, including a last one that goes past it.  For a step of s
// and a distance of d this is
//
//	1 + ceiling(d/s) = floor((d + 2*s - 1) / s)
func (vector *vectorLoopT) countTrips(jump *CallNodeT, first NodeT) NodeT {
	test := vector.test
	size := max(test.step, -test.step)
	high, low := CopyNodeTree(test.limit()), CopyNodeTree(first)
	if test.step < 0 {
		high, low = low, high
	}
	subtract := "pointerDifference"
	_, isInteger := ValueType(high).(IntegerTypeT)
	if isInteger {
		subtract = "-"
	}
	span := insertCall(jump, subtract, "span", vector.intType, high, low)
	trips := insertCall(jump, "+", "trips", vector.intType,
		MakeReferenceNode(span), vector.makeInt(2*size-1))
	if size != 1 {
		trips = insertCall(jump, ">>", "trips", vector.intType,
			MakeReferenceNode(trips),
			vector.makeInt(int64(bits.TrailingZeros64(uint64(size)))))
	}
	return MakeReferenceNode(trips)
}

func (vector *vectorLoopT) makeInt(value int64) NodeT {
	return MakeLiteral(constant.MakeInt64(value), vector.intType)
}

// Inserts a call to the primop named 'primopName' just before 'before'.
// Returns its output, a new variable.
func insertCall(
	before *CallNodeT,
	primopName string,
	outputName string,
	outputType types.Type,
	inputs ...NodeT,
) *VariableT {
	output := MakeVariable(outputName, outputType)
	call := MakeCall(LookupPrimop(primopName), []*VariableT{output}, inputs...)
	call.SetSource(before.Source())
	InsertCallParent(before, call)
	return output
}

// Puts 'test', a conditional, just before 'before', which becomes its arm
// 'index'.  The other arm is 'other'.
func insertTest(before *CallNodeT, test *CallNodeT, index int, other *CallNodeT) {
	parent := before.Parent()
	beforeIndex := before.Index()
	DetachNext(before)
	test.SetSource(before.Source())
	test.Next = make([]*CallNodeT, 2)
	AttachNext(test, before, index)
	AttachNext(test, other, 1-index)
	AttachNext(parent, test, beforeIndex)
	MarkChanged(test)
}
