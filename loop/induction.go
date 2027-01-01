// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Strength reduction of induction variables.
//
// The loops are those that FindLoopBlocks finds, each of which starts
// with a jump lambda.  One of the lambda's parameters is an induction
// variable if each jump back passes it plus a constant, as for 'i' in
// 'for i := 0; i < n; i++'.  A value computed in the loop that is a
// linear function of 'i', a coefficient times 'i' plus a value, neither of
// which changes in the loop, can be kept in a new parameter of the loop
// instead of being computed from 'i' each time.  The jumps into the loop
// pass the value for the 'i' that they pass, and the jumps back pass the
// parameter plus the coefficient times their step.  For example, the
// address of s[i] becomes a pointer that goes up by the element size, and
// that of s[i*n] one that goes up by n times the element size.
//
// The value is replaced everywhere in the loop lambda, including after
// the loop exits, where the parameter is still the value for the last
// 'i'.  Primops say how their calls compute values with expressions (see
// ExpressionPrimopT), so this doesn't depend on the back end.  The
// linear values come from calls that are pure arithmetic, and their
// leaves are literals, 'i', and values bound outside the loop.
//
// Only innermost loops, which have no loops in them, are done.  The
// calls that compute the values are left for the simplifier to remove,
// which it does once they are no longer used.  If the only remaining uses
// of 'i' are the loop's tests of it and its increments, the tests are
// replaced by tests of one of the new parameters (see
// test_replacement.go), so that 'i' is no longer needed.

package loop

import (
	"go/constant"
	"go/types"
	"slices"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Reduces the induction variables in the innermost loops in 'top', a
// procedure, and in the procedures in it.  Returns true if anything was
// changed, in which case 'top' needs to be resimplified.
func ReduceInductionVariables(top *CallNodeT) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		for _, loop := range innermostLoops(proc) {
			for i := range len(loop.Start.Outputs) {
				induction := loop.findInduction(i)
				if induction != nil {
					for induction.findAndReduceLinear(proc) {
					}
					if induction.reduced != nil {
						induction.replaceTests()
					}
				}
			}
		}
	}
	return !top.IsSimplified()
}

// The headers of the loops in 'proc', a proc lambda, that have no loops in
// them, as FindLoopBlocks finds them.
func innermostLoops(proc *CallNodeT) []*loopBlockT {
	loops := []*loopBlockT{}
	for _, loop := range findLoops(proc) {
		if len(loop.LoopChildren) == 0 {
			loops = append(loops, loop)
		}
	}
	return loops
}

// The headers of the loops in 'proc', a proc lambda, as FindLoopBlocks
// finds them.
func findLoops(proc *CallNodeT) []*loopBlockT {
	_, headers := FindLoopBlocks(proc, makeLoopBlock)
	return headers
}

// What is known about an induction variable while its loop is reduced.
type inductionT struct {
	loop       *loopBlockT // the loop's header
	variable   *VariableT
	steps      []int64                 // the step on each of loop.BackEdges
	increments util.SetT[*CallNodeT]   // the calls that add the steps
	stepper    PrimopT                 // the primop of one of 'increments'
	subtracts  bool                    // whether 'stepper' subtracts
	linears    map[*VariableT]*linearT // these are linear functions of 'variable'
	reduced    *reducedT               // the reduced value with the shortest chain, or nil
}

// A value that has been reduced: 'param', the new parameter of the loop
// lambda that holds it, 'chain', the calls that computed it from the
// induction variable i (see chain), and 'coefficient', the x in the
// x*i + y that it is, which is a constant.  Values whose coefficients
// aren't constants are reduced, but aren't kept here.  These are for
// replacing the loop's tests, which needs to know whether x is positive
// or negative, and that it isn't zero.
type reducedT struct {
	param       *VariableT
	chain       []*CallNodeT
	coefficient int64
}

// A linear function of the induction variable i, x*i + y, where neither x
// nor y changes in the loop and x is 'coefficient'.  If 'isConstant' is
// true then x is zero and y is 'value'.  Otherwise y is not known.
//
// Usually y isn't known at compile time.  It is computed from values
// bound outside the loop, such as a slice's data pointer, and the pass
// doesn't need it: the jumps into the loop compute the reduced value's
// first value by copying the calls that compute it, and the jumps back
// add x times their step.  y is needed only when it is the multiplier in
// a multiplication or the count in a shift, so a y that is a literal, or
// that is computed from literals, is kept.
type linearT struct {
	coefficient coefficientT
	isConstant  bool
	value       int64
}

// The coefficient of the induction variable in a linear function:
// 'constant', if 'factor' is nil, and otherwise 'constant' times 'factor',
// a variable bound outside the loop.  'multiply' is the call in the loop
// that multiplied a linear function of the induction variable, often just
// the variable itself, by 'factor'.  It is nil if 'factor' is.
// If 'constant' is zero the others are nil.
type coefficientT struct {
	constant int64
	factor   *VariableT
	multiply *CallNodeT
}

func (coefficient coefficientT) isZero() bool {
	return coefficient.constant == 0
}

// 'coefficient' times 'k'.
func (coefficient coefficientT) times(k int64) coefficientT {
	coefficient.constant *= k
	if coefficient.constant == 0 {
		return coefficientT{}
	}
	return coefficient
}

// The sum of 'x' and 'y', and whether it is a coefficientT.  It isn't if
// neither is zero and they have different factors.
func (x coefficientT) plus(y coefficientT) (coefficientT, bool) {
	switch {
	case x.isZero():
		return y, true
	case y.isZero():
		return x, true
	case x.factor != y.factor:
		return coefficientT{}, false
	}
	x.constant += y.constant
	return x.times(1), true // times() checks for zero
}

// The loop lambda's i'th parameter as an induction variable, or nil if
// it isn't one: each jump back passes it plus or minus a literal, or
// passes it unchanged, and at least one doesn't pass it unchanged.
func (loop *loopBlockT) findInduction(i int) *inductionT {
	vart := loop.Start.Outputs[i]
	induction := &inductionT{
		loop:       loop,
		variable:   vart,
		steps:      make([]int64, len(loop.BackEdges)),
		increments: util.NewSet[*CallNodeT](),
	}
	for j, back := range loop.BackEdges {
		arg := back.End.InputVariable(i + 1)
		if arg == nil {
			return nil // a literal
		}
		if arg == vart {
			continue // steps[j] defaults to zero
		}
		increment := arg.Binder
		if increment == nil {
			return nil
		}
		expression, _ := CallExpression(increment)
		if !((expression == AddExpression || expression == SubtractExpression) &&
			increment.InputVariable(0) == vart) {

			return nil
		}
		step, isLiteral := literalInt(increment.Inputs[1])
		if !isLiteral {
			return nil
		}
		induction.subtracts = expression == SubtractExpression
		if induction.subtracts {
			step = -step
		}
		induction.steps[j] = step
		induction.increments.Add(increment)
		induction.stepper = increment.Primop
	}
	if induction.stepper == nil {
		return nil // loop invariant
	}
	return induction
}

// The value of 'node' if it is an integer literal that fits in an int64.
func literalInt(node NodeT) (int64, bool) {
	literal, isLiteral := node.(*LiteralNodeT)
	if !isLiteral {
		return 0, false
	}
	value, isConstant := literal.Value.(constant.Value)
	if !isConstant || value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(value)
}

// ----------------------------------------------------------------
// Finds a call in the loop that computes a linear function of the
// induction variable, with a nonzero coefficient, that is used other than
// by more linear arithmetic, and that the jumps back can step, and
// reduces it (see reduce).  The jumps back step the value with a copy of
// the call itself (see stepInputs) or, if the value has the induction
// variable's type, with a copy of one of the calls that step the
// induction variable.  Returns false if there is no such call.
//
// A value with a nonzero coefficient is computed from the induction
// variable by linear arithmetic, so the candidates are found by following
// the uses of the induction variable through the calls that are linear.
// Calls in proc lambdas in the loop are left alone, as they may be
// called fewer times than the loop is run.
func (induction *inductionT) findAndReduceLinear(proc *CallNodeT) bool {
	induction.linears = map[*VariableT]*linearT{}
	seen := util.NewSet[*VariableT]()
	pending := []*VariableT{induction.variable}
	for i := 0; i < len(pending); i++ {
		for _, ref := range pending[i].Refs {
			call := ref.Parent()
			if induction.increments.Contains(call) ||
				!hasExpression(call) ||
				seen.Contains(call.Outputs[0]) ||
				EnclosingProc(call) != proc {

				continue
			}
			value := call.Outputs[0]
			linear := induction.linearVariable(value)
			if linear == nil {
				continue
			}
			if !linear.coefficient.isZero() && induction.hasNonlinearUse(value) {
				a, b, isSelfStepped := induction.stepInputs(call)
				if isSelfStepped || value.Type == induction.variable.Type {
					induction.reduce(induction.loop, call, linear.coefficient, a,
						b, isSelfStepped)
					return true
				}
			}
			seen.Add(value)
			pending = append(pending, value)
		}
	}
	return false
}

// Whether any of the uses of 'vart' is other than by a call whose output
// is also linear.
func (induction *inductionT) hasNonlinearUse(vart *VariableT) bool {
	for _, ref := range vart.Refs {
		user := ref.Parent()
		if !hasExpression(user) || induction.linearVariable(user.Outputs[0]) == nil {
			return true
		}
	}
	return false
}

// Whether 'call' has an expression (see ExpressionPrimopT).
func hasExpression(call *CallNodeT) bool {
	expression, _ := CallExpression(call)
	return expression != NoExpression
}

// The inputs of 'call', a target, that are changed to step it: the call
// computes a + b, a - b, or a + b*k, where 'a' doesn't change in the loop
// and 'b' is a linear function of the induction variable.  Each jump back
// passes a copy of the call with 'a' replaced by the target's parameter
// and 'b' by coefficient(b)*step (see reduce).  Returns the
// indexes of 'a' and 'b' and whether the call has that form.
func (induction *inductionT) stepInputs(call *CallNodeT) (int, int, bool) {
	expression, _ := CallExpression(call)
	a, b := 0, 1
	switch expression {
	case AddExpression:
		if !induction.isLoopInvariant(call.Inputs[a]) {
			a, b = b, a // a + b is b + a
		}
	case SubtractExpression, ScaledAddExpression:
	default:
		return 0, 0, false
	}
	if induction.isLoopInvariant(call.Inputs[a]) {
		return a, b, true
	} else {
		return 0, 0, false
	}
}

// Whether 'node' doesn't change in the loop.  It is true only for values
// that are linear functions of the induction variable with a zero
// coefficient, so it is false for some values that don't change, such
// as a loop parameter that every jump back passes unchanged or a call
// without an expression whose inputs don't change.
func (induction *inductionT) isLoopInvariant(node NodeT) bool {
	linear := induction.linearNode(node)
	return linear != nil && linear.coefficient.isZero()
}

// Whether 'node' is a literal or a variable bound outside the call that
// binds the loop lambda, which is the loop lambda's parent.  Such a
// variable doesn't change in the loop and is in scope just before that
// call.
func (loop *loopBlockT) isBoundOutside(node NodeT) bool {
	switch node := node.(type) {
	case *LiteralNodeT:
		return true
	case *ReferenceNodeT:
		binder := node.Variable.Binder
		return binder == nil || !IsAncestor(binder, loop.Start.Parent())
	}
	return false
}

// 'node' as a linear function of the induction variable, or nil if it
// isn't one.
func (induction *inductionT) linearNode(node NodeT) *linearT {
	switch node := node.(type) {
	case *LiteralNodeT:
		value, isInt := literalInt(node)
		if isInt {
			return &linearT{isConstant: true, value: value}
		}
		return &linearT{}
	case *ReferenceNodeT:
		return induction.linearVariable(node.Variable)
	}
	return nil
}

// 'vart' as a linear function of the induction variable, or nil if it
// isn't one.
func (induction *inductionT) linearVariable(vart *VariableT) *linearT {
	if vart == induction.variable {
		return &linearT{coefficient: coefficientT{constant: 1}}
	}
	binder := vart.Binder
	if binder == nil || !IsAncestor(binder, induction.loop.Start) {
		return &linearT{}
	}
	linear, isKnown := induction.linears[vart]
	if isKnown {
		return linear
	}
	linear = induction.evaluate(binder)
	induction.linears[vart] = linear
	return linear
}

// The value of 'call' as a linear function of the induction variable,
// or nil if it isn't one.
func (induction *inductionT) evaluate(call *CallNodeT) *linearT {
	expression, k := CallExpression(call)
	if expression == NoExpression {
		return nil
	}
	x := induction.linearNode(call.Inputs[0])
	y := induction.linearNode(call.Inputs[1])
	if x == nil || y == nil {
		return nil
	}
	if expression == ScaledAddExpression {
		y = combine(TimesExpression, y, &linearT{isConstant: true, value: k})
		expression = AddExpression
	}
	linear := combine(expression, x, y)
	if linear == nil && expression == TimesExpression {
		linear = induction.timesFactor(call, x, y)
	}
	return linear
}

// The value of 'call', which multiplies two values, 'x' and 'y', neither
// of which is a constant and at least one of which has a nonzero
// coefficient.  This is linear if the other is a variable bound outside
// the loop, which becomes the factor in the coefficient.  A coefficient
// has only one factor, so a second multiplication, as in i*m*n, isn't
// linear.  Returns nil if it isn't linear.
func (induction *inductionT) timesFactor(
	call *CallNodeT,
	x *linearT,
	y *linearT,
) *linearT {
	coefficient, factorIndex := x.coefficient, 1
	if coefficient.isZero() {
		coefficient, factorIndex = y.coefficient, 0
	}
	factor := call.InputVariable(factorIndex)
	if coefficient.factor != nil ||
		factor == nil ||
		!induction.loop.isBoundOutside(call.Inputs[factorIndex]) {

		return nil
	}
	coefficient.factor = factor
	coefficient.multiply = call
	return &linearT{coefficient: coefficient}
}

// The linear function 'x op y', or nil if it isn't linear or, for a
// multiplication, if neither 'x' nor 'y' is a constant (see timesFactor).
// Integer arithmetic wraps, which keeps these exact.
func combine(op ExpressionT, x *linearT, y *linearT) *linearT {
	both := x.isConstant && y.isConstant
	switch op {
	case AddExpression:
		if both {
			return &linearT{isConstant: true, value: x.value + y.value}
		}
		sum, isLinear := x.coefficient.plus(y.coefficient)
		if isLinear {
			return &linearT{coefficient: sum}
		}
	case SubtractExpression:
		if both {
			return &linearT{isConstant: true, value: x.value - y.value}
		}
		difference, isLinear := x.coefficient.plus(y.coefficient.times(-1))
		if isLinear {
			return &linearT{coefficient: difference}
		}
	case TimesExpression:
		switch {
		case both:
			return &linearT{isConstant: true, value: x.value * y.value}
		case x.isConstant:
			return &linearT{coefficient: y.coefficient.times(x.value)}
		case y.isConstant:
			return &linearT{coefficient: x.coefficient.times(y.value)}
		case x.coefficient.isZero() && y.coefficient.isZero():
			return &linearT{} // coefficient = 0
		}
	case ShiftLeftExpression:
		switch {
		case y.isConstant && 0 <= y.value:
			if x.isConstant {
				return &linearT{isConstant: true, value: x.value << y.value}
			} else {
				return &linearT{coefficient: x.coefficient.times(1 << y.value)}
			}
		case x.coefficient.isZero() && y.coefficient.isZero():
			return &linearT{} // coefficient = 0
		}
	}
	return nil
}

// ----------------------------------------------------------------
// Replaces the output of 'target' with a new parameter of the loop
// lambda, p.
//
// 'target' computes a linear function of the induction variable i,
// x*i + y, where x is 'coefficient', which isn't the constant zero, and y
// doesn't change in the loop.
//
// Before each jump into the loop, the calls that compute the target's
// value are copied, with i replaced by the value that the jump passes for
// it, and their result is passed for p.
//
// Each jump back, loop.BackEdges[j].End, passes i + s for i, where s is
// induction.steps[j]: s is negative if the jump passes i minus a literal
// and zero if it passes i unchanged.  The jump passes p's next value,
// which it computes from p's current value by adding x*s to it, using a
// copy of one of two calls.  In both cases one input of the copy is a
// constant times x or w, which is a literal unless x has a factor (see
// makeStep):
//
//   - If 'isSelfStepped' is true, 'target' computes A + B, A - B, or
//     A + B*k, where A is target.Inputs[aIndex], which doesn't change in
//     the loop, and B is target.Inputs[bIndex], which is a linear
//     function of i, w*i + z, where w is x, -x, or x/k respectively.  The
//     copy is of 'target', with p as input aIndex and w*s as input
//     bIndex, so it computes p + w*s, p - w*s, or p + w*s*k, each
//     of which is p + x*s.
//   - If 'isSelfStepped' is false, 'aIndex' and 'bIndex' are not used,
//     and the output of 'target' has the type of i.  The copy is of the
//     call that steps i on one of the jumps back, which computes i minus
//     a literal if induction.subtracts is true and i plus a literal if it
//     is false.  The copy computes p - (-x*s) or p + x*s respectively.
//
// A jump back with s = 0 passes p unchanged.
func (induction *inductionT) reduce(
	loop *loopBlockT,
	target *CallNodeT,
	coefficient coefficientT,
	aIndex int,
	bIndex int,
	isSelfStepped bool,
) {
	value := target.Outputs[0]
	param := MakeVariable(value.Name, value.Type, value.Source)
	param.Binder = loop.Start
	loop.Start.Outputs = append(loop.Start.Outputs, param)
	inductionIndex := slices.Index(loop.Start.Outputs, induction.variable)
	chain := induction.chain(target)
	if coefficient.factor == nil &&
		(induction.reduced == nil || len(chain) < len(induction.reduced.chain)) {

		induction.reduced = &reducedT{param, chain, coefficient.constant}
	}
	for _, entry := range loop.Entries {
		start := entry.End.Inputs[inductionIndex+1]
		addJumpInput(entry.End,
			MakeReferenceNode(induction.copyChain(chain, start, entry.End)))
	}
	stepper := target.Primop
	var bType types.Type
	if isSelfStepped {
		// The step of 'b' is its coefficient times the induction
		// variable's step.
		coefficient = induction.linearNode(target.Inputs[bIndex]).coefficient
		bType = ValueType(target.Inputs[bIndex])
	} else {
		// param + coefficient*step, or param - -coefficient*step.
		stepper = induction.stepper
		aIndex, bIndex = 0, 1
		if induction.subtracts {
			coefficient = coefficient.times(-1)
		}
		bType = value.Type
	}
	for j, back := range loop.BackEdges {
		step := induction.steps[j]
		if step == 0 {
			addJumpInput(back.End, MakeReferenceNode(param))
			continue
		}
		inputs := make([]NodeT, 2)
		inputs[aIndex] = MakeReferenceNode(param)
		inputs[bIndex] = loop.makeStep(coefficient.times(step), bType)
		output := MakeVariableLike(value)
		stepped := MakeCall(stepper, []*VariableT{output}, inputs...)
		stepped.SetSource(target.Source())
		InsertCallParent(back.End, stepped)
		addJumpInput(back.End, MakeReferenceNode(output))
	}
	for _, ref := range slices.Clone(value.Refs) {
		ReplaceInput(ref, MakeReferenceNode(param))
	}
}

// A node of type 'typ' for the value of 'amount', which isn't zero, that
// can be used anywhere in the loop.  If 'amount' has a factor then its
// value is computed once, just before the call that binds the loop lambda,
// by a copy of amount.multiply with the input that isn't the factor
// replaced by a literal.
func (loop *loopBlockT) makeStep(amount coefficientT, typ types.Type) NodeT {
	literal := MakeLiteral(constant.MakeInt64(amount.constant), typ)
	WrapIntLiteral(literal)
	if amount.factor == nil {
		return literal
	}
	multiply := amount.multiply
	inputs := []NodeT{literal, MakeReferenceNode(amount.factor)}
	if multiply.InputVariable(0) == amount.factor {
		inputs[0], inputs[1] = inputs[1], inputs[0]
	}
	output := MakeVariableLike(multiply.Outputs[0])
	copied := MakeCall(multiply.Primop, []*VariableT{output}, inputs...)
	copied.SetSource(multiply.Source())
	InsertCallParent(loop.Start.Parent(), copied)
	return MakeReferenceNode(output)
}

// The calls in the loop that 'target' depends on, and 'target', each
// after those whose outputs it uses.  They are all linear arithmetic.
func (induction *inductionT) chain(target *CallNodeT) []*CallNodeT {
	chain := []*CallNodeT{}
	var add func(call *CallNodeT)
	add = func(call *CallNodeT) {
		if slices.Contains(chain, call) {
			return
		}
		for i := range call.Inputs {
			vart := call.InputVariable(i)
			if !(vart == nil ||
				vart == induction.variable ||
				induction.loop.isBoundOutside(call.Inputs[i])) {

				add(vart.Binder)
			}
		}
		chain = append(chain, call)
	}
	add(target)
	return chain
}

// Copies the calls in 'chain' (see chain) to just before 'before', with
// the induction variable replaced by copies of 'node', and returns the
// copy of the last call's output.  'node' must be a literal or a variable
// that is bound where 'before' is, and 'before' must be in the scope of
// the chain's inputs that are bound outside the loop lambda.
func (induction *inductionT) copyChain(
	chain []*CallNodeT,
	node NodeT,
	before *CallNodeT,
) *VariableT {
	copies := map[*VariableT]*VariableT{}
	var output *VariableT
	for _, call := range chain {
		inputs := make([]NodeT, len(call.Inputs))
		for i, input := range call.Inputs {
			ref, isRef := input.(*ReferenceNodeT)
			switch {
			case isRef && ref.Variable == induction.variable:
				inputs[i] = CopyNodeTree(node)
			case isRef && copies[ref.Variable] != nil:
				inputs[i] = MakeReferenceNode(copies[ref.Variable])
			default:
				inputs[i] = CopyNodeTree(input)
			}
		}
		output = MakeVariableLike(call.Outputs[0])
		copies[call.Outputs[0]] = output
		copied := MakeCall(call.Primop, []*VariableT{output}, inputs...)
		copied.SetSource(call.Source())
		InsertCallParent(before, copied)
	}
	return output
}

// Adds 'node' as a new last input of 'jump'.
func addJumpInput(jump *CallNodeT, node NodeT) {
	jump.Inputs = append(jump.Inputs, nil)
	AttachInput(jump, len(jump.Inputs)-1, node)
	MarkChanged(jump)
}
