// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Code simplification.

package cps

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"github.com/s48/transform/util"
)

// The simplifier applies local optimizing transformations to the node
// tree until none apply.  A primop's simplifier is responsible for
// simplifying the call's next calls and those of its inputs that are
// lambdas.  If what it does depends on how the call's outputs are
// used, as with makeCell, it simplifies the next calls first.  If not,
// it can simplify the next calls afterwards, which is more efficient.
//
// Every node has a simplified flag.  The invariant is that if a node
// is flagged as simplified then so are all of its descendents.  Any
// change to a call must be followed by MarkChanged, which clears the
// flags of the call and of its ancestors, stopping at the first one
// that is already clear (by the invariant, those above it are clear
// too).
//
// simplifyInputs and SimplifyNext do the walk down the tree.  For each
// child that is not flagged they set the flag and then simplify the
// child.  If that changes the child or anything below it, MarkChanged
// clears the flag again and the child is simplified again, until it
// no longer changes.  A subtree that has not changed since it was
// simplified is never revisited.  SimplifyNext also removes a next
// call that has no side effects and whose outputs are unused.
//
// A call is simplified by simplifyCall.  Pattern rules (see pattern.go)
// that involve only the call itself are tried first.  If none applies,
// the call's primop simplifies it, if it implements SimplifierT (see
// primop.go for the constraints a simplifier must obey), and otherwise
// DefaultSimplify does.  Rules that match through the uses of the
// call's outputs are tried after that, once the code below has been
// simplified.
//
// Because MarkChanged clears only the flags of the changed call and
// its ancestors, a simplifier is run again when the code below it
// changes, but not when the code above it changes.  A simplifier can
// therefore look at and change only the code below it: its inputs,
// its next calls, and the uses of its outputs, never the binders of
// its inputs.  A rewrite that involves several calls is done by the
// highest of them.
//
// Simplification terminates because no transformation undoes another.
// It is not because the tree gets smaller: a simplifier can make it
// larger, as a let does when it duplicates a procedure and inlines it.
// If makeCell's simplifier changed a call that used the cell as an
// input, and that call's primop then undid the change, simplification
// would not terminate.
//
// Transformations that need non-local information are separate passes
// that analyze the tree, make their changes, calling MarkChanged as
// usual, and then run the simplifier again.  Resimplifying from the
// root of each package-level procedure is enough, as only the changed
// paths are revisited.  A pass can tell whether it changed anything by
// checking whether the root's next call is still flagged as simplified.
// front.SimplifyTopLevel runs the simplifier on a package-level
// procedure followed by these passes: SimplifyCells (ssa.go),
// SimplifyWithContext (context.go), RemoveUnusedInputs (below), and
// RemoveFreshCopies (fresh_copy.go).
//
// Simplified code has the properties listed in the description of the
// node tree at the top of node.go.

//----------------------------------------------------------------

// The pattern rules (see pattern.go) are tried first, except for those
// that look at the uses of the call's output, which wait until the code
// below the call has been simplified.
func simplifyCall(call *CallNodeT) {
	if applyFlatPatterns(call) {
		return
	}
	primop, okay := call.Primop.(SimplifierT)
	if okay {
		primop.Simplify(call)
	} else {
		simplifyInputs(call)
		SimplifyNext(call)
	}
	if call.IsSimplified() && call.Parent() != nil {
		applyNestedPatterns(call)
	}
}

// The simplifier for primops that have nothing specific to look for.
// We just simplify the inputs and then the continuations.

func DefaultSimplify(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
}

func simplifyInputs(call *CallNodeT) {
	for i := range call.Inputs {
		for !call.Inputs[i].IsSimplified() {
			rawInput := call.Inputs[i]
			rawInput.SetIsSimplified(true)
			switch input := rawInput.(type) {
			case *CallNodeT:
				simplifyCall(input)
			case *LiteralNodeT:
				// nothing
			case *ReferenceNodeT:
				// nothing
			default:
				panic(fmt.Sprintf("ppCpsValue got funny node %+v", rawInput))
			}
		}
	}
}

func SimplifyNext(call *CallNodeT) {
	for i := range call.Next {
		for !call.Next[i].IsSimplified() {
			next := call.Next[i]
			next.SetIsSimplified(true)
			simplifyCall(next)

			next = call.Next[i]
			if next.IsSimplified() && !next.MustBeKept() && len(next.Next) == 1 &&
				Every(func(vart *VariableT) bool { return len(vart.Refs) == 0 },
					next.Outputs) {
				RemoveCall(next)
			}
		}
	}
	call.SetIsSimplified(true)
}

//----------------------------------------------------------------

func SimplifyLet(call *CallNodeT) {
	if len(call.Outputs) != len(call.Inputs) {
		panic("wrong number of inputs in call " + CallString(call))
	}
	if len(call.Inputs) == 0 {
		RemoveCall(call)
	} else {
		simplifyInputs(call)
		// Check for unused inputs to LET-bound lambdas.
		for {
			call.SetIsSimplified(true)
			SimplifyNext(call)
			if substituteLetInputs(call, false) {
				RemoveCall(call)
				break
			} else if substituteJoinInputs(call) {
				// do nothing
			} else if call.IsSimplified() {
				break
			}
		}
	}
}

// Removed inputs to a lambda-node in call position.
// If any inputs are actually removed
// REMOVE-NULL-INPUTS shortens the input vector.

func substituteLetInputs(call *CallNodeT, quick bool) bool {
	CheckNode(TopLambda)
	inputs := call.Inputs
	removed := 0
	for i, vart := range call.Outputs {
		val := inputs[i]
		if substituteValForVar(vart, val, quick) {
			Substitute(vart, val, true)
			removed += 1
		}
	}
	if removed == len(call.Outputs) {
		return true // nothing left
	}
	if 0 < removed {
		RemoveUnusedOutputs(call)
		RemoveNullInputs(call, len(call.Inputs)-removed)
	}
	return false
}

func substituteValForVar(vart *VariableT, rawVal NodeT, quick bool) bool {
	switch val := rawVal.(type) {
	case *LiteralNodeT:
		return true
	case *ReferenceNodeT:
		return true
	case *CallNodeT:
		return !quick && substituteLambdaForVar(vart, val)
	}
	return false
}

func substituteLambdaForVar(vart *VariableT, node *CallNodeT) bool {
	if !Every(IsCalledRef, vart.Refs) {
		return false
	}
	// Duplicate single-call calls (jumps and returns).
	if node.CallType == JumpLambda && len(node.Next[0].Next) == 0 {
		return true
	}
	return len(vart.Refs) == 1
}

//----------------------------------------------------------------
// If the jump target is a lambda this is just a let.

func SimplifyJump(call *CallNodeT) {
	if IsCallNode(call.Inputs[0]) {
		target := call.Inputs[0].(*CallNodeT)
		jumpBecomesExit(target)
		target.CallType = CallExit
		target.Primop = LookupPrimop("let")
		target.Inputs = append(target.Inputs, make([]NodeT, len(call.Inputs)-1)...)
		for i := 1; i < len(call.Inputs); i++ {
			AttachInput(target, i-1, DetachInput(call.Inputs[i]))
		}
		ReplaceNext(call, DetachInput(target).(*CallNodeT))
	} else {
		DefaultSimplify(call)
	}
}

// A call to a lambda, as in 'func(...){...}(...)', inlines it.  The
// lambda is simplified first, as InlineProcedureCall marks it as
// changed, which requires that it was simplified.
func SimplifyProcCall(call *CallNodeT) {
	called := call.Inputs[call.CalledArg()]
	if IsCallNode(called) {
		simplifyInputs(call)
		InlineProcedureCall(call, called.(*CallNodeT))
	} else {
		DefaultSimplify(call)
	}
}

// methodValue(m, x) is the method value x.m, a procedure that calls the
// method 'm' with 'x' as its receiver.  'x' has already been adjusted
// to the method's receiver type.  A call to the method value is a call
// to 'm' with 'x' as its first argument, which the simplifier makes it,
// so that the method can be inlined.  If the method value is still
// used as a value after that, the back end makes it a closure that
// holds the receiver.  The method has no closure parameter, as calls
// through the closure enter it at an entry point that replaces the
// closure with the receiver.
//
// The rest of the tree is simplified first, so that the calls changed
// here have been simplified, as ReplaceInput marks them as changed.
func SimplifyMethodValue(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
	for _, ref := range slices.Clone(call.Outputs[0].Refs) {
		caller := ref.Parent()
		if caller.IsProcCall() && ref.Index() == caller.CalledArg() {
			InsertInput(caller, caller.ArgumentStart(), CopyNodeTree(call.Inputs[1]))
			ReplaceInput(ref, CopyNodeTree(call.Inputs[0]))
		}
	}
}

// Remove values whose vars are not referenced and substitute
// those that have only one reference, and then split what is left
// (see splitLetrec).

func SimplifyLetrec(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
	call.SetFlag(1)
	for {
		removed := 0
		for i, vart := range call.Outputs {
			if substituteLetrec(vart, call.Inputs[i].(*CallNodeT)) {
				removed += 1
			}
		}
		if removed == 0 {
			break
		}
		RemoveUnusedOutputs(call)
		RemoveNullInputs(call, len(call.Inputs)-removed)
	}
	call.SetFlag(0)
	if len(call.Outputs) == 0 {
		RemoveCall(call)
	} else {
		splitLetrec(call)
	}
}

func substituteLetrec(vart *VariableT, val *CallNodeT) bool {
	if len(vart.Refs) == 0 {
		Erase(DetachInput(val))
		return true
	} else if len(vart.Refs) == 1 {
		val.SetFlag(1)
		caller := MarkedAncestor(vart.Refs[0])
		val.SetFlag(0)
		DetachInput(val)
		if caller == val {
			Erase(val) // only called by itself
		} else {
			ReplaceInput(vart.Refs[0], val)
		}
		return true
	} else if val.CallType == JumpLambda && len(val.Next[0].Next) == 0 ||
		vart.Flags["substitute"] != nil {
		Substitute(vart, val, true)
		return true
	}
	return false
}

// Splits 'call', a letrec, into the strongly connected components of
// its lambdas, where one lambda is connected to another if it refers to
// the other's variable.  Each component is bound by a letrec if it is
// recursive and by a let if not, which is put where it is in scope at
// all of the references to the component's variables from outside its
// own lambdas, and no higher.  A component with no such references is
// never called, and is removed.  The components are done with each
// before those that it refers to, so that the references to a
// component's variables are all in their final places, or removed, when
// it is done.  A single component that is recursive and referred to from
// outside is left in 'call'.
func splitLetrec(call *CallNodeT) {
	refersTo, referrers := letrecReferences(call)
	components := util.StronglyConnectedComponents(
		call.Outputs,
		func(vart *VariableT) []*VariableT { return refersTo[vart] },
	)
	recursive := func(component []*VariableT) bool {
		return 1 < len(component) || slices.Contains(refersTo[component[0]], component[0])
	}
	outsideRefs := func(component []*VariableT) []NodeT {
		refs := []NodeT{}
		for _, vart := range component {
			for _, ref := range vart.Refs {
				if !slices.Contains(component, referrers[ref]) {
					refs = append(refs, ref)
				}
			}
		}
		return refs
	}
	if len(components) == 1 && recursive(components[0]) && 0 < len(outsideRefs(components[0])) {
		return
	}
	for _, component := range components {
		refs := outsideRefs(component)
		lambdas := make([]NodeT, len(component))
		for i, vart := range component {
			lambdas[i] = call.Inputs[slices.Index(call.Outputs, vart)]
			unbindLambda(lambdas[i].(*CallNodeT))
		}
		if len(refs) == 0 {
			EraseAll(lambdas)
			for _, vart := range component {
				EraseVariable(vart)
			}
			continue
		}
		primop := "let"
		if recursive(component) {
			primop = "letrec"
		}
		place := bindingPlace(leastCommonAncestor(refs))
		binding := MakeCall(LookupPrimop(primop), component)
		binding.Inputs = make([]NodeT, len(lambdas))
		InsertCallParent(place, binding)
		for i, lambda := range lambdas {
			AttachLambda(binding, i, lambda.(*CallNodeT))
		}
	}
	RemoveCall(call)
}

// For each variable bound by 'call', a letrec, the variables whose
// lambdas refer to it, and for each reference to one of the variables,
// the variable whose lambda it is in, if any.  A reference stays in the
// same lambda when the lambda is moved.
func letrecReferences(call *CallNodeT) (map[*VariableT][]*VariableT, map[NodeT]*VariableT) {
	lambdaVars := map[NodeT]*VariableT{}
	for i, vart := range call.Outputs {
		lambdaVars[call.Inputs[i]] = vart
		call.Inputs[i].SetFlag(1)
	}
	refersTo := map[*VariableT][]*VariableT{}
	referrers := map[NodeT]*VariableT{}
	for _, vart := range call.Outputs {
		for _, ref := range vart.Refs {
			referrer := lambdaVars[MarkedAncestor(ref)]
			referrers[ref] = referrer
			if referrer != nil && !slices.Contains(refersTo[referrer], vart) {
				refersTo[referrer] = append(refersTo[referrer], vart)
			}
		}
	}
	for _, input := range call.Inputs {
		input.SetFlag(0)
	}
	return refersTo, referrers
}

// The call that a binding is put just above to be in scope at 'node' and
// no higher than it needs to be.  If 'node' is a lambda the binding goes
// at the start of its body.
func bindingPlace(node NodeT) *CallNodeT {
	for {
		call, isCall := node.(*CallNodeT)
		if isCall && call.IsLambda() {
			return call.Next[0]
		} else if isCall {
			return call
		}
		node = node.Parent()
	}
}

//----------------------------------------------------------------
// Iteratively remove any unused inputs to jump lambdas.  This is
// a non-local transformation so it needs to be done outside of
// the normal simplification.
// If we do remove anything we have to simplify the program and
// go again, in case removing unused jump arguments caused other
// values to become unused.
// A parameter that is used only to compute the values passed for it
// when the lambda is jumped to, such as a loop index that is no longer
// used except to increment it, is removed along with those computations
// (see removeSelfUpdates).  One that is always passed the same variable is
// replaced by that variable, which leaves it unused (see
// substituteSameArgument).

func RemoveUnusedInputs(top *CallNodeT) {
	for {
		change := true
		for change {
			change = false
			for _, lambda := range AllLambdas(top) {
				// A lambda that has been erased is in no proc lambda.
				if lambda.CallType == JumpLambda && lambda.Lambda.Proc != nil &&
					removeUnusedJumpInputs(lambda) {
					change = true
				}
			}
		}
		if top.Next[0].simplified {
			// Nothing changes, so we're done.
			break
		}
		SimplifyNext(top)
	}
}

func removeUnusedJumpInputs(lambda *CallNodeT) bool {
	unused := []int{}
	for i, vart := range lambda.Outputs {
		if !vart.IsUnused() {
			substituteSameArgument(lambda, i)
		}
		if !vart.IsUnused() {
			removeSelfUpdates(lambda, i)
		}
		if vart.IsUnused() {
			Push(&unused, i)
		}
	}
	if len(unused) == 0 {
		return false
	}
	RemoveUnusedOutputs(lambda)
	for _, ref := range LambdaBinding(lambda).Refs {
		call := ref.parent
		for _, i := range unused {
			// removeSelfUpdates may already have removed it.
			if !IsNil(call.Inputs[i+1]) {
				Erase(DetachInput(call.Inputs[i+1]))
			}
		}
		RemoveNullInputs(call, len(call.Inputs)-len(unused))
		MarkChanged(call)
	}
	return true
}

// If every jump to 'lambda', a jump lambda, passes the same variable for
// its i'th parameter, replaces the parameter with that variable.  A jump
// from inside 'lambda' may also pass the parameter itself, as that doesn't
// change it.
//
// Besides saving a move, this shows other passes where the value comes
// from.  In
//
//	for i < n {
//	    i += 1
//	    if f(i) { x += 1 }
//	}
//
// both arms of the 'if' go on to the same lambda, passing it the new 'i',
// and only once the lambda's parameter is gone can it be seen that each
// trip through the loop adds one to 'i'.
//
// The variable has to be bound above 'lambda'.  Package variables, which
// have no binder, are left alone, as each use of one has to load its
// address while a parameter stays in a register.
func substituteSameArgument(lambda *CallNodeT, i int) {
	var arg NodeT
	var value *VariableT
	for _, ref := range LambdaBinding(lambda).Refs {
		vart := ref.parent.InputVariable(i + 1)
		if vart != nil && vart == lambda.Outputs[i] {
			continue
		}
		if vart == nil || (value != nil && vart != value) {
			return
		}
		arg = ref.parent.Inputs[i+1]
		value = vart
	}
	if value == nil || value.Binder == nil ||
		value.Binder == lambda.parent || !isAncestor(lambda.parent, value.Binder) {

		return
	}
	Substitute(lambda.Outputs[i], arg, false)
}

// If the i'th parameter of 'lambda', a jump lambda, is used only to
// compute the values that the jumps to 'lambda' pass for it, removes
// those uses, leaving the parameter unused.  The values are computed by
// calls that neither change state nor may trap, whose inputs are the
// parameter or the outputs of other such calls, and whose outputs are
// used only by other such calls or as the i'th argument of a jump to
// 'lambda'.  The jumps' arguments are removed, leaving them empty, and
// then the calls.
func removeSelfUpdates(lambda *CallNodeT, i int) {
	binding := LambdaBinding(lambda)
	calls := []*CallNodeT{}
	jumpArgs := []NodeT{}
	pending := []*VariableT{lambda.Outputs[i]}
	for j := 0; j < len(pending); j++ {
		for _, ref := range pending[j].Refs {
			call := ref.parent
			if call.Primop.Name() == "jump" &&
				call.InputVariable(0) == binding &&
				ref.Index() == i+1 {

				jumpArgs = append(jumpArgs, ref)
				continue
			}
			if call.IsLambda() || call.MustBeKept() || len(call.Next) != 1 {
				return
			}
			if !slices.Contains(calls, call) {
				calls = append(calls, call)
				pending = append(pending, call.Outputs...)
			}
		}
	}
	for _, arg := range jumpArgs {
		MarkChanged(arg.Parent())
		Erase(DetachInput(arg))
	}
	// Each call is removed once its outputs are no longer used, which is
	// after the calls that use them are removed.
	for 0 < len(calls) {
		remaining := []*CallNodeT{}
		for _, call := range calls {
			if Every(func(vart *VariableT) bool { return len(vart.Refs) == 0 }, call.Outputs) {
				RemoveCall(call)
			} else {
				remaining = append(remaining, call)
			}
		}
		calls = remaining
	}
}

//----------------------------------------------------------------
// Checks the uses of the output of a MakeCell call.  If:
//  - There are none, then remove the call.
//  - There are two or more CellSets then give up.
//  - There are no CellSets, then panic (not a great solution)
//  - There is exactly one CellSet and all of the uses are
//    within it's scope then the CellSet becomes a Let and the
//    CellRef calls are elided.
// This gets rid of the majority of the cells in a program
// without the trouble of doing any flow analysis.

func SimplifyMakeCell(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
	cellVar := call.Outputs[0]
	if len(cellVar.Refs) == 0 {
		RemoveCall(call)
		return
	}
	var cellSetCall *CallNodeT
	refCalls := []*CallNodeT{}
	for _, ref := range cellVar.Refs {
		call := ref.parent
		switch call.Primop.Name() {
		case "cellSet":
			if ref.Index() != 0 {
				return // used as a value, nothing we can do
			} else if len(call.Inputs) != 2 {
				return // a value with several parts, which stays in the cell
			} else if cellSetCall == nil {
				cellSetCall = call
			} else {
				return // set two or more times, nothing we can do
			}
		case "cellRef":
			if len(call.Outputs) != 1 {
				return // a value with several parts, which stays in the cell
			}
			refCalls = append(refCalls, call)
		default:
			// The cell escapes somehow, so we need to leave it in place.
			return
		}
	}
	if cellSetCall == nil {
		PpCps(TopLambda)
		panic("cell is never set")
	}
	cellSetCall.parent.SetFlag(1)
	inScope := Every(func(ref *ReferenceNodeT) bool { return hasMarkedAncestor(ref) },
		cellVar.Refs)
	cellSetCall.parent.SetFlag(0)
	if inScope {
		valueVar := replaceCellSet(cellSetCall)
		for _, call := range refCalls {
			replaceCellRef(call, valueVar)
		}
	}
}

//   cellSet(cellRef, value)
// ->
//   let(value) -> valueVar

func replaceCellSet(call *CallNodeT) *VariableT {
	cellRef := call.Inputs[0]
	cellVar := cellRef.(*ReferenceNodeT).Variable
	value := DetachInput(call.Inputs[1])
	valueVar := MakeVariable(cellVar.Name, CellContentsType(cellVar))
	call.Outputs = []*VariableT{valueVar}
	valueVar.Binder = call
	call.Primop = LookupPrimop("let")
	Erase(DetachInput(cellRef))
	AttachInput(call, 0, value)
	call.Inputs = call.Inputs[0:1]
	MarkChanged(call)
	return valueVar
}

//   cellRef(cellVar) -> var
// ->
//   let(valueVar) -> var

func replaceCellRef(call *CallNodeT, valueVar *VariableT) {
	Erase(DetachInput(call.Inputs[0]))
	AttachInput(call, 0, MakeReferenceNode(valueVar))
	call.Primop = LookupPrimop("let")
	MarkChanged(call)
}

//----------------------------------------------------------------
// If the result of a boolean operator like == or < is used in an
// 'if' then replace the 'if' with a conditional version of the
// original boolean operator.
//    t := x < y
//    if t B C
// ->
//    if-< x y B C

func SimplifyBooleanOp(call *CallNodeT, condPrimop string, negate bool) {
	simplifyInputs(call)
	SimplifyNext(call)
	valueVar := call.Outputs[0]
	if len(valueVar.Refs) != 1 {
		return
	}
	ifCall := valueVar.Refs[0].parent
	if ifCall.Primop.Name() != "if" {
		return
	}

	Erase(DetachInput(valueVar.Refs[0]))
	AttachInput(ifCall, 0, DetachInput(call.Inputs[0]))
	for i, input := range call.Inputs[1:] {
		ifCall.Inputs = append(ifCall.Inputs, nil)
		AttachInput(ifCall, i+1, DetachInput(input))
	}
	if negate {
		temp := DetachNext(ifCall.Next[0])
		AttachNext(ifCall, DetachNext(ifCall.Next[1]), 0)
		AttachNext(ifCall, temp, 1)
	}
	ifCall.Primop = LookupPrimop(condPrimop)
	RemoveCall(call)
}

// An 'if' of a literal is replaced by the arm it selects, and one whose
// arms are identical by either of them.
func SimplifyIf(call *CallNodeT) {
	x := call.Inputs[0]
	if IsLiteralNode(x) {
		value := x.(*LiteralNodeT).Constant()
		if value.Kind() == constant.Bool {
			nextIndex := 1
			if constant.BoolVal(value) {
				nextIndex = 0
			}
			ReplaceNext(call, DetachNext(call.Next[nextIndex]))
			return
		}
	}
	simplifyArms(call)
}

// A conditional, such as if< or if=, of two literals is replaced by the
// arm it selects; 'tok' is the comparison.  A comparison of values with
// several parts, such as strings, has an input for each part, and is not
// folded here.  A conditional whose arms are identical is replaced by
// either of them.
func SimplifyCond(call *CallNodeT, tok token.Token) {
	x := call.Inputs[0]
	y := call.Inputs[1]
	if len(call.Inputs) == 2 && IsLiteralNode(x) && IsLiteralNode(y) {
		nextIndex := 1
		if constant.Compare(x.(*LiteralNodeT).Constant(),
			tok,
			y.(*LiteralNodeT).Constant()) {

			nextIndex = 0
		}
		ReplaceNext(call, DetachNext(call.Next[nextIndex]))
	} else {
		simplifyArms(call)
	}
}

// Simplifies the inputs and arms of 'call', a conditional, and replaces
// it with one of the arms if they are identical.  The arms can become
// identical when they are simplified, as when they add different
// multiples of zero to a variable, so they are compared afterwards.
func simplifyArms(call *CallNodeT) {
	DefaultSimplify(call)
	if identicalCalls(call.Next[0], call.Next[1], map[*VariableT]*VariableT{}) {
		ReplaceNext(call, DetachNext(call.Next[0]))
	}
}

// Inlines 'proc' as the procedure called by 'call', a procCall, by
// making 'call' a let that binds the procedure's parameters.
//
// Call "procCall" [procVar, input0, ...] [callOut0, ...] [callNext]
// Proc "procLambda" [] [procOut0, ...] [procNext]
// =>
// Call "let" [Proc, Input0, ...] [procOut0, ...] [procNext]
// Proc "jumpLambda" [] [callOut0, ...] [callNext]
//
// Other procedure-call primops make the call a procCall first (see
// InlineProcedureCall).

func TurnCallIntoLet(call *CallNodeT, proc *CallNodeT) {
	// Proc's returns become jumps now that the continuation is known.
	for _, ref := range proc.Outputs[0].Refs {
		ref.parent.Primop = LookupPrimop("jump")
	}
	proc.CallType = JumpLambda
	proc.Primop = LookupPrimop("jumpLambda")

	callNext := DetachNext(call.Next[0])
	procNext := DetachNext(proc.Next[0])
	AttachNext(call, procNext, 0)
	AttachNext(proc, callNext, 0)

	callOutputs := call.Outputs
	setOutputs(call, proc.Outputs)
	setOutputs(proc, callOutputs)

	if call.Inputs[0] != proc {
		ReplaceInput(call.Inputs[0], proc)
	}
	call.Primop = LookupPrimop("let")
	procBecomesJump(proc)
	MarkChanged(proc)
}

func setOutputs(call *CallNodeT, outputs []*VariableT) {
	call.Outputs = outputs
	for _, vart := range outputs {
		vart.Binder = call
	}
}

//----------------------------------------------------------------
// Constant folding

// A fixed-size integer type.  Any integer type that a back end
// converts types to must be one, so that constant folding can wrap
// results to the type's range.
type IntegerTypeT interface {
	types.Type
	IntegerSize() (numBytes int, signed bool)
}

// Wraps an integer literal's value to its type's range, as the
// arithmetic does at run time.  Literals whose type is not an
// IntegerTypeT are left as they are.
func WrapIntLiteral(lit *LiteralNodeT) {
	_, okay := lit.Type.(IntegerTypeT)
	if okay {
		lit.Value = wrapInt(lit.Constant(), lit.Type)
	}
}

// 'value' wrapped to the range of 'typ', if 'value' is an integer and
// 'typ' is an IntegerTypeT.
func wrapInt(value constant.Value, typ types.Type) constant.Value {
	integerType, okay := typ.(IntegerTypeT)
	if !okay || value.Kind() != constant.Int {
		return value
	}
	numBytes, signed := integerType.IntegerSize()
	one := constant.MakeInt64(1)
	modulus := constant.Shift(one, token.SHL, uint(numBytes*8))
	mask := constant.BinaryOp(modulus, token.SUB, one)
	// AND treats negative values as two's complement.
	value = constant.BinaryOp(value, token.AND, mask)
	if signed {
		half := constant.Shift(one, token.SHL, uint(numBytes*8-1))
		if constant.Compare(half, token.LEQ, value) {
			value = constant.BinaryOp(value, token.SUB, modulus)
		}
	}
	return value
}

// Literals are folded, and put second in the inputs of commutative
// operators, by the pattern rules, which are tried first (see
// simplifyCall).  A zero divisor is not folded, so that it gets here.
func SimplifyArithBinop(call *CallNodeT) {
	CheckDivisor(call)
	DefaultSimplify(call)
}

// Dividing by a constant zero is a compile-time error.  Go rejects it
// when the divisor is a constant expression, but a zero divisor can
// also come from propagating constants.
func CheckDivisor(call *CallNodeT) {
	name := call.Primop.Name()
	y := call.Inputs[1]
	if (name == "/" || name == "%") && IsLiteralNode(y) &&
		constant.Sign(y.(*LiteralNodeT).Constant()) == 0 {
		panic(fmt.Sprintf("%sdivision by zero", sourcePrefix(call)))
	}
}

// "file:line:column: " for 'call', or "" if it has no position.
func sourcePrefix(call *CallNodeT) string {
	if call.source != 0 && TheFileSet != nil {
		position := TheFileSet.Position(call.source)
		if position.IsValid() {
			return position.String() + ": "
		}
	}
	return ""
}
