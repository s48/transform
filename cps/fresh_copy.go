// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"slices"
)

// Removing copies of aggregates that are newly made and not used after
// being copied, such as composite literals bound to variables.
//
// copyAggregate(dest, src) is removed, and 'src' used in place of 'dest',
// when:
//   - Both are bound by 'new' in calls that come before the copy in the
//     same lambda.  Those calls are run exactly once, in order, each time
//     the copy is, so neither aggregate is from an earlier iteration of a
//     loop.
//   - All of src's other uses are in those calls, and none of them keeps
//     a pointer to src.  src then has no aliases and is not used after
//     the copy.
//   - All of dest's other uses come after the copy, so none of them sees
//     dest before it is set, as one in another branch of an 'if' would.
//
// This only looks at the calls before the copy in its lambda.  Copies of
// aggregates made outside a loop, as for 'for' loops, need flow analysis.

// Implemented by primops that take aggregates as inputs.  InputKept
// returns true if 'call' keeps or returns a pointer to, or into, its i'th
// input, and false if it uses the input only while it runs.
type InputKeptT interface {
	InputKept(call *CallNodeT, i int) bool
}

// Implemented by primops that make pointers into aggregates, such as to an
// array's element.  PointerIntoInput returns true if 'call's first output
// is a pointer into its i'th input, and it does not otherwise keep the
// input.  Any other outputs must not refer to the input.
// The pointer is then treated as part of the aggregate: its uses must also
// come before the copy and not keep it.
type PointerIntoInputT interface {
	PointerIntoInput(call *CallNodeT, i int) bool
}

func RemoveFreshCopies(top *CallNodeT) {
	copies := []*CallNodeT{}
	var find func(call *CallNodeT)
	find = func(call *CallNodeT) {
		if call.Primop.Name() == "copyAggregate" {
			Push(&copies, call)
		}
		for _, input := range call.Inputs {
			if IsCallNode(input) {
				find(input.(*CallNodeT))
			}
		}
		for _, next := range call.Next {
			find(next)
		}
	}
	find(top)
	// In order, so that a copy of a copy can be removed once the first copy
	// is.
	for _, call := range copies {
		if isFreshCopy(call) {
			removeFreshCopy(call)
		}
	}
}

func isFreshCopy(copyCall *CallNodeT) bool {
	// A literal, such as a string, is not newly made.
	if !IsReferenceNode(copyCall.Inputs[0]) || !IsReferenceNode(copyCall.Inputs[1]) {
		return false
	}
	destVar := copyCall.Inputs[0].(*ReferenceNodeT).Variable
	srcVar := copyCall.Inputs[1].(*ReferenceNodeT).Variable
	if destVar == srcVar || !isNew(destVar) || !isNew(srcVar) {
		return false
	}
	// leastCommonAncestor needs a []NodeT and destVar.Refs is
	// a []*ReferenceNodeT.  Go's polymorphism is limited.
	refs := make([]NodeT, len(destVar.Refs))
	for i, ref := range destVar.Refs {
		refs[i] = ref
	}
	// All references to destVar must be after copyCall, which
	// means they will happen after it.
	if leastCommonAncestor(refs) != copyCall {
		return false
	}

	isFresh := true

	// Check that the references to srcVar, and to pointers into it, don't
	// keep it.  Otherwise keep track of how many such references a call
	// has.
	srcVars := []*VariableT{srcVar} // srcVar and the pointers into it
	srcRefCount := 0
	for i := 0; i < len(srcVars) && isFresh; i++ {
		for _, ref := range srcVars[i].Refs {
			srcRefCount += 1
			parent := ref.parent
			if parent == copyCall {
				continue
			}
			pointerInto, ok := parent.Primop.(PointerIntoInputT)
			if ok && pointerInto.PointerIntoInput(parent, ref.index) {
				Push(&srcVars, parent.Outputs[0])
			} else {
				primop, ok := parent.Primop.(InputKeptT)
				if !ok || primop.InputKept(parent, ref.index) {
					// lose, source may be stored somewhere
					isFresh = false
					break
				}
			}
			parent.flag += 1
		}
	}

	if isFresh {
		bindersFound := 0
		srcRefsFound := 1 // the copy call's
		// Walk up from the copy call until both srcVar and destVar
		// have been bound.
		for call := copyCall.parent; bindersFound < 2; call = call.parent {
			if call == nil || call.CallType != CallExit {
				// lose, a binder is outside the copy call's lambda, so
				// the copy may be done more than once for each binding
				isFresh = false
				break
			} else if call == destVar.Binder || call == srcVar.Binder {
				bindersFound += 1
			} else {
				// Note that we found references to srcVar.
				srcRefsFound += call.flag
			}
		}
		if srcRefsFound < srcRefCount {
			// Source is referenced after the copy call.
			isFresh = false
		}
	}
	for _, vart := range srcVars {
		for _, ref := range vart.Refs {
			ref.parent.flag = 0
		}
	}
	return isFresh
}

// Whether 'vart' is bound by a call to 'new', and so is an aggregate
// that is not shared with anything else.
func isNew(vart *VariableT) bool {
	return vart.Binder != nil && vart.Binder.Primop.Name() == "new"
}

func removeFreshCopy(call *CallNodeT) {
	dest := call.Inputs[0].(*ReferenceNodeT).Variable
	src := call.Inputs[1].(*ReferenceNodeT).Variable
	RemoveCall(call)
	for _, ref := range slices.Clone(dest.Refs) {
		ReplaceInput(ref, MakeReferenceNode(src))
	}
	RemoveCall(dest.Binder)
}
