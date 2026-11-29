// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"slices"
)

// methodValue(m, x) is the method value x.m, a procedure that calls the
// method 'm' with 'x' as its receiver.  'x' has already been adjusted
// to the method's receiver type.  A call to the method value is a call
// to 'm' with 'x' as its first argument, which the simplifier makes it,
// so that the method can be inlined.  If the method value is still
// used as a value after that, the back end makes it a closure that
// holds the receiver.  The method has no closure parameter, as calls
// through the closure enter it at an entry point that replaces the
// closure with the receiver.
type MethodValuePrimopT struct{}

func (primop *MethodValuePrimopT) Name() string      { return "methodValue" }
func (primop *MethodValuePrimopT) SideEffects() bool { return false }

// The rest of the tree is simplified first, so that the calls changed
// here have been simplified, as ReplaceInput marks them as changed.
func (primop *MethodValuePrimopT) Simplify(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
	for _, ref := range slices.Clone(call.Outputs[0].Refs) {
		caller := ref.Parent()
		if caller.Primop.Name() == "procCall" && ref.Index() == 0 {
			InsertInput(caller, 1, CopyNodeTree(call.Inputs[1]))
			ReplaceInput(ref, CopyNodeTree(call.Inputs[0]))
		}
	}
}

// The back end provides the register usage.
func (primop *MethodValuePrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("methodValue has no register usage in the CPS package")
}
