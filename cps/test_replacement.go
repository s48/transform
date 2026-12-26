// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Linear-function test replacement.
//
// After the values in a loop that are linear functions of an induction
// variable i have been reduced (see induction.go), 'i' may be used only
// by the loop's tests of it, such as 'i < n', and by the calls that
// increment it.  Replacing the tests with tests of one of the reduced
// values, p = x*i + y, against x*n + y, leaves 'i' used only to compute
// its own next value, and RemoveUnusedInputs then removes it.  For
// example, a loop over s[i] tests the pointer to s[i] against the
// address of s[n].
//
// x*i + y and x*n + y are assumed not to wrap around, as they would in
// a loop that runs zero times because 'n' is a large negative number.

package cps

import (
	"go/token"
	"slices"
)

// If the only uses of the induction variable, other than by calls whose
// outputs are unused, are its increments, the jumps back that pass it or
// its increments, and tests of it against values that don't change in
// the loop, replaces those tests with tests of induction.reduced.
func (induction *inductionT) replaceTests() {
	inductionIndex := slices.Index(induction.loop.Start.Outputs, induction.variable)
	tests := []*CallNodeT{}
	for _, ref := range induction.variable.Refs {
		call := ref.Parent()
		switch {
		case induction.isTest(call, ref.Index()):
			tests = append(tests, call)
		case induction.increments.Contains(call):
			for _, incrementRef := range call.Outputs[0].Refs {
				if !induction.isBackArgument(incrementRef, inductionIndex) {
					return
				}
			}
		case induction.isBackArgument(ref, inductionIndex):
		case isUnusedExpression(call):
		default:
			return
		}
	}
	for _, test := range tests {
		induction.replaceTest(test)
	}
}

// Whether 'call' compares the induction variable with a value that
// doesn't change in the loop.
func (induction *inductionT) isTest(call *CallNodeT, iIndex int) bool {
	return CallComparison(call) != token.ILLEGAL &&
		induction.loop.isBoundOutside(call.Inputs[1-iIndex])
}

// Whether 'ref' is the argument that one of the jumps back passes for
// the induction variable, which is the loop lambda's parameter
// 'inductionIndex'.
func (induction *inductionT) isBackArgument(ref *ReferenceNodeT, inductionIndex int) bool {
	return ref.Index() == inductionIndex+1 &&
		slices.ContainsFunc(induction.loop.BackEdges,
			func(back *LoopBlockT) bool { return back.End == ref.Parent() })
}

// Whether 'call' is arithmetic whose output is unused, or is used only
// by other such calls.  The reduced values' old calls are like this
// until the simplifier removes them.
func isUnusedExpression(call *CallNodeT) bool {
	if !hasExpression(call) {
		return false
	}
	for _, ref := range call.Outputs[0].Refs {
		if !isUnusedExpression(ref.Parent()) {
			return false
		}
	}
	return true
}

// Replaces 'test', which compares the induction variable i with n, a
// value bound outside the loop lambda, with a comparison of p, the
// parameter holding x*i + y, with L = x*n + y.  L is computed once, just
// before the call that binds the loop lambda, by copying the calls that
// computed x*i + y with n in place of i.  Everything they use other than
// i is bound outside the loop lambda, and so is in scope there.
// For i == n the test becomes p == L.  For i < n it becomes p < L if x
// is positive and L < p if x is negative, as multiplying by a negative
// number reverses the order; n < i is done the same way.
func (induction *inductionT) replaceTest(test *CallNodeT) {
	reduced := induction.reduced
	loop := induction.loop
	iIndex := 0
	if test.InputVariable(1) == induction.variable {
		iIndex = 1
	}
	nIndex := 1 - iIndex
	n := test.Inputs[nIndex]
	limit := induction.copyChain(reduced.chain, n, loop.Start.Parent())
	if CallComparison(test) == token.LSS && reduced.coefficient < 0 {
		iIndex, nIndex = nIndex, iIndex
	}
	ReplaceInput(test.Inputs[iIndex], MakeReferenceNode(reduced.param))
	ReplaceInput(test.Inputs[nIndex], MakeReferenceNode(limit))
}
