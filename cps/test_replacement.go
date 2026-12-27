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
// A test may also be of one of the increments of 'i', i + s, as it is in
// a loop whose test is at the bottom, after the increment.  The test
// i + s < n is then i < n - s, with n - s computed before the loop, and
// is replaced in the same way.  This is done only for i == n and for a
// signed 'i'.  With an unsigned 'i', n - s wraps around for a common n,
// zero, with a positive step: the loop 'i++; if n <= i { break }', with
// n = 0, stops after the first iteration, but its test would become
// 'n - 1 <= i', which wraps to the largest value.  i + s == n is i ==
// n - s however they wrap.
//
// x*i + y and x*n + y are assumed not to wrap around, as they would in
// a loop that runs zero times because 'n' is a large negative number,
// and neither are i + s and n - s.

package cps

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// If the only uses of the induction variable, other than by calls whose
// outputs are unused, are its increments, the jumps back that pass it or
// its increments, and tests of it or of its increments against values
// that don't change in the loop, replaces those tests with tests of
// induction.reduced.
func (induction *inductionT) replaceTests() {
	inductionIndex := slices.Index(induction.loop.Start.Outputs, induction.variable)
	tests := []*CallNodeT{}
	incrementTests := []*CallNodeT{}
	for _, ref := range induction.variable.Refs {
		call := ref.Parent()
		switch {
		case induction.isTest(call, ref.Index()):
			tests = append(tests, call)
		case induction.increments.Contains(call):
			for _, incrementRef := range call.Outputs[0].Refs {
				user := incrementRef.Parent()
				switch {
				case induction.isBackArgument(incrementRef, inductionIndex):
				case induction.isTest(user, incrementRef.Index()) &&
					(CallComparison(user) == token.EQL || isSigned(induction.variable.Type)):
					incrementTests = append(incrementTests, user)
				default:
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
		iIndex := testIndex(test, induction.variable)
		induction.replaceTest(test, iIndex, test.Inputs[1-iIndex])
	}
	for _, test := range incrementTests {
		induction.replaceIncrementTest(test)
	}
}

// Whether 'typ' is a signed integer type, either an IntegerTypeT, which
// a back end converts integer types to, or a go/types basic type.
func isSigned(typ types.Type) bool {
	if typ == nil {
		return false
	}
	integerType, isIntegerType := typ.(IntegerTypeT)
	if isIntegerType {
		_, signed := integerType.IntegerSize()
		return signed
	}
	basic, isBasic := typ.Underlying().(*types.Basic)
	return isBasic && basic.Info()&types.IsInteger != 0 && basic.Info()&types.IsUnsigned == 0
}

// The index of the input of 'test', a comparison, that is 'vart'.
func testIndex(test *CallNodeT, vart *VariableT) int {
	if test.InputVariable(1) == vart {
		return 1
	}
	return 0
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

// Replaces 'test', which compares the induction variable i, or one of
// its increments, which is input 'iIndex', with the other input, by a
// comparison of p, the parameter holding x*i + y, with L = x*n + y,
// where 'n' is a literal or a variable bound outside the call that binds
// the loop lambda.  L is computed once, just before that call, by
// copying the calls that computed x*i + y with n in place of i.
// Everything they use other than i is bound outside the loop lambda,
// and so is in scope there.  For i == n the test becomes p == L.  For
// i < n it becomes p < L if x is positive and L < p if x is negative,
// as multiplying by a negative number reverses the order; n < i is done
// the same way.
func (induction *inductionT) replaceTest(test *CallNodeT, iIndex int, n NodeT) {
	reduced := induction.reduced
	loop := induction.loop
	nIndex := 1 - iIndex
	limit := induction.copyChain(reduced.chain, n, loop.Start.Parent())
	if CallComparison(test) == token.LSS && reduced.coefficient < 0 {
		iIndex, nIndex = nIndex, iIndex
	}
	ReplaceInput(test.Inputs[iIndex], MakeReferenceNode(reduced.param))
	ReplaceInput(test.Inputs[nIndex], MakeReferenceNode(limit))
}

// Replaces 'test', which compares an increment of the induction variable
// i, i + s, with m, a value bound outside the loop lambda, by a
// comparison of i with m - s (see replaceTest).  The increment computes
// i + c or i - c, for a literal c, and a copy of it with m in place of i
// and -c in place of c computes m - s.  It is put just before the call
// that binds the loop lambda.
func (induction *inductionT) replaceIncrementTest(test *CallNodeT) {
	iIndex := 0
	incremented := test.InputVariable(1)
	if incremented != nil && induction.increments.Contains(incremented.Binder) {
		iIndex = 1
	}
	increment := test.InputVariable(iIndex).Binder
	c, _ := literalInt(increment.Inputs[1])
	literal := MakeLiteral(constant.MakeInt64(-c), nodeType(increment.Inputs[1]))
	WrapIntLiteral(literal)
	output := copyVariable(increment.Outputs[0])
	limit := MakeCall(increment.Primop, []*VariableT{output},
		CopyNodeTree(test.Inputs[1-iIndex]), literal)
	limit.source = increment.source
	InsertCallParent(induction.loop.Start.Parent(), limit)
	n := MakeReferenceNode(output)
	induction.replaceTest(test, iIndex, n)
	Erase(n)
}
