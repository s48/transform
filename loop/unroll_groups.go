// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Unrolling loops by a factor when the number of iterations isn't known, or
// isn't a multiple of the factor.
//
// The iterations are done in groups by a new loop that has no tests between
// the iterations in a group.  Once there are too few left for a group they
// are done by the original loop.  For a loop lambda L with parameters p and
// s, unrolling
//
//	(letrec ((L (lambda (p s)
//	              <body> (if (< p limit) (jump L p+1 s2) <leave>))))
//	  ... (jump L start 0) ...)
//
// by three gives
//
//	(let ((M limit - 2) (E limit - 1))
//	  (letrec ((L <as before>))
//	    (letrec ((G (lambda (p s)
//	                  <body> <body> <body>
//	                  (if (< p M)
//	                      (jump G p+1 s2)
//	                      (if (< p limit) (jump L p+1 s2) <leave>)))))
//	      ... (if (< start E) (jump G start 0) (jump L start 0)) ...)))
//
// The three bodies are lambdas that are bound and jumped to as in
// unroll_factor.go.
//
// A group can be done if the tests in all but its last iteration would go on
// in the loop, and the test in its last iteration is still done.  So after a
// group there can be another if the test would go on two iterations from
// now, which is when p < limit - 2.  If there can't be, the test itself is
// done, and the loop may be over.  If the number of iterations is a multiple
// of the factor then L is never used.
//
// Pointers are assumed not to wrap around, as they are when tests are
// replaced (see test_replacement.go).  Integers can, as 'limit' may be close
// to the smallest one.  Then M is larger than 'limit', which is also tested
// before jumping to G.  If M didn't wrap then nothing that is compared with
// it or with E in place of 'limit' does either.
//
// If an integer starts as a literal, as in most loops, then start + 1 can be
// computed here and compared with 'limit', and E isn't needed.  'limit' is
// then large enough that M can't wrap, so that isn't tested either.

package loop

import (
	"go/constant"
	"go/token"
	"slices"

	. "github.com/s48/transform/cps"
)

// The smallest factor that is worth using.  Each copy saves the test, and
// the steps of any pointers that can be added to the offsets of loads and
// stores instead.  A loop that is too large for this factor has a body that
// takes much longer than that, so there is little to gain, and it can be
// less than the cost of the tests that are done before the loop.
const minGroupFactor = 4

// Unrolls the loop, which has 'tests' and 'exits', as described above, and
// returns the lambda for the new loop.  Returns nil, changing nothing, if
// none of the tests can be used or the factor would be too small.  'trips' is
// the number of times that the loop is done, or zero if this isn't known.
func (loop *loopBlockT) unrollInGroups(
	tests []*loopTestT,
	trips int,
	factor int,
	exits [][]*CallNodeT,
) *CallNodeT {
	if trips != 0 {
		factor = min(factor, trips/2)
	}
	index := slices.IndexFunc(tests, loop.canGroup)
	if factor < minGroupFactor || index == -1 {
		return nil
	}
	test := tests[index]
	lambda := loop.Start
	loopVar := LambdaBinding(lambda)
	entries := Filter(
		func(ref *ReferenceNodeT) bool { return !IsAncestor(ref, lambda) },
		loopVar.Refs)
	loop.moveExits(exits)

	groupLimit := loop.limitBefore(test, factor-1)
	copies := make([]*CallNodeT, factor)
	for i := range copies {
		copies[i] = CopyNodeTree(lambda).(*CallNodeT)
	}
	for _, copied := range copies[:factor-1] {
		arm := armAbove(jumpIn(loopVar, copied))
		ReplaceNext(arm.Parent(), DetachNext(arm))
	}
	groupVar := MakeVariable("group", nil)
	addGroupTest(test, copies[factor-1], loopVar, groupVar, groupLimit)

	letrec := MakeCall(LookupPrimop("letrec"), []*VariableT{groupVar})
	letrec.Inputs = make([]NodeT, 1)
	InsertCallParent(lambda.Parent().Next[0], letrec)
	AttachLambda(letrec, 0, copies[0])
	MarkChanged(letrec)
	chainCopies(loopVar, copies)

	if trips != 0 {
		// There is at least one group.
		for _, ref := range entries {
			ReplaceInput(ref, MakeReferenceNode(groupVar))
		}
	} else {
		// What the parameter starts as is compared, and not what is tested.
		firstSteps := factor - 2
		if test.offset != 0 {
			firstSteps += 1
		}
		for _, ref := range entries {
			jump := ref.Parent()
			first := test.literalFirst(jump.Inputs[test.paramIndex+1], firstSteps,
				factor-1)
			if first != nil {
				enterGroups(test, jump, groupVar, first, test.limit(), nil)
			} else {
				firstLimit := loop.limitBefore(test, firstSteps)
				enterGroups(test, jump, groupVar,
					jump.Inputs[test.paramIndex+1], firstLimit, groupLimit)
				Erase(firstLimit)
			}
		}
	}
	Erase(groupLimit)
	return copies[0]
}

// Whether 'test' can be used to unroll the loop in groups.  It must
// be '<', and what is tested must be stepped towards the limit.  The jump
// back must follow it with no other conditionals between them, as they are
// both copied.  The step must be added by one call, which is copied to
// compute the new limits.
func (loop *loopBlockT) canGroup(test *loopTestT) bool {
	jump := loop.BackEdges[0].End
	param := loop.Start.Outputs[test.paramIndex]
	// It goes on while the tested value is less than the limit, or is no
	// more than it, if the value is input 0 and goes on in arm 0 or if
	// neither is so.
	isBelow := test.testedIndex == test.armIndex
	return CallComparison(test.call) == token.LSS &&
		isBelow == (0 < test.step) &&
		armAbove(jump).Parent() == test.call &&
		jump.InputVariable(test.paramIndex+1).Binder.InputVariable(0) == param
}

// The arm of a conditional that leads to 'call' with no other conditionals
// after it.
func armAbove(call *CallNodeT) *CallNodeT {
	for len(call.Parent().Next) == 1 {
		call = call.Parent()
	}
	return call
}

// The limit of 'test' minus 'count' times its step.  This is computed just
// before the call that binds the loop's lambda, by a copy of the call that
// adds the step.  That adds or subtracts a literal c, possibly multiplied by
// an element size, so the copy has -'count'*c in its place.
func (loop *loopBlockT) limitBefore(test *loopTestT, count int) NodeT {
	if count == 0 {
		return CopyNodeTree(test.limit())
	}
	increment := loop.BackEdges[0].End.InputVariable(test.paramIndex + 1).Binder
	c, _ := literalWord(increment.Inputs[1])
	literal := MakeLiteral(constant.MakeInt64(-int64(count)*c),
		ValueType(increment.Inputs[1]))
	WrapIntLiteral(literal)
	output := MakeVariableLike(increment.Outputs[0])
	limit := MakeCall(increment.Primop, []*VariableT{output},
		CopyNodeTree(test.limit()), literal)
	limit.SetSource(increment.Source())
	InsertCallParent(loop.Start.Parent(), limit)
	return MakeReferenceNode(output)
}

// 'lambda' is a copy of the lambda of a loop that has 'test'.  Puts a test
// before the copy of 'test' in it that compares the same value with
// 'groupLimit' and then jumps to 'groupVar' instead of to 'loopVar'.
func addGroupTest(
	test *loopTestT,
	lambda *CallNodeT,
	loopVar *VariableT,
	groupVar *VariableT,
	groupLimit NodeT,
) {
	arm := armAbove(jumpIn(loopVar, lambda))
	original := arm.Parent()
	again := CopyNodeTree(arm).(*CallNodeT)
	jump := again
	for len(jump.Next) == 1 {
		jump = jump.Next[0]
	}
	ReplaceInput(jump.Inputs[0], MakeReferenceNode(groupVar))
	parent := original.Parent()
	index := original.Index()
	DetachNext(original)
	groupTest := test.makeTest(original.Inputs[test.testedIndex], groupLimit, again,
		original)
	AttachNext(parent, groupTest, index)
}

// If 'start', the first value of the parameter that 'test' steps, is an
// integer literal, returns a literal for 'start' plus 'count' steps.
// Returns nil if it isn't one, or if that value wraps around.  Also returns
// nil if the limit could be past that value and still wrap when
// 'groupSteps' steps are subtracted from it.
func (test *loopTestT) literalFirst(start NodeT, count int, groupSteps int) NodeT {
	typ := ValueType(start)
	value, isLiteral := LiteralConstant(start)
	_, isInteger := typ.(IntegerTypeT)
	if !isLiteral || !isInteger {
		return nil
	}
	first := constant.BinaryOp(value, token.ADD,
		constant.MakeInt64(int64(count)*test.step))
	// The nearest limit that is past 'first' is one more than it, or one
	// less if the steps go down.
	past := int64(1)
	if test.step < 0 {
		past = -1
	}
	lowest := constant.BinaryOp(first, token.ADD,
		constant.MakeInt64(past-int64(groupSteps)*test.step))
	for _, x := range []constant.Value{first, lowest} {
		if !constant.Compare(x, token.EQL, WrapInt(x, typ)) {
			return nil
		}
	}
	return MakeLiteral(first, typ)
}

// Replaces 'jump', which enters a loop that has 'test', with one that goes
// to 'groupVar' instead if there are enough iterations for a group.  There
// are if 'first' compares with 'firstLimit' as the tested value does with
// the limit, and 'groupLimit' didn't wrap.  'groupLimit' is nil if it is
// known not to have.
func enterGroups(
	test *loopTestT,
	jump *CallNodeT,
	groupVar *VariableT,
	first NodeT,
	firstLimit NodeT,
	groupLimit NodeT,
) {
	toGroup := CopyNodeTree(jump).(*CallNodeT)
	ReplaceInput(toGroup.Inputs[0], MakeReferenceNode(groupVar))
	enter := test.makeTest(first, firstLimit, toGroup,
		CopyNodeTree(jump).(*CallNodeT))
	_, isInteger := ValueType(test.limit()).(IntegerTypeT)
	if isInteger && groupLimit != nil {
		enter = test.makeTest(groupLimit, test.limit(), enter,
			CopyNodeTree(jump).(*CallNodeT))
	}
	ReplaceNext(jump, enter)
}

// A conditional that does the same comparison as 'test' on copies of
// 'tested' and 'limit'.  It goes to 'goOn' where 'test' goes on in the loop,
// and otherwise to 'leave'.
func (test *loopTestT) makeTest(
	tested NodeT,
	limit NodeT,
	goOn *CallNodeT,
	leave *CallNodeT,
) *CallNodeT {
	inputs := make([]NodeT, 2)
	inputs[test.testedIndex] = CopyNodeTree(tested)
	inputs[1-test.testedIndex] = CopyNodeTree(limit)
	call := MakeCall(test.call.Primop, nil, inputs...)
	call.SetSource(test.call.Source())
	call.Next = make([]*CallNodeT, 2)
	AttachNext(call, goOn, test.armIndex)
	AttachNext(call, leave, 1-test.armIndex)
	return call
}
