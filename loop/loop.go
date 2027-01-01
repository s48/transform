// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Optimizations of loops.  This file has what several of them use: the type
// for blocks and loops, finding the tests that leave a loop, and utilities
// for changing loops.

package loop

import (
	"go/token"
	"go/types"
	"slices"

	. "github.com/s48/transform/cps"
)

// A basic block and its place in the loops of its procedure (see
// GenericLoopBlockT).  A loop is represented by the block that is its
// header.
type loopBlockT struct {
	GenericLoopBlockT[*loopBlockT]
}

func makeLoopBlock() *loopBlockT {
	return &loopBlockT{}
}

// The headers of the loops in 'proc', a proc lambda, as FindLoopBlocks
// finds them.
func findLoops(proc *CallNodeT) []*loopBlockT {
	_, headers := FindLoopBlocks(proc, makeLoopBlock)
	return headers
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

// The variable or literal that every jump into the loop passes for its
// lambda's parameter 'index', or nil if they don't all pass the same one.
func (loop *loopBlockT) entryArgument(index int) NodeT {
	first := loop.Entries[0].End.Inputs[index+1]
	for _, entry := range loop.Entries[1:] {
		if !SameValue(first, entry.End.Inputs[index+1]) {
			return nil
		}
	}
	return first
}

// A test that is done on every trip through a loop and that compares a value
// that is stepped with a limit that doesn't change.  Let p be the loop
// lambda's parameter 'paramIndex'.  The jump back passes p + 'step' for it,
// and the value that is tested is either p, and 'offset' is zero, or
// p + 'step', and 'offset' is 'step'.
type loopTestT struct {
	call        *CallNodeT
	testedIndex int // which input of 'call' is the value that is tested
	// Which arm of 'call' goes on in the loop.  The arm isn't kept itself
	// because it may be another of the loop's tests, which can be replaced.
	armIndex   int
	paramIndex int
	offset     int64
	step       int64
	// The number of times that the loop is done if only this test leaves
	// it, or zero if this isn't known.
	trips int
}

// The input of the test that the tested value is compared with.
func (test *loopTestT) limit() NodeT {
	return test.call.Inputs[1-test.testedIndex]
}

// The loop's tests (see loopTestT).  The loop must have no loops in it.
//
// The loop must have only one jump back.  Each of the loop lambda's
// parameters is matched with the argument that the jump passes for it, to
// find those where:
//   - The argument is the parameter plus a constant, the step.
//   - Either the parameter or the argument is compared with a value that is
//     bound outside the loop.
//   - One arm of that test dominates the jump back, so that the test is done
//     on every trip.  The other arm must then leave the loop, as it can't
//     get to the jump back.
//
// It doesn't matter what other conditionals there are.  They might leave
// the loop early, but until then the tests go the same way each time as
// they would without them.
func (loop *loopBlockT) findTests() []*loopTestT {
	tests := []*loopTestT{}
	if len(loop.BackEdges) != 1 {
		return tests
	}
	jump := loop.BackEdges[0].End
	for i, param := range loop.Start.Outputs {
		if param == nil {
			continue
		}
		base, step, isInt := splitOffset(jump.Inputs[i+1])
		if !isInt || base != param || step == 0 {
			continue
		}
		addTests := func(tested *VariableT, offset int64) {
			for _, ref := range tested.Refs {
				armIndex := loop.testArm(ref)
				if armIndex == -1 {
					continue
				}
				test := &loopTestT{
					call:        ref.Parent(),
					testedIndex: ref.Index(),
					armIndex:    armIndex,
					paramIndex:  i,
					offset:      offset,
					step:        step,
				}
				test.trips = test.countTrips(loop.entryArgument(i))
				tests = append(tests, test)
			}
		}
		addTests(param, 0)
		addTests(jump.InputVariable(i+1), step)
	}
	return tests
}

// If 'tested' is an input of a test that is done on every trip through the
// loop and that compares it with a value that is bound outside the loop,
// this is the index of the test's arm that goes on in the loop.  Otherwise
// it is -1.
func (loop *loopBlockT) testArm(tested *ReferenceNodeT) int {
	test := tested.Parent()
	if CallComparison(test) == token.ILLEGAL || len(test.Next) != 2 ||
		!loop.isBoundOutside(test.Inputs[1-tested.Index()]) {

		return -1
	}
	return slices.IndexFunc(test.Next, func(arm *CallNodeT) bool {
		return Dominates(arm.Block.(*loopBlockT), loop.BackEdges[0])
	})
}

// Whether 'test' can be used to do the loop's trips in groups, either by
// unrolling it or by vectorizing it.  It must be '<', and what is tested must
// be stepped towards the limit.  The jump back must follow it with no other
// conditionals between them, as they are both copied.  The step must be added
// by one call, which is copied to compute the new limits.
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

// Adds a conditional to 'calls' that does the same comparison as 'test' on
// copies of 'tested' and 'limit'.  Arm 'index' is whatever is added next and
// the other one is 'other'.  The comparison goes to arm test.armIndex where
// 'test' goes on in the loop.
func (test *loopTestT) addTest(
	calls *CallsT,
	tested NodeT,
	limit NodeT,
	index int,
	other *CallNodeT,
) {
	inputs := make([]any, 2)
	inputs[test.testedIndex] = CopyNodeTree(tested)
	inputs[1-test.testedIndex] = CopyNodeTree(limit)
	calls.BuildTest(test.call.Primop, index, other, inputs...)
	calls.SetLastSource(test.call.Source())
}

// Whether 'typ' is a signed integer type.
func isSigned(typ types.Type) bool {
	integerType, isInteger := typ.(IntegerTypeT)
	if !isInteger {
		return false
	}
	_, signed := integerType.IntegerSize()
	return signed
}

// The first jump to 'lambdaVar' that is in 'lambda'.
func jumpIn(lambdaVar *VariableT, lambda *CallNodeT) *CallNodeT {
	index := slices.IndexFunc(lambdaVar.Refs,
		func(ref *ReferenceNodeT) bool { return IsAncestor(ref, lambda) })
	return lambdaVar.Refs[index].Parent()
}

// Adds 'node' as a new last input of 'jump'.
func addJumpInput(jump *CallNodeT, node NodeT) {
	jump.Inputs = append(jump.Inputs, nil)
	AttachInput(jump, len(jump.Inputs)-1, node)
	MarkChanged(jump)
}

// Binds 'vart' to 'lambda' just before 'before'.  'primopName' is "let" or
// "letrec".
func bindLambda(
	primopName string,
	vart *VariableT,
	lambda *CallNodeT,
	before *CallNodeT,
) {
	calls := MakeCalls()
	calls.BuildVarCall(primopName, vart, lambda)
	calls.InsertBefore(before)
}
