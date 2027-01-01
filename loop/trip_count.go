// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Finding how many times a loop is done.
//
// This is for loops where one of the loop lambda's parameters changes
// by the same amount on every trip and is compared, on every trip,
// with a limit that doesn't change.  Neither the parameter's first
// value nor the limit needs to be known for the number to be, just
// the distance between them.  For example, a loop over 64 elements of
// a slice, starting with element x, tests a pointer that starts as
// data + x against a limit of data + (x + 63).

package loop

import (
	"go/constant"
	"go/token"
	"math"
	"slices"

	. "github.com/s48/transform/cps"
)

// A loop that is done more times than this is treated as if the number
// weren't known.  This only limits how long the counting takes.
const maxTripCount = 1 << 16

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

// The number of times that a loop with these tests is done each time that it
// is entered, if it isn't left early, or zero if this isn't known.
//
// There can be several tests whose counts are known, as in
//
//	for i, j := 0, m; i < 40 && j != m+64; i, j = i+1, j+1 { ... }
//
// and the loop is left by the first of them to go the other way, so the
// number is the smallest of theirs.  None of them leaves the loop before
// the last trip.
func tripCount(tests []*loopTestT) int {
	trips := 0
	for _, test := range tests {
		if test.trips != 0 && (trips == 0 || test.trips < trips) {
			trips = test.trips
		}
	}
	return trips
}

// The number of times that the loop is done if only this test leaves it, or
// zero if this isn't known.  'start' is what every jump into the loop passes
// for the parameter, or nil if they don't all pass the same thing.
func (test *loopTestT) countTrips(start NodeT) int {
	if start == nil {
		return 0
	}
	limit := test.limit()
	startToLimit, isKnown := distance(start, limit)
	if !isKnown {
		return 0
	}
	comparison := CallComparison(test.call)
	past := test.offset - startToLimit // how far the tested value is past the limit
	trips := 1
	for {
		holds := false
		switch {
		case comparison == token.EQL:
			holds = past == 0
		case test.testedIndex == 0:
			holds = past < 0
		default:
			holds = 0 < past
		}
		if holds != (test.armIndex == 0) {
			break
		}
		trips += 1
		if maxTripCount < trips {
			return 0
		}
		past += test.step
	}
	if comparison == token.LSS &&
		!isOrdered(start, limit, test.offset, test.step, trips) {

		return 0
	}
	return trips
}

// Whether 'start' + 'offset' + j*'step' and 'limit' compare the same way as
// their distances from 'start' do, for each j less than 'trips'.  This
// isn't so if any of them wrap around.  Addresses are assumed not to, as
// they are when tests are replaced (see test_replacement.go).  Integers
// can, so 'start' and 'limit' must be literals, and all of the numbers must
// be small.  The arithmetic is on 64-bit values (see splitOffset), so none
// of the values can then be too large, but an unsigned one could be less
// than zero.
func isOrdered(start NodeT, limit NodeT, offset int64, step int64, trips int) bool {
	_, isInteger := ValueType(limit).(IntegerTypeT)
	if !isInteger {
		return true
	}
	first, isLiteral := literalInt(start)
	last, isLiteralLimit := literalInt(limit)
	if !isLiteral || !isLiteralLimit {
		return false
	}
	for _, value := range []int64{first, last, offset, step} {
		if value < math.MinInt32 || math.MaxInt32 < value {
			return false
		}
	}
	// The tested values go up or down, so only the first and the last of
	// them need checking.
	return isSigned(ValueType(limit)) ||
		(0 <= first+offset && 0 <= first+offset+int64(trips-1)*step)
}

// 'to' - 'from', if it can be seen to be a constant.  They may be
//   - x + c1 and x + c2, for any x, or two literals
//   - a + y*k and a + z*k, where the distance from y to z is a constant, as
//     for the addresses of two elements of the same slice
//
// or the second of these with constants added.
func distance(from NodeT, to NodeT) (int64, bool) {
	fromBase, fromOffset, isFromInt := splitOffset(from)
	toBase, toOffset, isToInt := splitOffset(to)
	if !isFromInt || !isToInt {
		return 0, false
	}
	offset := toOffset - fromOffset
	if fromBase == toBase {
		return offset, true
	}
	if fromBase == nil || toBase == nil || fromBase.Binder == nil ||
		toBase.Binder == nil {

		return 0, false
	}
	fromCall := fromBase.Binder
	toCall := toBase.Binder
	expression, k := CallExpression(fromCall)
	toExpression, toK := CallExpression(toCall)
	if expression == AddExpression {
		k = 1
		toK = 1
	} else if expression != ScaledAddExpression {
		return 0, false
	}
	if toExpression != expression || toK != k ||
		!SameValue(fromCall.Inputs[0], toCall.Inputs[0]) {

		return 0, false
	}
	between, isKnown := distance(fromCall.Inputs[1], toCall.Inputs[1])
	return offset + between*k, isKnown
}

// Splits the value of 'node' into a variable plus a constant.  If 'node' is
// an integer literal then the variable is nil.  If it is a variable that
// isn't computed by adding a constant to something, then the result is that
// variable and zero.  The bool is false if 'node' is anything else.
//
// The calls that are followed do their arithmetic on 64 bits, wrapping (see
// ExpressionPrimopT), and so does this, so the result is exact.
func splitOffset(node NodeT) (*VariableT, int64, bool) {
	offset := int64(0)
	for IsReferenceNode(node) {
		vart := node.(*ReferenceNodeT).Variable
		if vart.Binder == nil {
			return vart, offset, true
		}
		added, isAdded := addedConstant(vart.Binder)
		if !isAdded {
			return vart, offset, true
		}
		offset += added
		node = vart.Binder.Inputs[0]
	}
	value, isInt := literalWord(node)
	return nil, offset + value, isInt
}

// The constant that 'call' adds to its first input to get its output, if
// that is what it does.
func addedConstant(call *CallNodeT) (int64, bool) {
	expression, k := CallExpression(call)
	if expression == NoExpression {
		return 0, false
	}
	value, isInt := literalWord(call.Inputs[1])
	if !isInt {
		return 0, false
	}
	switch expression {
	case AddExpression:
		return value, true
	case SubtractExpression:
		return -value, true
	case ScaledAddExpression:
		return value * k, true
	}
	return 0, false
}

// The value of 'node' as 64 bits, if it is an integer literal.  Subtracting
// from an unsigned value is done by adding a literal that is too large for
// an int64, which this makes negative.
func literalWord(node NodeT) (int64, bool) {
	value, isConstant := LiteralConstant(node)
	if !isConstant || value.Kind() != constant.Int {
		return 0, false
	}
	signed, isInt64 := constant.Int64Val(value)
	if isInt64 {
		return signed, true
	}
	unsigned, isUint64 := constant.Uint64Val(value)
	return int64(unsigned), isUint64
}
