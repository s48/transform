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
	"go/token"
	"math"

	. "github.com/s48/transform/cps"
)

// A loop that is done more times than this is treated as if the number
// weren't known.  This only limits how long the counting takes.
const maxTripCount = 1 << 16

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
	first, isLiteral := LiteralInt(start)
	last, isLiteralLimit := LiteralInt(limit)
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
	value, isInt := LiteralWord(node)
	return nil, offset + value, isInt
}

// The constant that 'call' adds to its first input to get its output, if
// that is what it does.
func addedConstant(call *CallNodeT) (int64, bool) {
	expression, k := CallExpression(call)
	if expression == NoExpression {
		return 0, false
	}
	value, isInt := LiteralWord(call.Inputs[1])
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
