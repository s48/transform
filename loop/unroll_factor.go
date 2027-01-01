// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Unrolling loops by a factor.
//
// A loop that is done too many times to be replaced by copies (see
// unroll.go) is made to do several iterations at a time, with one test for
// all of them.  If the number of times that the loop is done is known and is
// a multiple of the factor then it can only end after the last of these
// iterations.  That is what is described here.  Other loops need a second
// loop for the iterations that are left over (see unroll_groups.go).
//
// The test is usually at the bottom, which is where RotateLoops puts it, but
// it can be anywhere that every trip goes through (see findTests).  For a
// loop lambda L with parameters p and s, unrolling
//
//	(letrec ((L (lambda (p s)
//	              <body> (if (< p limit) (jump L p+1 s2) <leave>))))
//	  ... (jump L start 0) ...)
//
// by three gives
//
//	(letrec ((L (lambda (p s)
//	              <body>
//	              (let ((L1 (lambda (p s)
//	                          <body>
//	                          (let ((L2 (lambda (p s)
//	                                      <body>
//	                                      (if (< p limit) (jump L p+1 s2) <leave>))))
//	                            (jump L2 p+1 s2)))))
//	                (jump L1 p+1 s2)))))
//	  ... (jump L start 0) ...)
//
// The simplifier then puts L1 and L2 where the jumps to them are, as there
// is only one to each.
//
// This is done after the induction variables have been reduced.  Each
// address that a loop uses is then a pointer that it steps, and in the
// copies it is that pointer plus a constant.  If the loop were unrolled
// first then every copy would get pointers of its own to step.

package loop

import (
	"slices"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// The largest factor that is used.  The larger it is the less each further
// iteration saves.
const maxUnrollFactor = 8

// The largest size (see CodeSize) that a loop can have after it is unrolled,
// including the calls that the simplifier then removes.  This allows a dot
// product of two slices, whose size is 12, to be unrolled by eight.
const maxFactorSize = 120

// Unrolls the innermost loops in 'top', a procedure, and in the procedures
// in it, by the largest factors that they allow.  Returns true if anything
// was changed, in which case 'top' needs to be resimplified.
//
// This should be done only once to a procedure, as the loops that it makes
// might be unrolled again.  The loops are found again after each one that is
// unrolled, as that changes the blocks.
func UnrollLoopsByFactor(top *CallNodeT) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		done := util.NewSet[*CallNodeT]()
		for {
			blocks, headers := FindLoopBlocks(proc, makeLoopBlock)
			change := false
			for _, loop := range headers {
				if done.Contains(loop.Start) {
					continue
				}
				done.Add(loop.Start)
				if loop.unrollByFactor(blocks, done) {
					change = true
					break // 'blocks' is now out of date
				}
			}
			if !change {
				break
			}
		}
	}
	return !top.IsSimplified()
}

// Unrolls the loop, or returns false, changing nothing, if it has loops in
// it, it has no suitable test, or there is no factor for it.  'blocks' has
// all of the blocks in the loop's procedure, as FindLoopBlocks returns them.
// If this makes a second loop then its lambda is added to 'done'.
func (loop *loopBlockT) unrollByFactor(
	blocks []*loopBlockT,
	done util.SetT[*CallNodeT],
) bool {
	lambda := loop.Start
	loopVar := LambdaBinding(lambda)
	if 0 < len(loop.LoopChildren) || loopVar == nil ||
		len(lambda.Parent().Inputs) != 1 {

		return false
	}
	tests := loop.findTests()
	if len(tests) == 0 {
		return false
	}
	exits := loop.findExits(blocks)
	// A loop that is over the limit is too large for a factor of two.
	size := CodeSize(lambda, maxFactorSize/2, slices.Concat(exits...)...)
	maxFactor := min(maxUnrollFactor, maxFactorSize/size)
	trips := tripCount(tests)
	factor := min(maxFactor, trips-1)
	for 1 < factor && trips%factor != 0 {
		factor -= 1
	}
	if factor < 2 {
		grouped := loop.unrollInGroups(tests, trips, maxFactor, exits)
		if grouped == nil {
			return false
		}
		done.Add(grouped)
		return true
	}

	loop.moveExits(exits)
	// Only the last copy keeps the tests that decide the number of trips.
	last := CopyNodeTree(lambda).(*CallNodeT)
	for _, test := range tests {
		if test.trips != 0 {
			ReplaceNext(test.call, DetachNext(test.call.Next[test.armIndex]))
		}
	}
	copies := []*CallNodeT{lambda}
	for len(copies) < factor-1 {
		copies = append(copies, CopyNodeTree(lambda).(*CallNodeT))
	}
	chainCopies(loopVar, append(copies, last))
	return true
}

// Makes each of 'copies' but the last, which are copies of a loop's lambda,
// jump to the next one instead of to 'loopVar'.  Each one is bound just
// before the jump to it.  The loop has one jump back, so each copy does too.
func chainCopies(loopVar *VariableT, copies []*CallNodeT) {
	for i, copied := range copies[:len(copies)-1] {
		jump := jumpIn(loopVar, copied)
		next := MakeVariable(copied.Name, nil)
		ReplaceInput(jump.Inputs[0], MakeReferenceNode(next))
		bindLambda("let", next, copies[i+1], jump)
	}
}

// The first jump to 'lambdaVar' that is in 'lambda'.
func jumpIn(lambdaVar *VariableT, lambda *CallNodeT) *CallNodeT {
	index := slices.IndexFunc(lambdaVar.Refs,
		func(ref *ReferenceNodeT) bool { return IsAncestor(ref, lambda) })
	return lambdaVar.Refs[index].Parent()
}
