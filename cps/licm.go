// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Loop-invariant code motion.
//
// The loops are those that FindLoopBlocks finds, each of which starts
// with a jump lambda.  A call in a loop whose inputs are all literals or
// variables bound outside the loop computes the same values each time
// around, so it can be done once, before the loop starts.  Such calls
// are moved to just before the call that binds the loop lambda, where
// everything bound outside that call is in scope.  A moved call's
// outputs are then bound outside the loop, so the calls that use them
// may move too.
//
// Only calls without side effects are moved (see SideAffectorT).  A call
// that may trap must stay, as a call in a conditional in the loop, or in
// a loop that runs zero times, may never have been done, and moving it
// would do it anyway.  A call that reads memory must stay, as the loop
// may change what it reads, and so must a call that allocates, as each
// time around the loop gets a new object.
//
// The loops in a procedure are done from the most deeply nested
// outward, so that a call moved out of a loop that is in another loop
// may then be moved out of that one too.  Only calls in a loop's own
// blocks, which include those of the loops in it, are moved.  Calls
// after the loop's exits that are still in the loop lambda are done once
// anyway, and calls in procedures in the loop are not in its blocks.

package cps

// Moves the loop-invariant calls out of the loops in 'top', a procedure,
// and in the procedures in it.  Returns true if anything was changed, in
// which case 'top' needs to be resimplified.
//
// The loops are found again for each depth, as moving calls can change
// where blocks start: a call moved to just before a call that starts a
// block, as the first call of an arm of a conditional does, starts the
// block instead.  Moving calls doesn't change which loops there are or
// their depths.
func HoistLoopInvariants(top *CallNodeT) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		loops := findLoops(proc)
		maxDepth := 0
		for _, loop := range loops {
			maxDepth = max(maxDepth, loop.LoopDepth)
		}
		for depth := maxDepth; 1 <= depth; depth-- {
			if depth < maxDepth {
				loops = findLoops(proc)
			}
			for _, loop := range loops {
				if loop.LoopDepth == depth {
					loop.hoistInvariants()
				}
			}
		}
	}
	return !top.IsSimplified()
}

// Moves the calls in the loop's blocks that have no side effects and
// whose inputs are bound outside the call that binds the loop lambda to
// just before that call.  The blocks are walked in order, each from its
// start to its end, so a call is reached after any calls in the loop
// that bind its inputs, which are its ancestors.  If those have been
// moved, its inputs are now bound outside and it can move too.
func (loop *LoopBlockT) hoistInvariants() {
	binder := loop.Start.Parent()
	for _, block := range loop.LoopBlocks {
		call := block.Start
		for call != block.End {
			next := call.Next[0]
			if loop.isInvariant(call) {
				moveCall(call, binder)
			}
			call = next
		}
	}
}

// Whether 'call', which is in one of the loop's blocks, can be done
// before the loop: it is not a lambda, it has one next call, it has no
// side effects, and its inputs are literals or variables bound outside
// the call that binds the loop lambda.
func (loop *LoopBlockT) isInvariant(call *CallNodeT) bool {
	if call.IsLambda() || len(call.Next) != 1 || call.SideEffects() != 0 {
		return false
	}
	for _, input := range call.Inputs {
		if !loop.isBoundOutside(input) {
			return false
		}
	}
	return true
}

// Moves 'call', which has one next call, to just before 'before'.  The
// call's next call takes its place.
func moveCall(call *CallNodeT, before *CallNodeT) {
	parent := call.Parent()
	index := call.Index()
	next := DetachNext(call.Next[0])
	DetachNext(call)
	AttachNext(parent, next, index)
	MarkChanged(parent)
	MarkChanged(next)
	call.SetIsSimplified(false)
	InsertCallParent(before, call)
}
