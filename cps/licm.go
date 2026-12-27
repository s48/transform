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
// Calls without side effects are moved (see SideAffectorT), wherever
// they are in the loop.  A call that may trap must stay, as a call in a
// conditional in the loop, or in a loop that runs zero times, may never
// have been done, and moving it would do it anyway.  A call that
// allocates must stay, as each time around the loop gets a new object.
//
// A call that reads memory, and has no other side effects, is moved if
// nothing in the loop writes, so that it reads the same values each
// time around.  Reading may fault, as a read through a nil pointer
// does, so a read is moved only if the loop would have done it whenever
// it is entered: the read must be in a block that every iteration goes
// through, the first included, and the call that binds the loop lambda
// must be just before the loop's only entry, so that the moved read is
// done only when the loop is entered.  A loop whose test is in its
// header leaves before its body, so only the header's reads move.
// Rotating loops (see rotate_loop.go) puts the test at the bottom, after the
// body, and then the body's reads move too.
//
// The loops in a procedure are done from the most deeply nested
// outward, so that a call moved out of a loop that is in another loop
// may then be moved out of that one too.  Only calls in a loop's own
// blocks, which include those of the loops in it, are moved.  Calls
// after the loop's exits that are still in the loop lambda are done once
// anyway, and calls in procedures in the loop are not in its blocks.

package cps

import (
	"github.com/s48/transform/util"
)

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

// Moves the calls in the loop's blocks that can be done once, before the
// loop, to just before the call that binds the loop lambda.  Calls
// without side effects move from any of the blocks.  If nothing in the
// loop writes, reads move from the blocks that every iteration goes
// through, if the binding call is just before the loop's only entry or
// can be moved there (see bindAtEntry), which is done when the first of
// them moves.  The blocks are walked in order, header first, each from
// its start to its end, so a call is reached after any calls in the loop
// that bind its inputs, which are its ancestors.  If those have been
// moved, its inputs are now bound outside and it can move too.
func (loop *LoopBlockT) hoistInvariants() {
	binder := loop.Start.Parent()
	readsMove := !loop.writesState()
	var everyIteration util.SetT[*LoopBlockT]
	if readsMove {
		everyIteration = loop.everyIterationBlocks()
	}
	atEntryKnown := false
	atEntry := false
	for _, block := range loop.LoopBlocks {
		call := block.Start
		for call != block.End {
			next := call.Next[0]
			if loop.isInvariant(call) {
				moveCall(call, binder)
			} else if readsMove && everyIteration.Contains(block) && loop.isInvariantRead(call) {
				if !atEntryKnown {
					atEntry = loop.bindAtEntry()
					atEntryKnown = true
				}
				if atEntry {
					moveCall(call, binder)
				}
			}
			call = next
		}
	}
}

// Whether 'call', which is in one of the loop's blocks, can be done
// before the loop wherever it is in the loop: it is not a lambda, it has
// one next call, it has no side effects, and its inputs are literals or
// variables bound outside the call that binds the loop lambda.
func (loop *LoopBlockT) isInvariant(call *CallNodeT) bool {
	return call.SideEffects() == 0 && loop.hasInvariantInputs(call)
}

// Whether 'call', which is in one of the loop's blocks, is a read that
// gives the same values each time around the loop if nothing in the loop
// writes: it is not a lambda, it has one next call, its only side effect
// is reading state, and its inputs are literals or variables bound
// outside the call that binds the loop lambda.
func (loop *LoopBlockT) isInvariantRead(call *CallNodeT) bool {
	return call.SideEffects() == ReadsState && loop.hasInvariantInputs(call)
}

// Whether 'call' is not a lambda, has one next call, and has only inputs
// that are literals or variables bound outside the call that binds the
// loop lambda.
func (loop *LoopBlockT) hasInvariantInputs(call *CallNodeT) bool {
	if call.IsLambda() || len(call.Next) != 1 {
		return false
	}
	for _, input := range call.Inputs {
		if !loop.isBoundOutside(input) {
			return false
		}
	}
	return true
}

// Whether any call in the loop's blocks may change state.
func (loop *LoopBlockT) writesState() bool {
	for _, block := range loop.LoopBlocks {
		for call := block.Start; ; call = call.Next[0] {
			if call.SideEffects()&WritesState != 0 {
				return true
			}
			if call == block.End {
				break
			}
		}
	}
	return false
}

// The loop's blocks that every iteration goes through before it ends,
// so that each of them is done whenever the loop is entered.  An
// iteration ends by going back to the header or by leaving the loop, by
// going to a block outside it or by going nowhere, as a return does.
// The blocks are those that dominate each block in which an iteration
// can end.  The header is one of them, and if the header can leave the
// loop, it is the only one.
func (loop *LoopBlockT) everyIterationBlocks() util.SetT[*LoopBlockT] {
	ends := append([]*LoopBlockT{}, loop.BackEdges...)
	for _, block := range loop.LoopBlocks {
		leaves := len(block.Next) == 0
		for _, next := range block.Next {
			if !IsInLoop(next, loop) {
				leaves = true
			}
		}
		if leaves {
			ends = append(ends, block)
		}
	}
	blocks := util.NewSet[*LoopBlockT]()
	for _, block := range loop.LoopBlocks {
		isEvery := true
		for _, end := range ends {
			if !dominates(block, end) {
				isEvery = false
				break
			}
		}
		if isEvery {
			blocks.Add(block)
		}
	}
	return blocks
}

// Whether every path from the procedure's entry to 'block' goes through
// 'dominator'.  A block dominates itself.  The entry is the only block
// that is its own dominator.
func dominates(dominator *LoopBlockT, block *LoopBlockT) bool {
	for {
		if block == dominator {
			return true
		}
		if block.dominator == block || block.dominator == nil {
			return false
		}
		block = block.dominator
	}
}

// Whether the call that binds the loop lambda is just before the loop's
// only entry, a jump to the loop lambda, so that a call moved to just
// before it is done only when the loop is entered.  If the loop has one
// entry that is elsewhere, the binding call is moved to just before it,
// which is in the binding call's body, as the entry jumps to the lambda
// that it binds.  Everything that the loop lambda uses is in scope there
// too.  This is done only if the binding call binds nothing but the loop
// lambda, as its body might use another lambda that it binds somewhere
// other than in the entry.
func (loop *LoopBlockT) bindAtEntry() bool {
	binder := loop.Start.Parent()
	if len(loop.Entries) != 1 {
		return false
	}
	entry := loop.Entries[0].End
	if binder.Next[0] == entry {
		return true
	}
	if len(binder.Inputs) != 1 {
		return false
	}
	moveCall(binder, entry)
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
