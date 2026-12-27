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
// does, so a read is moved only if the loop would have done it: it must
// be done on every iteration, and it is done only if the loop's body is
// done at least once.  The reads in the loop's header are done whenever
// the loop starts.  Those in the rest of the loop are moved only from
// the blocks that each iteration goes through before it ends, and are
// guarded by a copy of the header's test (see addGuard).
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

// What is known about guarding the reads moved out of a loop.
type guardT int

const (
	guardNotNeeded  guardT = iota // no read has been moved from after the header
	guardMade                     // the guard is in place
	guardImpossible               // the loop doesn't have the guard's shape
)

// Moves the calls in the loop's blocks that can be done once, before the
// loop, to just before the call that binds the loop lambda.  Calls
// without side effects move from any of the blocks.  If nothing in the
// loop writes, reads move too: those in the header as they are, and
// those in the other blocks that every iteration goes through into a
// guard, a copy of the header's test, which addGuard makes when the
// first of them moves.  If it can't make the guard, those reads stay.
// The blocks are walked in order, header first, each from its start to
// its end, so a call is reached after any calls in the loop that bind
// its inputs, which are its ancestors.  If those have been moved, its
// inputs are now bound outside and it can move too.
func (loop *LoopBlockT) hoistInvariants() {
	binder := loop.Start.Parent()
	readsMove := !loop.writesState()
	var everyIteration util.SetT[*LoopBlockT]
	if readsMove {
		everyIteration = loop.everyIterationBlocks()
	}
	guard := guardNotNeeded
	for _, block := range loop.LoopBlocks {
		call := block.Start
		for call != block.End {
			next := call.Next[0]
			if loop.isInvariant(call) {
				moveCall(call, binder)
			} else if readsMove && everyIteration.Contains(block) && loop.isInvariantRead(call) {
				if block == loop {
					moveCall(call, binder)
				} else {
					guard = loop.needGuard(guard)
					if guard == guardMade {
						moveCall(call, binder)
					}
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

// The loop's blocks that every iteration goes through before it ends.
// An iteration ends by going back to the header, or by leaving the loop
// from a block other than the header, by going to a block outside it or
// by going nowhere, as a return does.  The blocks are those that
// dominate each block in which an iteration can end.  The header is one
// of them.  Leaving the loop from the header ends no iteration, as it
// happens before the iteration's body.
func (loop *LoopBlockT) everyIterationBlocks() util.SetT[*LoopBlockT] {
	ends := append([]*LoopBlockT{}, loop.BackEdges...)
	for _, block := range loop.LoopBlocks {
		if block == loop {
			continue
		}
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

// Puts a copy of the loop's first test just before the call that binds
// the loop lambda, so that the calls moved to just before that call are
// done only if the loop's body is done at least once.  Returns
// guardMade if it made the guard, and guardImpossible, changing nothing,
// if the loop doesn't have the shape this needs.  If 'guardStatus'
// isn't guardNotNeeded, the guard has already been made or found to be
// impossible, and this returns 'guardStatus'.
//
// The header must end with a test with two arms, one of which goes on in
// the loop and the other of which leaves it.  The loop lambda must be
// bound by a letrec, and the loop must have only one entry, a jump to
// the loop lambda.  The test's inputs must be literals, the loop
// lambda's parameters, or variables bound outside the letrec.  The
// leaving arm may use the loop lambda's parameters, but nothing else
// bound in the loop lambda, nor the loop lambda's own variable.
//
// If the entry doesn't follow the letrec, the letrec is first moved to
// just before the entry, which is in the letrec's body, as the entry
// jumps to the lambda that the letrec binds.  Everything that the loop
// lambda uses is in scope there too.  This is done only if the letrec
// binds nothing but the loop lambda, as the letrec's body might use
// another lambda that it binds somewhere other than in the entry.
//
// The leaving arm becomes the body of a new jump lambda, bound by a let
// just before the letrec, whose parameters stand for the loop lambda's
// parameters that the arm uses, and the arm is replaced by a jump to it.
// The copy of the test, after the let, has the jump's arguments in
// place of the loop lambda's parameters.  Its arm that goes on in the
// loop is the letrec, and its other arm jumps to the new lambda with the
// jump's arguments.  For a loop lambda L with parameters i and s:
//
//	(letrec ((L (lambda (i s) (if (< i n) <body> <leave using s>))))
//	  (jump L 0 0))
//
// becomes
//
//	(let ((exit (lambda (s2) <leave using s2>)))
//	  (if (< 0 n)
//	      (letrec ((L (lambda (i s) (if (< i n) <body> (jump exit s)))))
//	        (jump L 0 0))
//	      (jump exit 0)))
func (loop *LoopBlockT) needGuard(guardStatus guardT) guardT {
	if guardStatus != guardNotNeeded {
		return guardStatus
	}
	lambda := loop.Start
	binder := lambda.Parent()
	test := loop.End
	loopVar := LambdaBinding(lambda)
	if binder.Primop.Name() != "letrec" || loopVar == nil ||
		len(test.Next) != 2 || len(loop.Entries) != 1 {
		return guardImpossible
	}
	entry := loop.Entries[0].End
	if entry.Primop.Name() != "jump" ||
		!IsVarReferenceNode(entry.Inputs[0], loopVar) ||
		(binder.Next[0] != entry && len(binder.Inputs) != 1) {
		return guardImpossible
	}
	// The header's Next blocks are those of the test's arms, in the same
	// order.  Their Starts may no longer be the arms, as calls moved out of
	// the loop may have been the arms' first calls.
	leaveIndex := -1
	for i, next := range loop.Next {
		if !IsInLoop(next, loop) {
			if leaveIndex != -1 {
				return guardImpossible
			}
			leaveIndex = i
		}
	}
	if leaveIndex == -1 {
		return guardImpossible
	}
	leave := test.Next[leaveIndex]

	// The arguments that the entry passes for each of the loop lambda's
	// parameters.
	arguments := map[*VariableT]NodeT{}
	for i, param := range lambda.Outputs {
		arguments[param] = entry.Inputs[i+1]
	}
	guardInputs := make([]NodeT, len(test.Inputs))
	for i, input := range test.Inputs {
		ref, isRef := input.(*ReferenceNodeT)
		switch {
		case isRef && arguments[ref.Variable] != nil:
			guardInputs[i] = CopyNodeTree(arguments[ref.Variable])
		case loop.isBoundOutside(input):
			guardInputs[i] = CopyNodeTree(input)
		default:
			return guardImpossible
		}
	}

	// The references in the leaving arm to the loop lambda's parameters.
	paramRefs := map[*VariableT][]*ReferenceNodeT{}
	usable := true
	WalkCalls(leave, func(call *CallNodeT) {
		for _, input := range call.Inputs {
			ref, isRef := input.(*ReferenceNodeT)
			if !isRef {
				continue
			}
			vart := ref.Variable
			switch {
			case vart.Binder == lambda:
				paramRefs[vart] = append(paramRefs[vart], ref)
			case vart == loopVar:
				usable = false
			case vart.Binder != nil && isAncestor(vart.Binder, lambda) &&
				!isAncestor(vart.Binder, leave):
				usable = false
			}
		}
	})
	if !usable {
		return guardImpossible
	}

	if binder.Next[0] != entry {
		moveCall(binder, entry)
	}

	exitVar := MakeVariable("exit", nil)
	exitParams := []*VariableT{}
	jumpArgs := []NodeT{MakeReferenceNode(exitVar)}
	guardArgs := []NodeT{MakeReferenceNode(exitVar)}
	for _, param := range lambda.Outputs {
		refs := paramRefs[param]
		if len(refs) == 0 {
			continue
		}
		exitParam := copyVariable(param)
		exitParams = append(exitParams, exitParam)
		for _, ref := range refs {
			ReplaceInput(ref, MakeReferenceNode(exitParam))
		}
		jumpArgs = append(jumpArgs, MakeReferenceNode(param))
		guardArgs = append(guardArgs, CopyNodeTree(arguments[param]))
	}

	exitLambda := MakeLambda("c", JumpLambda, exitParams)
	DetachNext(leave)
	AttachNext(exitLambda, leave)
	AttachNext(test, makeJump(jumpArgs), leaveIndex)
	MarkChanged(test)

	letCall := MakeCall(LookupPrimop("let"), []*VariableT{exitVar})
	letCall.Inputs = make([]NodeT, 1)
	guard := MakeCall(test.Primop, nil, guardInputs...)
	guard.Next = make([]*CallNodeT, 2)
	guard.source = test.source
	parent := binder.Parent()
	index := binder.Index()
	DetachNext(binder)
	AttachNext(parent, letCall, index)
	AttachLambda(letCall, 0, exitLambda)
	AttachNext(letCall, guard)
	AttachNext(guard, binder, 1-leaveIndex)
	AttachNext(guard, makeJump(guardArgs), leaveIndex)
	MarkChanged(parent)
	MarkChanged(binder)
	return guardMade
}

// A jump whose inputs are 'inputs': the jump lambda's variable and the
// arguments.
func makeJump(inputs []NodeT) *CallNodeT {
	jump := MakeCall(LookupPrimop("jump"), nil, inputs...)
	jump.Next = []*CallNodeT{}
	return jump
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
