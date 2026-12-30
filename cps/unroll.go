// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Loop unrolling.
//
// A loop that is known to be done a small number of times is replaced by
// a copy of it for each time.  This removes the tests and jumps, and lets
// the simplifier use the value that the loop's counter has in each copy.
//
// The loops are those that FindLoopBlocks finds, each of which starts
// with a jump lambda.  The counter is one of the lambda's parameters,
// which starts as a literal, goes up or down by the same literal in every
// jump back, and is compared with a literal by the test that ends the
// loop's first block, one of whose arms goes on in the loop and the other
// of which leaves it.  For a loop lambda L with parameters i and s and
// calls H before its test:
//
//	(letrec ((L (lambda (i s) H (if (< i 2) <body> <leave using s>))))
//	  ... (jump L 0 0) ...)
//
// becomes
//
//	(let ((exit (lambda (s) <leave using s>)))
//	  (let ((L2 (lambda (i s) H[2/i] (jump exit s))))
//	    (let ((L1 (lambda (i s) H[1/i] <body>[1/i,L2/L])))
//	      (let ((L0 (lambda (i s) H[0/i] <body>[0/i,L1/L])))
//	        ... (jump L0 0 0) ...))))
//
// The last copy is for when the test is false.  The variables that are
// bound in the copies are copied as well, which isn't shown here.
//
// Everything that follows the loop, which can be most of the procedure, is
// in the loop's lambda.  It is in the arms of conditionals that leave the
// loop, as 'exit' was above, and in jump lambdas that are bound in the
// loop but aren't part of it, as for a 'break'.  So that the copies can
// share these they are moved to before the loop.

package cps

import (
	"cmp"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// A loop that is done more than once is unrolled only if this is at least
// the number of calls in the loop times the number of times that it is
// done.  Unrolling trades code size for speed.  This allows both loops of
// a 3x3 convolution filter to be unrolled, which takes 276.
const maxUnrolledCalls = 300

// Unrolls one of the loops in 'top', a procedure, or in the procedures in
// it.  Returns false, changing nothing, if there are none to unroll.
// Otherwise 'top' needs to be resimplified, after which there may be more
// loops to unroll, including the one that the unrolled loop was in.
func UnrollLoop(top *CallNodeT) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		blocks, headers := FindLoopBlocks(proc, MakeLoopBlock)
		for _, loop := range headers {
			if loop.unroll(blocks) {
				return true
			}
		}
	}
	return false
}

// Unrolls the loop, or returns false, changing nothing, if it doesn't
// have the shape that unrolling needs or would become too large.  'blocks'
// has all of the blocks in the loop's procedure, as FindLoopBlocks returns
// them.
//
// A loop that is done at most once is always unrolled, as only the calls
// before its test are copied.  Any other loop is unrolled only if it has
// no loops in it.  If the inner loops can be unrolled then this one can be
// considered once they have been.
func (loop *LoopBlockT) unroll(blocks []*LoopBlockT) bool {
	lambda := loop.Start
	loopVar := LambdaBinding(lambda)
	if loopVar == nil || len(lambda.Parent().Inputs) != 1 {
		return false
	}
	leaveIndex := loop.leaveIndex()
	if leaveIndex == -1 {
		return false
	}
	counter := loop.findCounter(leaveIndex)
	if counter == nil {
		return false
	}
	exits, size := loop.findExits(blocks)
	trips := len(counter.values) - 1
	if 1 < trips &&
		(0 < len(loop.LoopChildren) || maxUnrolledCalls < size*trips) {

		return false
	}

	loop.moveExits(exits)
	letrec := lambda.Parent()
	var next *VariableT // what the copy after this one is bound to
	for i, value := range slices.Backward(counter.values) {
		copied := CopyNodeTree(lambda).(*CallNodeT)
		test := copied
		for call := lambda; call != loop.End; call = call.Next[0] {
			test = test.Next[0]
		}
		arm := 1 - leaveIndex
		if i == trips {
			arm = leaveIndex
		}
		ReplaceNext(test, DetachNext(test.Next[arm]))
		for _, ref := range slices.Clone(loopVar.Refs) {
			if isAncestor(ref, copied) {
				ReplaceInput(ref, MakeReferenceNode(next))
			}
		}
		Substitute(copied.Outputs[counter.index], MakeLiteral(value, counter.typ), false)
		next = MakeVariable(lambda.Name, nil)
		bindLambda(next, copied, letrec)
	}
	for _, ref := range slices.Clone(loopVar.Refs) {
		if !isAncestor(ref, lambda) {
			ReplaceInput(ref, MakeReferenceNode(next))
		}
	}
	ReplaceNext(letrec, DetachNext(letrec.Next[0]))
	return true
}

// The parameter of a loop's lambda that decides how many times the loop
// is done.
type counterT struct {
	index  int              // which parameter it is
	typ    types.Type       // its type
	values []constant.Value // its value each time the test is done, ending with when it leaves
}

// The loop's counter, or nil if it has none, or if the loop is done more
// than maxUnrolledCalls times.  'leaveIndex' is the arm of the loop's test
// that leaves the loop.
func (loop *LoopBlockT) findCounter(leaveIndex int) *counterT {
	test := loop.End
	comparison := CallComparison(test)
	if comparison == token.ILLEGAL {
		return nil
	}
	side := 0 // which input of the test is the counter
	if IsLiteralNode(test.Inputs[0]) {
		side = 1
	}
	limit, isLimit := literalConstant(test.Inputs[1-side])
	vart := test.InputVariable(side)
	index := slices.Index(loop.Start.Outputs, vart)
	if !isLimit || vart == nil || index == -1 {
		return nil
	}
	start, isLiteral := loop.entryArgument(index).(*LiteralNodeT)
	induction := loop.findInduction(index)
	if !isLiteral || induction == nil ||
		slices.ContainsFunc(induction.steps, func(step int64) bool {
			return step != induction.steps[0]
		}) {

		return nil
	}
	counter := &counterT{index: index, typ: start.Type}
	value := start.Constant()
	step := constant.MakeInt64(induction.steps[0])
	for len(counter.values) <= maxUnrolledCalls {
		counter.values = append(counter.values, value)
		holds := false
		if side == 0 {
			holds = constant.Compare(value, comparison, limit)
		} else {
			holds = constant.Compare(limit, comparison, value)
		}
		if holds == (leaveIndex == 0) {
			return counter
		}
		// This wraps if the addition in the loop does.
		sum := MakeLiteral(constant.BinaryOp(value, token.ADD, step), start.Type)
		WrapIntLiteral(sum)
		value = sum.Constant()
	}
	return nil
}

// The variable or literal that every jump into the loop passes for its
// lambda's parameter 'index', or nil if they don't all pass the same one.
func (loop *LoopBlockT) entryArgument(index int) NodeT {
	first := loop.Entries[0].End.Inputs[index+1]
	for _, entry := range loop.Entries[1:] {
		if !sameValue(first, entry.End.Inputs[index+1]) {
			return nil
		}
	}
	return first
}

// Finds the exits, which are the code in the loop's lambda that isn't part
// of the loop, and the number of calls that are left in the lambda once
// they have been moved out.  Each exit is either an arm of a conditional or
// the jump lambdas that are bound by one let or letrec.  'blocks' has all
// of the blocks in the loop's procedure, as FindLoopBlocks returns them.
//
// All of the exits can be moved.  They can't jump to a lambda that is in
// the loop, as they would then be in the loop themselves, and any other
// variables that they use can be passed to them.
//
// Moving an exit adds arguments to the jumps to it, which changes what the
// code that jumps to it uses, so each exit has to come after any that it
// jumps to.  An exit can jump only to lambdas that are bound above it, so
// they are sorted by their depth in the tree.
//
// An arm that is only a jump or a return is left where it is, as it is no
// larger than the jump that would replace it.
func (loop *LoopBlockT) findExits(blocks []*LoopBlockT) ([][]*CallNodeT, int) {
	exits := [][]*CallNodeT{}
	size := countCalls(loop.Start)
	for _, block := range blocks {
		start := block.Start
		parent := start.Parent()
		if start.CallType == ProcLambda || len(start.Next) == 0 ||
			IsInLoop(block, loop) || !IsInLoop(parent.Block.(*LoopBlockT), loop) {

			continue
		}
		size -= countCalls(start)
		exit := []*CallNodeT{start}
		if parent.Primop.Name() == "letrec" {
			// The simplifier has split each letrec so that every lambda in
			// it can get to all of the others.  As this one isn't in the
			// loop none of them are, and they have to be moved together.
			if start != parent.Inputs[0] {
				continue
			}
			exit = Map(func(input NodeT) *CallNodeT { return input.(*CallNodeT) }, parent.Inputs)
		}
		exits = append(exits, exit)
	}
	slices.SortStableFunc(exits, func(x, y []*CallNodeT) int {
		return cmp.Compare(treeDepth(x[0]), treeDepth(y[0]))
	})
	return exits, size
}

// Moves 'exits', from findExits, to just before the call that binds the
// loop's lambda.
func (loop *LoopBlockT) moveExits(exits [][]*CallNodeT) {
	lambda := loop.Start
	for _, exit := range exits {
		if exit[0].IsLambda() {
			moveLambdas(exit, lambda)
		} else {
			makeExit(exit[0], freeAndBoundIn(exit, lambda), lambda.Parent())
		}
	}
}

// Moves 'lambdas', jump lambdas in 'from' that are bound by the same let or
// letrec, to a new one just before the call that binds 'from'.  The jumps
// to them now pass the variables that they use that are bound in 'from'.
// They are all passed the same ones, as the lambdas of a letrec jump to
// each other.
func moveLambdas(lambdas []*CallNodeT, from *CallNodeT) {
	binder := lambdas[0].Parent()
	MarkChanged(lambdas[0])
	varts := make([]*VariableT, len(lambdas))
	for i, lambda := range lambdas {
		varts[i] = unbindLambda(lambda)
	}
	binding := MakeCall(binder.Primop, varts)
	binding.Inputs = make([]NodeT, len(lambdas))
	InsertCallParent(from.Parent(), binding)
	for i, lambda := range lambdas {
		AttachLambda(binding, i, lambda)
	}

	uses := freeAndBoundIn(lambdas, from)
	for _, vart := range varts {
		for _, ref := range vart.Refs {
			jump := ref.Parent()
			for _, use := range uses {
				InsertInput(jump, len(jump.Inputs), MakeReferenceNode(use))
			}
			MarkChanged(jump)
		}
	}
	// This also replaces the references that were just added to jumps that
	// are in the lambdas.
	for _, lambda := range lambdas {
		for _, param := range replaceReferences(lambda, uses) {
			param.Binder = lambda
			lambda.Outputs = append(lambda.Outputs, param)
		}
		MarkChanged(lambda.Next[0])
	}
}

// The variables that are free in 'calls' and are bound in 'lambda', which
// includes its parameters.
func freeAndBoundIn(calls []*CallNodeT, lambda *CallNodeT) []*VariableT {
	return Filter(
		func(vart *VariableT) bool { return isAncestor(vart.Binder, lambda) },
		freeVariables(calls...))
}

// The number of calls in 'call' and the calls after it, including those in
// lambdas.
func countCalls(call *CallNodeT) int {
	count := 1
	for _, input := range call.Inputs {
		if IsCallNode(input) {
			count += countCalls(input.(*CallNodeT))
		}
	}
	for _, next := range call.Next {
		count += countCalls(next)
	}
	return count
}
