// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Loop rotation.
//
// The loops are those that FindLoopBlocks finds, each of which starts
// with a jump lambda.  A loop whose header ends with a test, one of
// whose arms goes on in the loop and the other of which leaves it, does
// the test at the top of each iteration.  Rotating it makes a new loop
// that does the test at the bottom, after the body, and puts it in the
// arm of a test of its own that is done once, before the first
// iteration.  For a loop lambda L with parameters i and s, a header H
// before its test, and a leaving arm that uses s:
//
//	(letrec ((L (lambda (i s) H (if (< i n) <body> <leave using s>))))
//	  ... (jump L 0 0) ...)
//
// becomes
//
//	(letrec ((L (lambda (i s)
//	              (let ((exit (lambda (s2) <leave using s2>)))
//	                H
//	                (if (< i n)
//	                    (letrec ((B (lambda (i3 s3)
//	                                  (let ((L2 (lambda (i4 s4)
//	                                              H4
//	                                              (if (< i4 n)
//	                                                  (jump B i4 s4)
//	                                                  (jump exit s4)))))
//	                                    <body>[i3/i,s3/s,L2/L]))))
//	                      (jump B i s))
//	                    (jump exit s))))))
//	  ... (jump L 0 0) ...)
//
// L is no longer a loop: every entry into the old loop jumps to it, and
// it does H and the test once.  The new loop is B and L2.  B is the old
// body, entered only if the body is done at least once, and L2, which
// the old body's jumps back now jump to, is a copy of H and the test.
// Its parameters and calls are copies of L's, and it jumps to B or to
// 'exit', the old leaving arm.  B and 'exit' take as parameters those of
// L's parameters and of H's outputs that the body or the leaving arm,
// respectively, uses.  'exit' is bound at the start of L so that the
// leaving arm can still use whatever L could, including the other
// lambdas bound by the letrec that binds L.
//
// H is done exactly as often as it was: by L when the loop is entered,
// and by L2 at the end of each iteration, so it may have calls with side
// effects.  It must not bind lambdas, as those would have to be copied
// too.
//
// A call just before the letrec that binds B is done only if the
// loop's body is done at least once, which is where loop-invariant code
// motion (see licm.go) moves calls to.

package loop

import (
	"slices"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Rotates the loops in 'top', a procedure, and in the procedures in it.
// Returns true if anything was changed, in which case 'top' needs to be
// resimplified.
//
// The loops are found again after each rotation, as rotating changes the
// blocks.  A loop made by rotating, whose header is the B lambda, is not
// rotated again, nor is a loop that doesn't have the shape that rotating
// needs.
func RotateLoops(top *CallNodeT) bool {
	for _, proc := range AllLambdas(top) {
		if proc.CallType != ProcLambda {
			continue
		}
		done := util.NewSet[*CallNodeT]()
		for {
			rotated := false
			for _, loop := range findLoops(proc) {
				if done.Contains(loop.Start) {
					continue
				}
				done.Add(loop.Start)
				body := loop.rotate()
				if body != nil {
					done.Add(body)
					rotated = true
					break
				}
			}
			if !rotated {
				break
			}
		}
	}
	return !top.IsSimplified()
}

// Rotates the loop (see above) and returns the new loop's B lambda, or
// returns nil, changing nothing, if the loop doesn't have the shape
// that rotating needs: its header ends with a test with two arms, one of
// which goes on in the loop and the other of which leaves it, the calls
// in the header before the test have one next call each and don't bind
// lambdas, and the loop lambda is bound by a let or a letrec.
func (loop *loopBlockT) rotate() *CallNodeT {
	lambda := loop.Start
	test := loop.End
	loopVar := LambdaBinding(lambda)
	if loopVar == nil {
		return nil
	}
	leaveIndex := loop.leaveIndex()
	if leaveIndex == -1 {
		return nil
	}
	bodyIndex := 1 - leaveIndex
	header := []*CallNodeT{}
	for call := lambda.Next[0]; call != test; call = call.Next[0] {
		if len(call.Next) != 1 || slices.ContainsFunc(call.Inputs, isLambdaNode) {
			return nil
		}
		header = append(header, call)
	}
	body := test.Next[bodyIndex]
	leave := test.Next[leaveIndex]

	// The variables bound in the header, which are the ones that the copy
	// of the header binds again, and the ones that B and 'exit' may need
	// as parameters.
	bound := slices.Clone(lambda.Outputs)
	for _, call := range header {
		for _, output := range call.Outputs {
			if output != nil {
				bound = append(bound, output)
			}
		}
	}
	bodyUses := ReferencedIn(body, bound)
	leaveUses := ReferencedIn(leave, bound)

	// exit = (lambda (leaveUses') <leave>)
	exitVar := makeExit(leave, leaveUses, lambda.Next[0])

	// B = (lambda (bodyUses') <body>), with the jumps back to L jumping to
	// L2 instead.
	l2Var := MakeVariable(lambda.Name, nil)
	for _, ref := range slices.Clone(loopVar.Refs) {
		if IsAncestor(ref, body) {
			ReplaceInput(ref, MakeReferenceNode(l2Var))
		}
	}
	bVar := MakeVariable("body", nil)
	bParams := ReplaceReferences(body, bodyUses)
	bLambda := MakeLambda("body", JumpLambda, bParams)
	DetachNext(body)
	AttachNext(bLambda, body)

	// L2 = (lambda (params') H' (if test' (jump B bodyUses') (jump exit leaveUses')))
	for _, vart := range bound {
		vart.Copy = MakeVariableLike(vart)
	}
	l2Params := make([]*VariableT, len(lambda.Outputs))
	for i, param := range lambda.Outputs {
		l2Params[i] = param.Copy
	}
	l2Lambda := MakeLambda(lambda.Name, JumpLambda, l2Params)
	last := l2Lambda
	for _, call := range append(header, test) {
		copied := CopyOneCall(call)
		AttachNext(last, copied)
		last = copied
	}
	AttachNext(last, makeJump(bVar, VariableCopies(bodyUses)), bodyIndex)
	AttachNext(last, makeJump(exitVar, VariableCopies(leaveUses)), leaveIndex)
	for _, vart := range bound {
		vart.Copy = nil
	}

	// (letrec ((B (lambda (bodyUses') (let ((L2 ...)) <body>)))) (jump B bodyUses))
	letrec := MakeCall(LookupPrimop("letrec"), []*VariableT{bVar})
	letrec.Inputs = make([]NodeT, 1)
	AttachNext(test, letrec, bodyIndex)
	AttachLambda(letrec, 0, bLambda)
	bindLambda(l2Var, l2Lambda, body)
	AttachNext(letrec, makeJump(bVar, bodyUses))
	MarkChanged(test)
	return bLambda
}

// If the loop's header ends with a test that has two arms, one of which
// goes on in the loop and the other of which leaves it, this is the index
// of the one that leaves.  Otherwise it is -1.
func (loop *loopBlockT) leaveIndex() int {
	// The header's Next blocks are those of the test's arms, in the same
	// order.
	if len(loop.End.Next) != 2 ||
		IsInLoop(loop.Next[0], loop) == IsInLoop(loop.Next[1], loop) {

		return -1
	}
	if IsInLoop(loop.Next[0], loop) {
		return 1
	}
	return 0
}

// Moves 'arm', an arm of a conditional, to a jump lambda that is bound
// just before 'before', and puts a jump to it in its place.  'uses' has
// the variables that 'arm' uses that may not be bound at 'before', which
// the jump passes to the lambda.  Returns the variable that the lambda is
// bound to.
func makeExit(arm *CallNodeT, uses []*VariableT, before *CallNodeT) *VariableT {
	exitVar := MakeVariable("exit", nil)
	exitLambda := MakeLambda("exit", JumpLambda, ReplaceReferences(arm, uses))
	bindLambda(exitVar, exitLambda, before)
	test := arm.Parent()
	index := arm.Index()
	DetachNext(arm)
	AttachNext(exitLambda, arm)
	AttachNext(test, makeJump(exitVar, uses), index)
	MarkChanged(test)
	return exitVar
}

// Binds 'vart' to 'lambda' with a let just before 'before'.
func bindLambda(vart *VariableT, lambda *CallNodeT, before *CallNodeT) {
	let := MakeCall(LookupPrimop("let"), []*VariableT{vart})
	let.Inputs = make([]NodeT, 1)
	InsertCallParent(before, let)
	AttachLambda(let, 0, lambda)
	MarkChanged(let)
}

// Whether 'node' is a lambda.
func isLambdaNode(node NodeT) bool {
	return node.NodeType() == CallNode && node.(*CallNodeT).IsLambda()
}

// A jump to 'lambdaVar' that passes 'args'.
func makeJump(lambdaVar *VariableT, args []*VariableT) *CallNodeT {
	inputs := []NodeT{MakeReferenceNode(lambdaVar)}
	for _, arg := range args {
		inputs = append(inputs, MakeReferenceNode(arg))
	}
	jump := MakeCall(LookupPrimop("jump"), nil, inputs...)
	jump.Next = []*CallNodeT{}
	return jump
}
