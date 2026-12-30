// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Estimates of how large and how fast the code for a node tree will be, for
// passes that trade one for the other.
//
// For now both just count calls, so an addition costs as much as a
// procedure call.  Ultimately each primop should say how large its code is
// and how long it takes, which can be quite different.  A loop that copies
// memory is only a few instructions but may take a long time.
//
// There is no code for a jump lambda itself, or for a let or letrec that
// binds only jump lambdas, so these aren't counted.  A proc lambda may need
// a closure, and there is code to make that (see closureCost).

package cps

// An estimate of the size of the code for 'call' and everything below it,
// including what is in lambdas, but leaving out the calls in 'except' and
// everything below them.  If 'call' is a lambda then making a closure for it
// is not included.
//
// Once the size is known to be more than 'limit' the rest isn't looked at.
// The result is then some number that is larger than 'limit'.
func CodeSize(call *CallNodeT, limit int, except ...*CallNodeT) int {
	for _, excluded := range except {
		excluded.SetFlag(1)
	}
	size := 0
	var addSize func(call *CallNodeT)
	addSize = func(node *CallNodeT) {
		if node.Flag() == 1 || limit < size {
			return
		}
		if !node.IsLambda() && !bindsOnlyJumpLambdas(node) {
			size += 1
		}
		for _, input := range node.Inputs {
			if IsCallNode(input) {
				addSize(input.(*CallNodeT))
			}
		}
		for _, next := range node.Next {
			addSize(next)
		}
		// This is after the lambda's body so that finding the free variables
		// of one that is too large is avoided.
		if node.CallType == ProcLambda && node != call && size <= limit {
			size += closureCost(node)
		}
	}
	addSize(call)
	for _, excluded := range except {
		excluded.SetFlag(0)
	}
	return size
}

// An estimate of how long the loops in 'proc', and in the procedures in it,
// take to go around once.  A call in nested loops is counted once, as how
// many times each loop is done isn't known.  This is for comparing two
// versions of a procedure.
//
// This finds the loops, leaving each call with its *LoopBlockT as its Block.
func LoopTime(proc *CallNodeT) int {
	for _, lambda := range AllLambdas(proc) {
		if lambda.CallType == ProcLambda {
			FindLoopBlocks(lambda, MakeLoopBlock)
		}
	}
	isInLoop := func(call *CallNodeT) bool {
		return 0 < call.Block.(*LoopBlockT).LoopDepth
	}
	time := 0
	WalkCalls(proc, func(call *CallNodeT) {
		switch {
		case !call.IsLambda():
			if isInLoop(call) && !bindsOnlyJumpLambdas(call) {
				time += 1
			}
		case call.CallType == ProcLambda && call != proc:
			// The closure is made where the lambda is, and not in it.
			if isInLoop(call.Parent()) {
				time += closureCost(call)
			}
		}
	})
	return time
}

// Whether 'call' is a let or letrec whose inputs are all jump lambdas.
func bindsOnlyJumpLambdas(call *CallNodeT) bool {
	name := call.Primop.Name()
	return (name == "let" || name == "letrec") &&
		Every(func(input NodeT) bool {
			return IsCallNode(input) && input.(*CallNodeT).CallType == JumpLambda
		}, call.Inputs)
}

// The number of calls needed to make the closure for 'proc', a proc lambda
// that is in another one.  One call makes the closure, and then each of
// the variables that 'proc' uses from outside of it is stored in the
// closure.  If 'proc' is used other than by calling it then its code pointer
// is stored as well.  If it is only called, and has no such variables, then
// it doesn't need a closure.
func closureCost(proc *CallNodeT) int {
	stores := len(freeVariables(proc))
	binding := LambdaBinding(proc)
	isOnlyCalled := binding != nil && Every(
		func(ref *ReferenceNodeT) bool {
			user := ref.Parent()
			return user.IsProcCall() && ref.Index() == user.CalledArg()
		},
		binding.Refs)
	if !isOnlyCalled {
		stores += 1
	}
	if stores == 0 {
		return 0
	}
	return 1 + stores
}
