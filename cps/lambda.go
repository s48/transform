// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"cmp"
	"fmt"
	"slices"

	"github.com/s48/transform/util"
)

// Where a proc or jump lambda is: the proc lambda that it is in, and, for
// a proc lambda, the proc and jump lambdas that are directly in it, that
// is, not in another proc lambda nested in it.
//
// SetLambdaScopes sets these once the front end has made a procedure.
// After that they are kept up to date by AttachLambda and DetachLambda,
// which are used to move a lambda that may end up in a different proc
// lambda, or that is new, and by Erase, copying, and the simplifications
// that make a proc lambda a jump lambda or a jump lambda a call exit.  A
// jump lambda that only moves within its proc lambda can be moved with
// AttachInput and DetachInput, as jumps never cross procedures.
// CheckNode checks them.
type LambdaT struct {
	Proc        *CallNodeT                    // nil for a procedure at top level
	ProcLambdas *util.OrderedSetT[*CallNodeT] // for a proc lambda, nil otherwise
	JumpLambdas *util.OrderedSetT[*CallNodeT] // ditto
}

// Lambdas are kept in the order in which they were made.
func compareIds(x *CallNodeT, y *CallNodeT) int {
	return cmp.Compare(x.Id, y.Id)
}

// A LambdaT for a lambda of type 'callType' that is in no proc lambda.
func makeLambda(callType CallTypeT) *LambdaT {
	if callType == ProcLambda {
		return &LambdaT{
			ProcLambdas: util.NewOrderedSet(compareIds),
			JumpLambdas: util.NewOrderedSet(compareIds),
		}
	}
	return &LambdaT{}
}

// Sets the Lambda fields of 'top', a proc lambda at top level, and of the
// lambdas in it.
func SetLambdaScopes(top *CallNodeT) {
	top.Lambda = makeLambda(ProcLambda)
	var walk func(call *CallNodeT, proc *CallNodeT)
	walk = func(call *CallNodeT, proc *CallNodeT) {
		for _, input := range call.Inputs {
			lambda, isLambda := input.(*CallNodeT)
			if isLambda {
				lambda.Lambda = makeLambda(lambda.CallType)
				addToProc(lambda, proc)
				if lambda.CallType == ProcLambda {
					walk(lambda, lambda)
				} else {
					walk(lambda, proc)
				}
			}
		}
		for _, next := range call.Next {
			walk(next, proc)
		}
	}
	walk(top, top)
}

// 'proc', the jump lambdas in it, and the same for each of the proc
// lambdas nested in it, each proc lambda before the lambdas in it.
func AllLambdas(proc *CallNodeT) []*CallNodeT {
	lambdas := []*CallNodeT{proc}
	lambdas = slices.AppendSeq(lambdas, proc.Lambda.JumpLambdas.All())
	for inner := range proc.Lambda.ProcLambdas.All() {
		lambdas = append(lambdas, AllLambdas(inner)...)
	}
	return lambdas
}

// Attaches 'lambda' as input 'index' of 'parent', and puts it in the proc
// lambda that 'parent' is in, taking it out of any other.  If 'parent'
// is not yet in a proc lambda, as in a tree that is still being built,
// 'lambda' is left in none.
func AttachLambda(parent *CallNodeT, index int, lambda *CallNodeT) {
	AttachInput(parent, index, lambda)
	removeFromProc(lambda)
	addToProc(lambda, EnclosingProc(parent))
}

// Detaches 'lambda' from its parent and takes it out of the proc lambda
// that it is in.
func DetachLambda(lambda *CallNodeT) *CallNodeT {
	removeFromProc(lambda)
	DetachInput(lambda)
	return lambda
}

// The proc lambda that 'call' is in, which is 'call' itself if it is a
// proc lambda, or nil if it is in none.  Only the calls up to the
// nearest lambda are looked at.
func EnclosingProc(call *CallNodeT) *CallNodeT {
	for call != nil && !call.IsLambda() {
		call = call.parent
	}
	switch {
	case call == nil:
		return nil
	case call.CallType == ProcLambda:
		return call
	}
	return call.Lambda.Proc
}

// The top-level procedure that 'node' is in.
func TopProc(node NodeT) *CallNodeT {
	for node.Parent() != nil {
		node = node.Parent()
	}
	return node.(*CallNodeT)
}

// Puts 'lambda', which is in no proc lambda, in 'proc', if it is there.
func addToProc(lambda *CallNodeT, proc *CallNodeT) {
	lambda.Lambda.Proc = proc
	switch {
	case proc == nil:
	case lambda.CallType == ProcLambda:
		proc.Lambda.ProcLambdas.Add(lambda)
	default:
		proc.Lambda.JumpLambdas.Add(lambda)
	}
}

// Puts 'lambda', which is in no proc lambda, in the one that its parent
// is in.
func AddToEnclosingProc(lambda *CallNodeT) {
	addToProc(lambda, EnclosingProc(lambda.parent))
}

// Takes 'call' out of the proc lambda that it is in, if it is a lambda in
// one.
func removeFromProc(call *CallNodeT) {
	if call.Lambda == nil || call.Lambda.Proc == nil {
		return
	}
	proc := call.Lambda.Proc
	proc.Lambda.ProcLambdas.Remove(call)
	proc.Lambda.JumpLambdas.Remove(call)
	call.Lambda.Proc = nil
}

// 'proc', a proc lambda, has become a jump lambda.  It and the lambdas
// directly in it are now directly in the proc lambda that it is in.
func ProcBecomesJump(proc *CallNodeT) {
	outer := EnclosingProc(proc.parent)
	removeFromProc(proc)
	for lambda := range proc.Lambda.ProcLambdas.All() {
		addToProc(lambda, outer)
	}
	for lambda := range proc.Lambda.JumpLambdas.All() {
		addToProc(lambda, outer)
	}
	proc.Lambda = makeLambda(JumpLambda)
	addToProc(proc, outer)
}

// 'lambda', a jump lambda, has become a call exit.
func JumpBecomesExit(lambda *CallNodeT) {
	removeFromProc(lambda)
	lambda.Lambda = nil
}

// Checks the Lambda fields of 'top' and the calls below it.  The proc
// lambda that 'top' is in isn't checked.
func checkLambdas(top *CallNodeT) {
	type countsT struct {
		procs int
		jumps int
	}
	counts := map[*CallNodeT]*countsT{}
	fail := func(call *CallNodeT, problem string) {
		PpCps(top)
		panic(fmt.Sprintf("CheckNode: %s_%d %s", call.Name, call.Id, problem))
	}
	var check func(call *CallNodeT, proc *CallNodeT)
	check = func(call *CallNodeT, proc *CallNodeT) {
		switch {
		case !call.IsLambda():
			if call.Lambda != nil {
				fail(call, "is a call exit with a LambdaT")
			}
		case call.Lambda == nil:
			fail(call, "is a lambda without a LambdaT")
		case (call.CallType == ProcLambda) != (call.Lambda.ProcLambdas != nil):
			fail(call, "has the wrong kind of LambdaT")
		case call == top || proc == nil:
		case call.Lambda.Proc != proc:
			fail(call, fmt.Sprintf("is in %s_%d, not its Proc", proc.Name, proc.Id))
		case call.CallType == ProcLambda:
			if !proc.Lambda.ProcLambdas.Contains(call) {
				fail(call, "is not in its proc's ProcLambdas")
			}
			counts[proc].procs += 1
		default:
			if !proc.Lambda.JumpLambdas.Contains(call) {
				fail(call, "is not in its proc's JumpLambdas")
			}
			counts[proc].jumps += 1
		}
		if call.CallType == ProcLambda {
			proc = call
			counts[proc] = &countsT{}
		}
		for _, input := range call.Inputs {
			lambda, isLambda := input.(*CallNodeT)
			if isLambda {
				check(lambda, proc)
			}
		}
		for _, next := range call.Next {
			check(next, proc)
		}
	}
	check(top, nil)
	for proc, count := range counts {
		if proc.Lambda.ProcLambdas.Len() != count.procs ||
			proc.Lambda.JumpLambdas.Len() != count.jumps {
			fail(proc, fmt.Sprintf(
				"has %d proc and %d jump lambdas in its sets, but %d and %d in it",
				proc.Lambda.ProcLambdas.Len(), proc.Lambda.JumpLambdas.Len(),
				count.procs, count.jumps))
		}
	}
}
