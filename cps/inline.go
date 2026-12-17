// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Deciding which package procedures to inline.
//
// A procedure is inlined where it is called if it is small and not
// recursive.  For now its size is the number of its calls, with a lower
// limit on the number of procedures it calls.  Ultimately each primop
// should have a cost, as a procedure call costs much more than, say, a
// type conversion.

package cps

import (
	"maps"
	"slices"

	"github.com/s48/transform/util"
)

const maxInlineCalls = 12
const maxInlineProcCalls = 2

// Whether 'proc' is small enough to be inlined.
func IsSmallProc(proc *CallNodeT) bool {
	calls := 0
	procCalls := 0
	isSmall := true
	var walkCalls func(call *CallNodeT)
	walkCalls = func(call *CallNodeT) {
		if !isSmall {
			return
		}
		if !call.IsLambda() {
			calls += 1
			if call.IsCall() {
				procCalls += 1
			}
			if maxInlineCalls < calls || maxInlineProcCalls < procCalls {
				isSmall = false
				return
			}
		}
		for _, input := range call.Inputs {
			if IsCallNode(input) {
				walkCalls(input.(*CallNodeT))
			}
		}
		for _, next := range call.Next {
			walkCalls(next)
		}
	}
	walkCalls(proc)
	return isSmall
}

// Calls 'visit' on each call in the tree 'call', including lambdas, a
// call before those below it.
func WalkCalls(call *CallNodeT, visit func(call *CallNodeT)) {
	visit(call)
	for _, input := range call.Inputs {
		if IsCallNode(input) {
			WalkCalls(input.(*CallNodeT), visit)
		}
	}
	for _, next := range call.Next {
		WalkCalls(next, visit)
	}
}

// The package procedures 'vars', whose values are 'vals', in an order
// in which each comes after those it refers to, as far as recursion
// allows, and the ones that are recursive, that refer to themselves
// either directly or through others of 'vars'.
func InlineOrder(vars []*VariableT, vals []*CallNodeT) ([]int, util.SetT[*VariableT]) {
	index := map[*VariableT]int{}
	for i, vart := range vars {
		index[vart] = i
	}
	// The procedures each one refers to.
	refersTo := map[*VariableT]util.SetT[*VariableT]{}
	for i, val := range vals {
		valueVar := vars[i]
		refersTo[valueVar] = util.NewSet[*VariableT]()
		WalkCalls(val, func(call *CallNodeT) {
			for _, input := range call.Inputs {
				if IsReferenceNode(input) {
					vart := input.(*ReferenceNodeT).Variable
					_, found := index[vart]
					if found {
						refersTo[valueVar].Add(vart)
					}
				}
			}
		})
	}
	// The components come with each before those it refers to.
	components := util.StronglyConnectedComponents(
		vars,
		func(vart *VariableT) []*VariableT {
			vars := slices.Collect(maps.Keys(refersTo[vart]))
			SortVariables(vars)
			return vars
		})
	order := []int{}
	recursive := util.NewSet[*VariableT]()
	for _, component := range slices.Backward(components) {
		for _, vart := range component {
			order = append(order, index[vart])
			if 1 < len(component) || refersTo[vart].Contains(vart) {
				recursive.Add(vart)
			}
		}
	}
	return order, recursive
}
