// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Liveness and loops for register allocation.  See the description at
// the top of reg_alloc.go.

package regs

import (
	"maps"
	"slices"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

type regLoopT struct {
	header     *regBlockT
	parent     *regLoopT // next outer loop, if any
	loopDepth  int
	blocks     []*regBlockT              // including those in inner loops
	referenced util.SetT[*cps.VariableT] // variables bound or referenced in the loop

	// Links that cover the entire loop, for variables that are live in
	// the loop but not referenced in it.  Variables that are not
	// referenced in the next outer loop have their links there.
	// This ensures that a variable not referenced in a loop is never
	// moved within it.
	links map[*cps.VariableT]*linkT
}

// The nil loop has depth zero.
func (loop *regLoopT) depth() int {
	if loop == nil {
		return 0
	}
	return loop.loopDepth
}

// The link for a variable that is live in this loop and is not referenced
// either in it or in some loop that contains it, or nil if there isn't one.
func (loop *regLoopT) link(vart *cps.VariableT) *linkT {
	for ; loop != nil; loop = loop.parent {
		link := loop.links[vart]
		if link != nil {
			return link
		}
	}
	return nil
}

// Calls the procedures with every variable that is referenced or bound in
// the block and is in a register, in execution order.
func (block *regBlockT) walkVars(
	reference func(*cps.VariableT),
	bind func(*cps.VariableT),
) {
	for i, call := range block.calls {
		for _, input := range getInputs(call, block.inputSpecs[i]) {
			reference(input.variable)
		}
		for j, spec := range block.outputSpecs[i] {
			if spec != nil {
				bind(call.Outputs[j])
			}
		}
	}
}

// Variables live at the end of the block, including any jump arguments
// whose values are used.
func (block *regBlockT) liveOut() util.SetT[*cps.VariableT] {
	result := util.NewSet[*cps.VariableT]()
	for _, next := range block.Next {
		result.AddSet(next.liveIn)
	}
	for i, argument := range block.jumpArgs {
		target := block.Next[0]
		if argument != nil && target.liveOutputs.Contains(target.Start.Outputs[i]) {
			result.Add(argument)
		}
	}
	return result
}

// Sets the liveIn and liveOutputs fields of each block.  A JumpLambda's
// output may only be used as an argument to a jump, possibly one that goes
// back to the same JumpLambda.  It, and the arguments passed to it, are
// live only if there is eventually some other use.

func findLiveIn(blocks []*regBlockT) {
	bound := map[*regBlockT]util.SetT[*cps.VariableT]{}
	// Add a variable that is live within the block before it is bound.
	addLive := func(block *regBlockT, vart *cps.VariableT) bool {
		live := block.liveIn
		if bound[block].Contains(vart) {
			if !block.isOutput(vart) {
				return false
			}
			live = block.liveOutputs
		}
		if live.Contains(vart) {
			return false
		}
		live.Add(vart)
		return true
	}
	for _, block := range blocks {
		block.liveIn = util.NewSet[*cps.VariableT]()
		block.liveOutputs = util.NewSet[*cps.VariableT]()
		bound[block] = util.NewSet[*cps.VariableT]()
		for i, call := range block.calls {
			if call.Primop.Name() != "jump" {
				for _, input := range getInputs(call, block.inputSpecs[i]) {
					addLive(block, input.variable)
				}
			}
			for j, spec := range block.outputSpecs[i] {
				if spec != nil {
					bound[block].Add(call.Outputs[j])
				}
			}
		}
	}
	// Going backwards only repeats if there are loops.
	for changed := true; changed; {
		changed = false
		for _, block := range slices.Backward(blocks) {
			for vart := range block.liveOut() {
				if addLive(block, vart) {
					changed = true
				}
			}
		}
	}
}

// True if this is an output of the JumpLambda that starts the block.
func (block *regBlockT) isOutput(vart *cps.VariableT) bool {
	return block.Start.CallType == cps.JumpLambda &&
		slices.Contains(block.Start.Outputs, vart)
}

// Finds the loops among 'blocks' whose headers are 'headers', as
// cps.FindLoops returns them, and makes the links for variables that are
// live in a loop but not referenced in it.  These are treated as being
// outside the loop, as they are the concern of the code around it.
//
// Any variable that is live in a loop and not bound in it is live at the
// loop's header and throughout the loop.  The count of such a link is the
// number of times that the loop is entered.

func (alloc *allocatorT) makeLoopLinks(blocks []*regBlockT, headers []*regBlockT) {
	for _, loop := range findRegLoops(blocks, headers) {
		count := loop.entryCount()
		for _, vart := range sortedVars(maps.Keys(loop.header.liveIn)) {
			if loop.referenced.Contains(vart) || loop.parent.link(vart) != nil {
				continue
			}
			link := alloc.makeLink(vart, count)
			for _, block := range slices.Backward(loop.blocks) {
				link.liveRange.add(intervalT{block.startIndex, block.endIndex})
			}
			loop.links[vart] = link
		}
	}
}

// The number of times that the loop is entered, which is the sum of the
// counts of the header's previous blocks that are not in the loop.  These
// end with jumps to the header, as a loop's header is never the next
// block of a conditional.
func (loop *regLoopT) entryCount() uint64 {
	inLoop := util.NewSet(loop.blocks...)
	count := uint64(0)
	for _, previous := range loop.header.Previous {
		if !inLoop.Contains(previous) {
			count += previous.Count
		}
	}
	return count
}

// The largest loop depth for which estimateCounts gives a block a count of
// ten raised to one more than its depth.  Blocks in deeper loops get the
// same count as those at this depth.
const maxEstimateDepth = 15

// If any of 'blocks' has no count, as when there is no profile, gives each
// of them an estimated count.  This is ten raised to one more than the
// block's loop depth, divided by ten for the blocks that skip a loop, as
// loops are assumed to be entered nine times out of ten.  A conditional
// skips a loop when one of its next blocks leads into a deeper loop and
// another stays at the conditional's depth.  The blocks that skip it are
// that other next block and those after it that have only one previous
// block, up to one that does not have exactly one next block, or that is
// at a different depth.  'blocks' must have their loops found.
func estimateCounts(blocks []*regBlockT) {
	if !slices.ContainsFunc(blocks,
		func(block *regBlockT) bool { return !block.HasCount }) {

		return
	}
	for _, block := range blocks {
		block.Count = 10
		for range min(block.LoopDepth, maxEstimateDepth) {
			block.Count *= 10
		}
	}
	for _, block := range blocks {
		if len(block.Next) < 2 ||
			!slices.ContainsFunc(block.Next, func(next *regBlockT) bool {
				return entersLoop(next, block.LoopDepth)
			}) {

			continue
		}
		for _, next := range block.Next {
			if next.LoopDepth != block.LoopDepth ||
				entersLoop(next, block.LoopDepth) {

				continue
			}
			for skip := next; ; skip = skip.Next[0] {
				skip.Count /= 10
				if len(skip.Next) != 1 || len(skip.Next[0].Previous) != 1 ||
					skip.Next[0].LoopDepth != block.LoopDepth {
					break
				}
			}
		}
	}
}

// True if following 'block' and the blocks after it that have exactly one
// next block reaches a block that is in a loop deeper than 'depth'.
func entersLoop(block *regBlockT, depth int) bool {
	for {
		if depth < block.LoopDepth {
			return true
		}
		if len(block.Next) != 1 {
			return false
		}
		block = block.Next[0]
	}
}

// Returns the loops among 'blocks' whose headers are 'headers', with outer
// loops before inner ones.  Each header in 'headers' comes before those of
// the loops in its loop.
func findRegLoops(blocks []*regBlockT, headers []*regBlockT) []*regLoopT {
	loops := map[*regBlockT]*regLoopT{}
	result := []*regLoopT{}
	for _, header := range headers {
		loop := &regLoopT{
			header:     header,
			parent:     loops[header.LoopParent], // nil if there is no parent
			loopDepth:  header.LoopDepth,
			referenced: util.NewSet[*cps.VariableT](),
			links:      map[*cps.VariableT]*linkT{},
		}
		loops[header] = loop
		cps.Push(&result, loop)
	}
	for _, block := range blocks {
		block.loop = loops[block.LoopHeader] // nil if not in a loop
		for loop := block.loop; loop != nil; loop = loop.parent {
			cps.Push(&loop.blocks, block)
			block.walkVars(
				func(vart *cps.VariableT) { loop.referenced.Add(vart) },
				func(vart *cps.VariableT) { loop.referenced.Add(vart) })
		}
	}
	slices.SortStableFunc(result,
		func(x, y *regLoopT) int { return x.loopDepth - y.loopDepth })
	return result
}
