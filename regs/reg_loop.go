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
	links map[*cps.VariableT]*linkT
}

// No loop has depth zero.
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
func (block *regBlockT) walkVars(reference func(*cps.VariableT), bind func(*cps.VariableT)) {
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
// loop's header and throughout the loop.
//
// This also marks the blocks on paths that go from just before each loop
// to just after it without entering it.

func (alloc *allocatorT) makeLoopLinks(blocks []*regBlockT, headers []*regBlockT) {
	for _, loop := range findRegLoops(blocks, headers) {
		alloc.markBypasses(loop)
		for _, vart := range sortedVars(maps.Keys(loop.header.liveIn)) {
			if loop.referenced.Contains(vart) || loop.parent.link(vart) != nil {
				continue
			}
			link := alloc.makeLink(vart, loop.parent.depth())
			for _, block := range slices.Backward(loop.blocks) {
				link.liveRange.add(intervalT{block.startIndex, block.endIndex})
			}
			loop.links[vart] = link
		}
	}
}

// Marks the blocks on paths that go from just before the loop to just
// after it without entering it, as when a test before a loop skips it.
// A variable that is live across the loop but not referenced in it has a
// link that covers the whole loop.  A path around an outer loop through
// these blocks avoids that link, and so may be much shorter, which would
// have it merged before the paths of variables that are used in the loop.
// The links in these blocks are given more length than any path has, so
// that their paths are merged after the others.
//
// The path to the loop splits off at a block that has another next block,
// which starts the bypass.  Both paths may go through blocks with only one
// previous and one next block, as may the path that leaves the loop for
// the block where the bypass ends.

func (alloc *allocatorT) markBypasses(loop *regLoopT) {
	inLoop := util.NewSet(loop.blocks...)
	for _, entry := range loop.header.Previous {
		if inLoop.Contains(entry) {
			continue
		}
		toLoop := loop.header
		split := entry
		for len(split.Next) == 1 && len(split.Previous) == 1 {
			toLoop = split
			split = split.Previous[0]
		}
		for _, next := range split.Next {
			if next == toLoop {
				continue
			}
			bypass := []*regBlockT{}
			block := next
			for len(block.Previous) == 1 && len(block.Next) == 1 && !inLoop.Contains(block) {
				cps.Push(&bypass, block)
				block = block.Next[0]
			}
			// 'block' is where the path from 'next' ends, as it is in the loop
			// or has more than one previous or next block.  The path is a
			// bypass if it has blocks and it rejoins the code after the loop:
			// 'block' is outside the loop and is also reached from the loop,
			// through a previous block other than the path's last one.
			// Otherwise the path goes somewhere that the loop does not, such
			// as a return.
			if len(bypass) == 0 || inLoop.Contains(block) ||
				!slices.ContainsFunc(block.Previous, func(previous *regBlockT) bool {
					return previous != bypass[len(bypass)-1] && leavesLoop(previous, inLoop)
				}) {
				continue
			}
			for _, block := range bypass {
				block.bypassLength = alloc.numProgramPoints
			}
		}
	}
}

// True if 'block' is in the loop whose blocks are 'inLoop', or is reached
// from it through blocks that have only one previous block.
func leavesLoop(block *regBlockT, inLoop util.SetT[*regBlockT]) bool {
	for !inLoop.Contains(block) {
		if len(block.Previous) != 1 {
			return false
		}
		block = block.Previous[0]
	}
	return true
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
	slices.SortStableFunc(result, func(x, y *regLoopT) int { return x.loopDepth - y.loopDepth })
	return result
}
