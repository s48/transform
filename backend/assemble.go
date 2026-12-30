// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package backend

import (
	"fmt"
	"math"
	"slices"

	"github.com/s48/transform/cps"
)

// Problems this solves (or at least helps with):
// - If a block contains only a jump to another block we want to
//   to jump directly the second block and not generate code for
//   the unnecessary jump.
// - The size of a jump or branch instruction may depend on how far
//   away the target is.  How far away the target is may depend on
//   the size of jump and branch instructions.  What we do is
//   determine the size of each jump or branch based on a conservative
//   estimate of the target's distance.  We then calculate the actual
//   distances based on these sizes.  This can result in a large
//   instruction being used where a small one would have worked, but
//   only rarely.

// 'T' is the type of the instructions.
// The units for instruction sizes are determined by the back end.

type CodeGeneratorT[T any] interface {
	// Does not generate any final jump or branch instruction.
	GenerateCall(call *cps.CallNodeT) ([]T, int)
	// Offsets may be exact or conservative.
	JumpSize(call *cps.CallNodeT, offset int, offsets []int) int
	// Generates the final jump or branch instruction.
	// Offsets are known.  This must add jumpSize instructions.
	GenerateJump(call *cps.CallNodeT, offset int, offsets []int, jumpSize int) []T
}

// 'counts' has the number of times that the blocks of 'top' were executed
// in a profiled run, or is nil if there was none.
func Assemble[T any](
	top *cps.CallNodeT,
	counts cps.BlockCountsT,
	generator CodeGeneratorT[T],
) []*CodeBlockT[T] {
	blocks, headers := cps.FindLoopBlocks(top, makeCodeBlock[T])
	cps.SetBlockCounts(blocks, counts)
	for _, block := range blocks {
		totalSize := 0
		for call := block.Start; ; call = call.Next[0] {
			insts, size := generator.GenerateCall(call)
			cps.Push(&block.Instructions, insts)
			totalSize += size
			if call == block.End {
				if call.Primop.Name() == "jump" {
					block.hasJump = true
				} else if 2 <= len(call.Next) {
					block.hasBranch = true
				}
				break
			}
		}
		block.size = totalSize
	}
	if haveCounts(blocks) {
		blocks = orderByCounts(blocks)
	} else {
		gatherLoops(blocks, headers)
		blocks = rotateLoops(blocks, headers)
	}
	// Jumps and branches to an empty block that ends with a jump go to
	// where that jump goes instead, so the block could only be reached by
	// falling into it.  That would cost as much as jumping to where it
	// goes, so it is left out, and the blocks on either side of it can
	// fall through to each other.  The first block stays, as it is where
	// the procedure starts.
	blocks = append(blocks[:1], slices.DeleteFunc(blocks[1:], func(block *CodeBlockT[T]) bool {
		return block.size == 0 && block.hasJump
	})...)
	for i, block := range blocks[1:] {
		blocks[i].fallThrough = block
	}
	// Jumps and branches get a maximum size estimate.
	for _, block := range blocks {
		if block.hasJump || block.hasBranch {
			block.jumpSize = generator.JumpSize(
				block.End,
				0,
				nextOffsets(block, true))
		}
	}
	// Set the offsets based on our upper bound on the sizes of blocks.
	setOffsets(blocks)
	// Get the actual sizes of blocks.
	for _, block := range blocks {
		if block.hasJump || block.hasBranch {
			block.jumpSize = generator.JumpSize(
				block.End,
				block.offset+block.size,
				nextOffsets(block, false))
		}
	}
	// Set the offsets to be their real values.
	setOffsets(blocks)
	// Generate code for jumps now that we know the actual offsets.
	for _, block := range blocks {
		if block.hasJump || block.hasBranch {
			insts := block.Instructions
			moreInsts := generator.GenerateJump(
				block.End,
				block.offset+block.size,
				nextOffsets(block, false),
				block.jumpSize)
			instsLoc := &insts[len(insts)-1]
			*instsLoc = append(*instsLoc, moreInsts...)
		}
	}
	return blocks
}

// Reorders 'blocks' so that each loop's blocks are together, with the
// blocks that were between them put after the last of them.  The blocks
// in between are ones that are reached by leaving the loop.  They are run
// once for each time that the loop is entered, and leaving them there can
// cost a jump around them in every iteration.  For example, the block
// that reloads registers when a loop exits is often next to the block
// that jumps back, which is where rotateLoops puts the header, and the
// header then can't fall through to the rest of the loop.
//
// Outer loops are done first, so that a block moved out of an inner loop
// is still among the blocks of the outer loops that it is in.  Otherwise
// the order doesn't change.  In particular, the first block stays first.
// 'headers' are the loop headers among 'blocks'.
func gatherLoops[T any](blocks []*CodeBlockT[T], headers []*CodeBlockT[T]) {
	outerFirst := slices.Clone(headers)
	slices.SortStableFunc(outerFirst, func(x, y *CodeBlockT[T]) int {
		return x.LoopDepth - y.LoopDepth
	})
	for _, header := range outerFirst {
		isInside := func(block *CodeBlockT[T]) bool { return cps.IsInLoop(block, header) }
		isOutside := func(block *CodeBlockT[T]) bool { return !isInside(block) }
		rest := blocks[slices.IndexFunc(blocks, isInside):]
		inside := cps.Filter(isInside, rest)
		outside := cps.Filter(isOutside, rest)
		copy(rest, slices.Concat(inside, outside))
	}
}

// Moves each loop's header block, when it ends with a branch, to just
// after the block that jumps back to it, so that a loop whose header
// tests for leaving it has one branch per iteration instead of a branch
// at the top and a jump at the bottom:
//
//	header:                      j header
//	  bge  i,n,exit            body:
//	body:                        ...
//	  ...                ->    header:
//	  j    header                blt  i,n,body
//	exit:                      exit:
//
// Entering the loop then takes a jump to the header, once.  A header
// that ends with a jump gains nothing from this, as it would then need
// a jump to the block that used to follow it.  If several blocks jump
// back to the header, it goes after the last of them.  The first block,
// the procedure's entry, stays first.  'headers' are the loop headers among
// 'blocks'.
func rotateLoops[T any](blocks []*CodeBlockT[T], headers []*CodeBlockT[T]) []*CodeBlockT[T] {
	for _, header := range headers {
		if header == blocks[0] || !header.hasBranch {
			continue
		}
		latch := -1
		for i, block := range blocks {
			if slices.Contains(header.BackEdges, block) {
				latch = i
			}
		}
		if latch < 0 {
			continue
		}
		at := slices.Index(blocks, header)
		blocks = slices.Insert(blocks, latch+1, header)
		if latch < at {
			at += 1
		}
		blocks = slices.Delete(blocks, at, at+1)
	}
	return blocks
}

func nextOffsets[T any](block *CodeBlockT[T], useMax bool) []int {
	call := block.End
	targets := call.Next
	if len(call.Next) == 0 {
		targets = []*cps.CallNodeT{block.Next[0].Start}
	}
	offsets := make([]int, len(targets))
	fallThrough := block.fallThrough
	for i, next := range targets {
		nextBlock := next.Block.(*CodeBlockT[T]).labelBlock()
		if nextBlock != fallThrough {
			if useMax {
				offsets[i] = math.MaxInt
			} else {
				offsets[i] = nextBlock.offset
			}
		}
	}
	return offsets
}

func setOffsets[T any](blocks []*CodeBlockT[T]) {
	offset := 0
	for _, block := range blocks {
		block.offset = offset
		offset += block.size
		if block.hasJump || block.hasBranch {
			offset += block.jumpSize
		}
	}
}

type CodeBlockT[T any] struct {
	cps.GenericLoopBlockT[*CodeBlockT[T]]

	Instructions [][]T
	size         int
	jumpSize     int
	offset       int
	fallThrough  *CodeBlockT[T]
	hasJump      bool
	hasBranch    bool
}

func makeCodeBlock[T any]() *CodeBlockT[T] {
	return &CodeBlockT[T]{}
}

func (block *CodeBlockT[T]) Offset() int {
	return block.offset
}

func (block *CodeBlockT[T]) String() string {
	return fmt.Sprintf("%s_%d", block.Start.Name, block.Start.Id)
}

func (block *CodeBlockT[T]) labelBlock() *CodeBlockT[T] {
	if block.size == 0 && block.hasJump {
		return block.Next[0].labelBlock()
	}
	return block
}

func (block *CodeBlockT[T]) LastCall() *cps.CallNodeT {
	return block.End
}
