// Copyright 2025 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Determining the program's loop structure.  This can't yet handle
// irreducible call graphs.

package cps

import (
	"slices"

	"github.com/s48/transform/util"
)

// A basic block and its place in the loops of its procedure.  An
// analysis that needs the loops embeds this in its own block type, which
// is the type parameter:
//
//	type myBlockT struct {
//		cps.GenericLoopBlockT[*myBlockT]
//		...
//	}
//
// An analysis that needs only the loops can use LoopBlockT instead.  The
// block's calls are those from Start, by way of each one's only next
// call, to End.  Next has the blocks that End goes to, and Previous those
// that go to Start.  FindLoops sets Previous and the loop fields.
type GenericLoopBlockT[B comparable] struct {
	Start    *CallNodeT
	End      *CallNodeT
	Next     []B
	Previous []B

	// The header of the innermost loop that the block is in, which for a
	// header is the block itself, or nil if the block is in no loop.
	LoopHeader B
	// The number of loops that the block is in.
	LoopDepth int

	// The number of times that the block was executed in a profiled run,
	// if HasCount (see SetBlockCounts).  If not, an analysis may put an
	// estimate in Count.  FindLoops leaves these as they are.
	Count    uint64
	HasCount bool

	// Only loop headers have these.
	// The blocks that go to the header from in the loop and from outside
	// it, each in the order of the header's Previous.
	BackEdges []B
	Entries   []B
	// The loop's blocks, including the header and the blocks of the loops
	// in it, in the order in which FindLoops was given them.
	LoopBlocks   []B
	LoopParent   B   // the header of the next outer loop, if any
	LoopChildren []B // the headers of the loops directly in this one

	dominator   B
	otherBlocks util.SetT[B] // LoopBlocks without the header
}

// The type of an analysis's blocks: a pointer to a struct that embeds
// GenericLoopBlockT.
type LoopBlockerT[B comparable] interface {
	comparable
	BasicBlockT
	Loop() *GenericLoopBlockT[B]
}

// The GenericLoopBlockT that an analysis's block embeds.
func (block *GenericLoopBlockT[B]) Loop() *GenericLoopBlockT[B] {
	return block
}

func (block *GenericLoopBlockT[B]) Initialize(start *CallNodeT, end *CallNodeT) {
	block.Start = start
	block.End = end
}

// Adds 'next' to the block's Next.  FindLoops sets Previous from Next.
func (block *GenericLoopBlockT[B]) AddNext(next BasicBlockT) {
	block.Next = append(block.Next, next.(B))
}

func (block *GenericLoopBlockT[B]) GetEnd() *CallNodeT {
	return block.End
}

// A block for an analysis that needs only the loops.
type LoopBlockT struct {
	GenericLoopBlockT[*LoopBlockT]
}

func MakeLoopBlock() *LoopBlockT {
	return &LoopBlockT{}
}

func compareLoopBlocks(a, b *LoopBlockT) int {
	return compareIds(a.Start, b.Start)
}

// The number of times that basic blocks were executed in a profiled run,
// by the blocks' first calls.  A block that is not in the map has no
// count.
type BlockCountsT map[*CallNodeT]uint64

// Sets the Count and HasCount of each of 'blocks' from 'counts', which
// may be nil.
func SetBlockCounts[B LoopBlockerT[B]](blocks []B, counts BlockCountsT) {
	for _, block := range blocks {
		loop := block.Loop()
		loop.Count, loop.HasCount = counts[loop.Start]
	}
}

// Finds the basic blocks in 'top', a procedure, using 'makeBlock' to make
// them, and the loops among them.  Returns the blocks, in the order that
// FindBasicBlocks finds them, and the loop headers, each before the
// headers of the loops in its loop.  As with FindBasicBlocks, each call
// has the block that it is in as its Block.
func FindLoopBlocks[B LoopBlockerT[B]](
	top *CallNodeT,
	makeBlock func() B,
) ([]B, []B) {
	blocks := FindBasicBlocks(top, makeBlock)
	return blocks, FindLoops(blocks)
}

// Finds the loops among 'blocks', whose Start, End and Next fields are
// set and whose first block is the procedure's entry, and sets the
// blocks' Previous and loop fields.  Returns the loop headers, each before
// the headers of the loops in its loop.
func FindLoops[B LoopBlockerT[B]](blocks []B) []B {
	var none B
	for _, block := range blocks {
		loop := block.Loop()
		*loop = GenericLoopBlockT[B]{Start: loop.Start, End: loop.End,
			Next:  loop.Next,
			Count: loop.Count, HasCount: loop.HasCount}
	}
	for _, block := range blocks {
		for _, next := range block.Loop().Next {
			Push(&next.Loop().Previous, block)
		}
	}

	FindDominators(
		blocks[0],
		func(block B) []B { return block.Loop().Next },
		func(block B, dominator B) { block.Loop().dominator = dominator })

	// Find loop headers by looking for edges whose tail dominates
	// their head.  All blocks on paths upwards from the tail to the
	// head are in the loop.
	headers := []B{}
	for _, block := range blocks {
		for _, next := range block.Loop().Next {
			for dom := block.Loop().dominator; dom !=
				blocks[0]; dom = dom.Loop().dominator {

				if next == dom {
					header := next.Loop()
					if len(header.BackEdges) == 0 {
						Push(&headers, next)
						header.otherBlocks = util.NewSet[B]()
					}
					Push(&header.BackEdges, block)
					addLoopBlocks(next, block)
					break
				}
			}
		}
	}

	// Sort loops from biggest to smallest.
	slices.SortFunc(headers,
		func(x, y B) int {
			return len(y.Loop().otherBlocks) - len(x.Loop().otherBlocks)
		})

	// The sorting means that outer loops are processed before inner
	// loops, so that each loop ends up with its proper depth and
	// immediate parent.
	for _, header := range headers {
		loop := header.Loop()
		loop.LoopDepth += 1
		loop.LoopParent = loop.LoopHeader
		loop.LoopHeader = header
		if loop.LoopParent != none {
			Push(&loop.LoopParent.Loop().LoopChildren, header)
		}
		for block := range loop.otherBlocks {
			block.Loop().LoopHeader = header
			block.Loop().LoopDepth = loop.LoopDepth
		}
		loop.BackEdges = nil
		for _, previous := range loop.Previous {
			if IsInLoop(previous, header) {
				Push(&loop.BackEdges, previous)
			} else {
				Push(&loop.Entries, previous)
			}
		}
	}
	for _, block := range blocks {
		for header := block.Loop().LoopHeader; header !=
			none; header = header.Loop().LoopParent {

			Push(&header.Loop().LoopBlocks, block)
		}
	}
	return headers
}

// Walk up the Previous links from 'block' until you hit 'header',
// adding everything to 'header's otherBlocks.
func addLoopBlocks[B LoopBlockerT[B]](header B, block B) {
	loop := header.Loop()
	if block == header || loop.otherBlocks.Contains(block) {
		return
	}
	loop.otherBlocks.Add(block)
	for _, previous := range block.Loop().Previous {
		addLoopBlocks(header, previous)
	}
}

// Whether 'block' is in the loop whose header is 'header', directly or in
// a loop in it.
func IsInLoop[B LoopBlockerT[B]](block B, header B) bool {
	return block == header || header.Loop().otherBlocks.Contains(block)
}

// Whether every path from the procedure's entry to 'block' goes through
// 'dominator'.  A block dominates itself.
func Dominates[B LoopBlockerT[B]](dominator B, block B) bool {
	var none B
	for {
		if block == dominator {
			return true
		}
		// The entry is the only block that is its own dominator.
		next := block.Loop().dominator
		if next == block || next == none {
			return false
		}
		block = next
	}
}

//----------------------------------------------------------------
// Cooper, Keith D.; Harvey, Timothy J; Kennedy, Ken (2001).
// "A Simple, Fast Dominance Algorithm"

// Calls 'setResult' on each node that can be reached from 'rootNode' by way
// of 'succ', and on the node's immediate dominator.  The root is its own.
func FindDominators[T comparable](
	rootNode T,
	succ func(T) []T,
	setResult func(T, T),
) {
	nodes := []T{}
	indexes := map[T]int{}
	var findNodes func(node T)
	findNodes = func(node T) {
		Push(&nodes, node)
		indexes[node] = 1 // just a placeholder
		for _, child := range succ(node) {
			if indexes[child] == 0 {
				findNodes(child)
			}
		}
	}
	findNodes(rootNode)
	slices.Reverse(nodes) // preorder -> postorder
	for i, node := range nodes {
		indexes[node] = i
	}
	predecessors := map[int][]int{}
	// Walk the nodes in preorder so that the predecessors are
	// in the right order for the algorithm (a node's first predecessor
	// must be before it the preorder).
	for i := len(nodes) - 1; 0 <= i; i-- {
		node := nodes[i]
		for _, successor := range succ(node) {
			index := indexes[successor]
			predecessors[index] = append(predecessors[index], i)
		}
	}
	// Nodes are indexed postorder, so the start node has the highest index.
	root := len(nodes) - 1
	doms := make([]int, len(nodes))
	for i := range doms {
		doms[i] = -1
	}
	doms[root] = root
	changed := true
	for changed {
		changed = false
		for i := root - 1; 0 <= i; i-- {
			newIdom := predecessors[i][0]
			for _, other := range predecessors[i][1:] {
				if doms[other] != -1 {
					for other != newIdom {
						for other < newIdom {
							other = doms[other]
						}
						for newIdom < other {
							newIdom = doms[newIdom]
						}
					}
				}
			}
			if doms[i] != newIdom {
				doms[i] = newIdom
				changed = true
			}
		}
	}
	for i, node := range nodes {
		setResult(node, nodes[doms[i]])
	}
}
