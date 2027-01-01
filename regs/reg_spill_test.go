// Copyright 2027 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package regs

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// The number of loads, including those of constants, that are executed
// in 'block'.
func (block *regBlockT) countLoads(moves RegMoveMapT) uint64 {
	result := uint64(0)
	for _, call := range block.calls {
		callMoves := moves[call]
		if callMoves == nil {
			continue
		}
		for _, move := range slices.Concat(callMoves.Before, callMoves.At) {
			if move.From.Register == nil {
				result += block.Count
			}
		}
	}
	return result
}

func countAllLoads(blocks []*regBlockT, moves RegMoveMapT) uint64 {
	result := uint64(0)
	for _, block := range blocks {
		result += block.countLoads(moves)
	}
	return result
}

// Takes links out of registers to get the fewest possible loads without
// storing any more values or putting any more links in registers.  This is
// a minimum cut, as in spill, but with everything known.  Must be called after
// findMoves, which assigns the slots.
func (alloc *allocatorT) minimizeLoads() {
	nodes := map[*linkT]int{} // those that are not registerNode
	movable := []*linkT{}
	for _, link := range alloc.allLinks() {
		vart := regAlloc(link.variable)
		if link.chain == nil {
			if link.source == nil || link.source.Register == nil {
				nodes[link] = memoryNode
			}
		} else if !link.isAnchor && (vart.hasSlot || vart.constant != nil) {
			nodes[link] = numFixedNodes + len(movable)
			cps.Push(&movable, link)
		}
	}
	graph := util.NewCutGraph(numFixedNodes + len(movable))
	for link, from := range nodes {
		for _, next := range slices.Concat(link.ends, link.splits) {
			to, found := nodes[next]
			if !found {
				to = registerNode
			}
			count := min(link.count, next.count)
			graph.AddEdge(from, to, count)
			// A jump to an output with a different slot has to store the value
			// there, and so to load it if it isn't in a register.
			argument := regAlloc(link.variable)
			output := regAlloc(next.variable)
			if output.hasSlot &&
				!(argument.hasSlot && argument.slot == output.slot) {

				graph.AddEdge(from, registerNode, count)
			}
		}
		for range link.fixedUses {
			graph.AddEdge(from, registerNode, link.count)
		}
	}
	inRegister := graph.MinCut(memoryNode, registerNode)
	for i, link := range movable {
		if !inRegister[numFixedNodes+i] {
			link.chain.root().removeLink(link)
			alloc.unchainedLinks.Add(link)
		}
	}
}

// The number of times each block is executed in a few random runs.  Long
// runs are stopped, but not at a jump, as then it would have been executed
// more often than its target.
func randomTestCounts(random *rand.Rand, start *regBlockT) cps.BlockCountsT {
	counts := cps.BlockCountsT{}
	for range 1 + random.Intn(3) {
		block := start
		for i := 0; ; i++ {
			counts[block.Start] += 1
			if len(block.Next) == 0 || 40 < i && len(block.Next) != 1 {
				break
			}
			// Conditionals usually go the same way.
			next := 0
			if random.Intn(4) == 0 {
				next = random.Intn(len(block.Next))
			}
			block = block.Next[next]
		}
	}
	var visit func(block *regBlockT)
	visited := util.NewSet[*regBlockT]()
	visit = func(block *regBlockT) {
		if !visited.Contains(block) {
			visited.Add(block)
			counts[block.Start] += 0 // no block may be without a count
			for _, next := range block.Next {
				visit(next)
			}
		}
	}
	visit(start)
	return counts
}

// Link a leads to b.  Spilling a also spills b, unless b is executed more often
// than a and its value is needed in a register.
func TestSpillBelow(t *testing.T) {
	anchorCount := func(count uint64) func(*linkT, *linkT) {
		return func(a *linkT, b *linkT) {
			anchor := &linkT{variable: b.variable, count: count, isAnchor: true}
			newChain(anchor, testClass)
			joinLinks(b, anchor)
		}
	}
	output := func(inMemory bool) *linkT {
		vart := &cps.VariableT{Name: "output"}
		regAlloc(vart).inMemory = inMemory
		return &linkT{variable: vart, count: 100, spilled: inMemory}
	}
	tests := []struct {
		name    string
		setup   func(a *linkT, b *linkT)
		spilled bool // whether b is
	}{
		{"not used", func(a *linkT, b *linkT) {}, true},
		{"used as often", anchorCount(100), false},
		{"used less often", anchorCount(5), true},
		{"loaded in either place", anchorCount(10), true},
		{"used in a fixed register", func(a *linkT, b *linkT) {
			cps.Push(&b.fixedUses, fixedUseT{})
		}, false},
		{"passed to an output in a register", func(a *linkT, b *linkT) {
			link := output(false)
			newChain(link, testClass)
			cps.Push(&b.splits, link)
		}, false},
		{"passed to an output with its own slot", func(a *linkT, b *linkT) {
			cps.Push(&b.splits, output(true))
		}, false},
		{"passed to an output that can share its slot", func(a *linkT, b *linkT) {
			joinLinks(b, output(true))
		}, true},
		{"its variable is not in memory", func(a *linkT, b *linkT) {
			b.variable = &cps.VariableT{Name: "other"}
			newChain(b, testClass)
			anchorCount(5)(a, b)
		}, false},
	}
	for _, test := range tests {
		vart := &cps.VariableT{Name: "v"}
		a := &linkT{variable: vart, count: 10}
		b := &linkT{variable: vart, count: 100}
		joinLinks(a, b)
		test.setup(a, b)
		alloc := &allocatorT{unchainedLinks: util.NewSet(a, b)}
		alloc.spill(a)
		if !a.spilled || b.spilled != test.spilled {
			t.Errorf("%s: spilled is %v and %v", test.name, a.spilled, b.spilled)
		}
	}
}

// Checks how close the allocator's loads are to the fewest possible for the
// values that it puts in memory.
func TestSpillRandom(t *testing.T) {
	found := uint64(0)
	best := uint64(0)
	worse := 0
	for seed := range 4000 {
		setTestRegisters(3 + seed%4)
		useAllocatedFixed(seed%3 == 1)
		random := rand.New(rand.NewSource(int64(seed)))
		start := randomTestBlocks(random, 12, 5, seed%4 != 0)[0]
		counts := randomTestCounts(random, start)
		blocks := orderBlocks(start)
		alloc := newTestAllocator(blocks)
		alloc.counts = counts
		alloc.finishTestAllocation(blocks)
		checkAllocation(t, alloc)
		moves, _ := alloc.findMoves(blocks)
		loads := countAllLoads(blocks, moves)
		alloc.minimizeLoads()
		moves, _ = alloc.findMoves(blocks)
		fewest := countAllLoads(blocks, moves)
		if loads < fewest {
			t.Fatalf("seed %d: %d loads, but %d should be the fewest", seed, loads,
				fewest)
		}
		if fewest < loads {
			worse += 1
		}
		found += loads
		best += fewest
	}
	useAllocatedFixed(false)
	t.Logf("%d loads, could be %d, more than necessary in %d programs", found,
		best, worse)
	// Most of the difference is from loading constants.
	if best+best/200 < found {
		t.Errorf("there are %d loads and there could be %d", found, best)
	}
}

// Two nested loops.  There is no register for v, or for constant c, at the
// top of the outer loop.  There are enough for both in the inner loop, where
// their only uses are on one side of a conditional.
func TestSpillNested(t *testing.T) {
	tests := []struct {
		name     string
		useCount uint64 // for the block with the uses
		loadedIn int    // the block that should have the loads
	}{
		{"never used", 0, 3},
		{"rarely used", 10, 3},
		{"often used", 900, 1},
		// Either place is as good, and the later one is chosen.
		{"used once for each trip of the outer loop", 100, 3},
	}
	for _, test := range tests {
		setTestRegisters(3)
		vars := testVars("v c x y z")
		vc := vars[:2]
		xyz := vars[2:]
		blocks := []*regBlockT{}
		for range 7 {
			cps.Push(&blocks, makeRegBlock())
		}
		entry, outer, inner, use, skip, next, latch := blocks[0], blocks[1],
			blocks[2], blocks[3], blocks[4], blocks[5], blocks[6]
		call := func(block *regBlockT, inputs, outputs []*cps.VariableT) {
			block.addTestCall(inputs, cps.EarlyRegUse, outputs, cps.LateRegUse)
		}
		exit := makeRegBlock()
		call(entry, nil, vars[:1])
		entry.addTestConstant(vars[1])
		call(entry, nil, nil)
		call(outer, nil, nil)
		call(outer, nil, xyz)
		call(outer, nil, nil)
		call(outer, xyz, nil)
		call(outer, nil, nil)
		call(inner, nil, nil)
		call(inner, nil, nil)
		call(use, nil, nil)
		call(use, vc, nil)
		call(use, nil, nil)
		call(skip, nil, nil)
		call(next, nil, nil)
		call(next, nil, nil)
		call(latch, nil, nil)
		call(latch, nil, nil)
		call(exit, nil, nil)
		// The jumps back can't come from conditionals.
		innerBack := makeRegBlock()
		call(innerBack, nil, nil)
		outerBack := makeRegBlock()
		call(outerBack, nil, nil)
		entry.makeTestJump(outer)
		outer.makeTestJump(inner)
		inner.AddNext(use)
		inner.AddNext(skip)
		use.makeTestJump(next)
		skip.makeTestJump(next)
		next.AddNext(innerBack)
		next.AddNext(latch)
		innerBack.makeTestJump(inner)
		latch.AddNext(outerBack)
		latch.AddNext(exit)
		outerBack.makeTestJump(outer)

		ordered := orderBlocks(entry)
		alloc := newTestAllocator(ordered)
		alloc.counts = cps.BlockCountsT{entry.Start: 1, outer.Start: 100,
			inner.Start: 1000, use.Start: test.useCount,
			skip.Start: 1000 - test.useCount, next.Start: 1000,
			innerBack.Start: 900, latch.Start: 100, outerBack.Start: 99,
			exit.Start: 1}
		alloc.finishTestAllocation(ordered)
		checkAllocation(t, alloc)
		moves, _ := alloc.findMoves(ordered)
		for _, block := range ordered {
			// Count places and not executions.
			block.Count = 1
			expected := uint64(0)
			if block == blocks[test.loadedIn] {
				expected = 2
			}
			found := block.countLoads(moves)
			if found != expected {
				t.Errorf("%s: %d loads in block %d, expected %d", test.name, found,
					slices.Index(blocks, block), expected)
			}
		}
		random := rand.New(rand.NewSource(1))
		for range 10 {
			simulate(t, random, entry, moves, 60)
		}
	}
}
