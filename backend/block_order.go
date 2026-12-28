// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package backend

import (
	"cmp"
	"slices"
)

// Ordering a procedure's blocks using the number of times that each was
// executed in a profiled run, so that the jumps and branches that are
// taken most often become fall throughs.
//
// The blocks that are laid out are those that have labels: the first
// block, which is the procedure's entry, and every block that is not
// empty apart from a jump, as jumps and branches to those go to where
// their jumps go instead (see labelBlock).  A block's successors are the
// labeled blocks that its jump or conditional goes to.
//
// The blocks are first put in chains, each block in one of its own.
// Each block that ends with a jump or a conditional has an edge, which is
// the blocks that it goes to and the number of jumps and branches that
// would no longer be executed if one of them followed it.  That saving
// is the block's count for a block that ends with a jump.  For a
// conditional, which is a branch whatever follows it, it is the count of
// the conditional's second next call, as when neither of the blocks it
// goes to follows it, the branch goes to the first and a jump to the
// second.  Taking the edges from the largest saving to the smallest, an
// edge joins the chain ending with its block to the chain beginning with
// one of the blocks it goes to.  A conditional joins the one of its
// blocks that the later edges could save the least by joining, so that
// the others are left for them.  When two savings are equal, an edge
// from a block that ends with a jump goes first, as that saving can
// only be had through its one block, while a conditional's can be had
// through either of its two.  The chain with the entry goes first,
// followed by the others in order of the largest count in each, most
// first, so blocks that were never executed go at the end.

// Whether all of 'blocks' have counts.
func haveCounts[T any](blocks []*CodeBlockT[T]) bool {
	for _, block := range blocks {
		if !block.HasCount {
			return false
		}
	}
	return true
}

// The labeled blocks that 'block' goes to, in the order of its last
// call's next calls, or the one that its jump goes to.
func successors[T any](block *CodeBlockT[T]) []*CodeBlockT[T] {
	if block.hasJump {
		return []*CodeBlockT[T]{block.Next[0].labelBlock()}
	}
	if !block.hasBranch {
		return nil
	}
	result := make([]*CodeBlockT[T], len(block.End.Next))
	for i, next := range block.End.Next {
		result[i] = next.Block.(*CodeBlockT[T]).labelBlock()
	}
	return result
}

// The number of jumps and branches executed with the labeled blocks laid
// out in the order of 'order', according to their counts.  A jump to the
// next block is left out.  A conditional is a branch, and, if neither of
// the blocks it goes to is next, a jump as well, with the branch going
// to the first of them and the jump to the second.
func jumpCost[T any](order []*CodeBlockT[T]) uint64 {
	cost := uint64(0)
	for i, block := range order {
		var next *CodeBlockT[T]
		if i+1 < len(order) {
			next = order[i+1]
		}
		targets := successors(block)
		if block.hasJump {
			if targets[0] != next {
				cost += block.Count
			}
		} else if block.hasBranch {
			cost += block.Count
			if !slices.Contains(targets, next) {
				cost += block.End.Next[1].Block.(*CodeBlockT[T]).Count
			}
		}
	}
	return cost
}

// The labeled blocks of 'blocks', a procedure's blocks, all of which
// have counts, in the order described above.
func orderByCounts[T any](blocks []*CodeBlockT[T]) []*CodeBlockT[T] {
	entry := blocks[0]
	isLabeled := func(block *CodeBlockT[T]) bool {
		return block == entry || !(block.size == 0 && block.hasJump)
	}
	labeled := slices.Clone(blocks)
	labeled = append(labeled[:1], slices.DeleteFunc(labeled[1:], func(block *CodeBlockT[T]) bool {
		return !isLabeled(block)
	})...)

	// The blocks that could follow 'from', saving 'weight' jumps and
	// branches.  Only one of them can follow it.
	type edgeT struct {
		from    *CodeBlockT[T]
		targets []*CodeBlockT[T]
		weight  uint64
	}
	edges := []edgeT{}
	// The chain that each labeled block is in.
	type chainT struct {
		blocks []*CodeBlockT[T]
		count  uint64 // the largest count of its blocks
	}
	chains := map[*CodeBlockT[T]]*chainT{}
	for _, block := range labeled {
		chains[block] = &chainT{blocks: []*CodeBlockT[T]{block}, count: block.Count}
		weight := block.Count
		if block.hasBranch {
			weight = block.End.Next[1].Block.(*CodeBlockT[T]).Count
		}
		targets := slices.DeleteFunc(successors(block), func(target *CodeBlockT[T]) bool {
			return target == block
		})
		if 0 < len(targets) {
			edges = append(edges, edgeT{block, targets, weight})
		}
	}
	// The largest saving first, then those from jumps, and in the order
	// of 'blocks' when otherwise equal.
	slices.SortStableFunc(edges, func(x, y edgeT) int {
		result := cmp.Compare(y.weight, x.weight)
		if result == 0 && x.from.hasBranch != y.from.hasBranch {
			result = 1
			if y.from.hasBranch {
				result = -1
			}
		}
		return result
	})
	// The indexes in 'edges' of the edges to each block.
	incoming := map[*CodeBlockT[T]][]int{}
	for i, edge := range edges {
		for _, target := range edge.targets {
			incoming[target] = append(incoming[target], i)
		}
	}
	canJoin := func(from *CodeBlockT[T], to *CodeBlockT[T]) bool {
		fromChain := chains[from]
		toChain := chains[to]
		return fromChain != toChain && to != entry &&
			fromChain.blocks[len(fromChain.blocks)-1] == from && toChain.blocks[0] == to
	}
	// The largest saving that a later edge in 'edges' than the one at
	// 'index' could have by having 'to' follow another block.
	laterSaving := func(index int, to *CodeBlockT[T]) uint64 {
		for _, i := range incoming[to] {
			if index < i && canJoin(edges[i].from, to) {
				return edges[i].weight
			}
		}
		return 0
	}
	for i, edge := range edges {
		var to *CodeBlockT[T]
		for _, target := range edge.targets {
			if canJoin(edge.from, target) &&
				(to == nil || laterSaving(i, target) < laterSaving(i, to)) {
				to = target
			}
		}
		if to == nil {
			continue
		}
		from := chains[edge.from]
		toChain := chains[to]
		from.blocks = append(from.blocks, toChain.blocks...)
		from.count = max(from.count, toChain.count)
		for _, block := range toChain.blocks {
			chains[block] = from
		}
	}
	others := []*chainT{}
	for _, block := range labeled[1:] {
		chain := chains[block]
		if chain.blocks[0] == block && chain != chains[entry] {
			others = append(others, chain)
		}
	}
	slices.SortStableFunc(others, func(x, y *chainT) int { return cmp.Compare(y.count, x.count) })
	order := slices.Clone(chains[entry].blocks)
	for _, chain := range others {
		order = append(order, chain.blocks...)
	}
	return order
}
