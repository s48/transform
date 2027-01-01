// Copyright 2027 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Spilling links.  See the description at the top of reg_alloc.go.
//
// When there is no register for a link its value has to be loaded from memory
// somewhere between that link and each of the uses that it leads to.  The
// best place may not be just below the link.  If the value is only used on
// one side of a conditional, loading it there instead of above the
// conditional may mean that it is almost never loaded.  The links between the
// two places are then not worth having in registers.
//
// So spilling a link decides where the value is to be loaded, given what is
// known so far, and also spills the links that are of no use.  Links that were
// in chains are taken out of them, which leaves their registers for others.
//
// A path is only tried if it connects two places where the value is in a
// register, or one where it is a constant to one where it is in a register.
// There are two ways that a link in a chain can still turn out to be of no
// use:
//   - Most often, only part of the path could be added.  The links in a path
//     are added from the lower end up until there is one that has to be
//     spilled.  The ones below it now lead down from memory instead of from
//     a register.  They are only of use if loading the value above them takes
//     fewer loads than doing it below them.  If not they are spilled right
//     away, before any other path is tried.
//   - The link is where two paths join, such as after a conditional, and was
//     added as part of the first path.  If the second path then can't be
//     added the value also has to be loaded on the way in from that side.
//     Loading it on both sides may be no better than loading it once below
//     the link.
//
// The loads are placed using a minimum cut of a graph in which:
//   - The nodes are the links that could be spilled, plus the source and the
//     sink.  They include links that have not been put in a chain, which are
//     treated as if there were a register for them.
//   - The source is all of the links that are known to be in memory.
//   - The sink is all of the links that are known to be in registers.
//   - The edges are the places where the value goes from one link to another.
//     There is also an edge to the sink wherever the value has to be in a
//     register for some other reason.  These are uses in fixed registers, and
//     jumps that have to store the value in the slot of an output that is in
//     memory.
//   - The cost of an edge is the number of times that it is executed.
//
// The cut divides the nodes into those on the source's side, which will be in
// memory, and those on the sink's side, which will be in registers.  The value
// is loaded at each edge that goes from the source's side to the sink's, so
// the cost of the cut is the number of loads that are executed.  Edges that go
// the other way cost nothing, because a value that is ever in memory is stored
// when it is created.  The links on the source's side are spilled.
//
// If two places are equally good then the cut is the one closest to the uses,
// which needs the fewest registers.

package regs

import (
	"slices"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// The nodes for links that are not being considered.
const (
	memoryNode = iota
	registerNode
	numFixedNodes
)

// Spill a link and any links that it leaves with no reason to be in registers.
func (alloc *allocatorT) spill(link *linkT) {
	alloc.markSpilled(link)
	links := link.spillable()
	nodes := map[*linkT]int{}
	for i, link := range links {
		nodes[link] = numFixedNodes + i
	}
	node := func(link *linkT) int {
		if link.isInMemory() {
			return memoryNode
		}
		result, found := nodes[link]
		if !found {
			return registerNode
		}
		return result
	}
	graph := util.NewCutGraph(numFixedNodes + len(links))
	for _, link := range links {
		for _, start := range link.starts {
			if start.isInMemory() {
				graph.AddEdge(memoryNode, node(link), min(start.count, link.count))
			}
		}
		for _, next := range slices.Concat(link.ends, link.splits) {
			count := min(link.count, next.count)
			graph.AddEdge(node(link), node(next), count)
			if link.isStoredBelow(next) {
				graph.AddEdge(node(link), registerNode, count)
			}
		}
		for range link.fixedUses {
			graph.AddEdge(node(link), registerNode, link.count)
		}
	}
	isUseful := graph.MinCut(memoryNode, registerNode)
	changed := []*chainT{}
	for i, link := range links {
		if isUseful[numFixedNodes+i] {
			continue
		}
		chain := link.chain.root()
		if chain != nil {
			chain.removeLink(link)
			alloc.unchainedLinks.Add(link)
			if !slices.Contains(changed, chain) {
				cps.Push(&changed, chain)
			}
		}
		alloc.markSpilled(link)
	}
	for _, chain := range changed {
		alloc.linksRemoved(chain)
	}
}

func (alloc *allocatorT) markSpilled(link *linkT) {
	link.spilled = true
	alloc.putInMemory(link.variable)
	alloc.removeFromSearches([]*linkT{link})
}

// The value is not in a register when it gets to the link.
func (link *linkT) isInMemory() bool {
	return link.spilled || link.source != nil && link.source.Register == nil
}

// True if the link's value is known to need storing when it goes to 'next',
// which is one of its ends or splits.  This is when 'next' is for the output of
// a JumpLambda that is in memory and the jump's argument can't be in the same
// slot as the output, either because it is a constant, which has no slot, or
// because it is live after the jump.
func (link *linkT) isStoredBelow(next *linkT) bool {
	return regAlloc(next.variable).inMemory &&
		(regAlloc(link.variable).constant != nil ||
			slices.Contains(link.splits, next))
}

// True if the link could be spilled without having to store a value that
// might not need to be stored otherwise.  Constants are never stored.
func (link *linkT) canSpill() bool {
	alloc := regAlloc(link.variable)
	return !link.isAnchor && !link.spilled && link.source == nil &&
		(link.chain == nil || alloc.inMemory || alloc.constant != nil)
}

// The links that could be spilled and that are connected to this one, either
// directly or by way of others that could be.
func (link *linkT) spillable() []*linkT {
	result := []*linkT{}
	seen := util.NewSet(link)
	addNeighbors := func(link *linkT) {
		for _, next := range slices.Concat(link.starts, link.ends, link.splits) {
			if !seen.Contains(next) && next.canSpill() {
				seen.Add(next)
				cps.Push(&result, next)
			}
		}
	}
	addNeighbors(link)
	for i := 0; i < len(result); i++ {
		addNeighbors(result[i])
	}
	return result
}

func (chain *chainT) removeLink(link *linkT) {
	link.chain = nil
	chain.links = slices.DeleteFunc(chain.links,
		func(other *linkT) bool { return other == link })
}

// Update everything that depends on the chain's links after some have been
// removed.  The chain may have none left, in which case it is removed.  The
// remaining links do not have to be connected to each other.
func (alloc *allocatorT) linksRemoved(chain *chainT) {
	alloc.removeFromPoints(chain, chain.liveRange)
	chain.liveRange = &liveRangeT{}
	for _, link := range chain.links {
		chain.liveRange = chain.liveRange.union(&link.liveRange)
	}
	chain.allowed = alloc.allowedRegisters(chain.liveRange, chain.class)
	for other := range chain.conflicts {
		other.conflicts.Remove(chain)
	}
	chain.conflicts = util.NewSet[*chainT]()
	if len(chain.links) == 0 {
		chain.cancelSearch()
		alloc.classInputs(chain.class).chains.Remove(chain)
		return
	}
	alloc.addConflicts(chain, chain.liveRange)
	alloc.startSearch(chain)
}

func (alloc *allocatorT) removeFromPoints(chain *chainT, live *liveRangeT) {
	for _, interval := range live.intervals {
		for i := interval.start; i < interval.end; i++ {
			alloc.chainPoints[i].Remove(chain)
		}
	}
}
