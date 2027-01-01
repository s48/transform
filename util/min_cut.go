// Copyright 2027 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package util

import (
	"math"
)

// A directed graph with a cost for each edge, for finding minimum cuts.
// A cut divides the nodes into two sets, one containing a given source
// node and the other a given sink node.  Its cost is the sum of the costs
// of the edges that go from the source's set to the sink's.  Edges that
// go the other way cost nothing.
type CutGraphT struct {
	// For each edge there is another one in the opposite direction, which
	// is next to it: the edges at 2n and 2n+1 are a pair.
	edges []cutEdgeT
	nodes [][]int // the indexes of the edges that leave each node
}

type cutEdgeT struct {
	to       int
	cost     uint64
	capacity uint64 // how much more can flow along the edge
}

// The nodes are the integers from zero up to 'numNodes'.
func NewCutGraph(numNodes int) *CutGraphT {
	return &CutGraphT{nodes: make([][]int, numNodes)}
}

func (graph *CutGraphT) AddEdge(from int, to int, cost uint64) {
	index := len(graph.edges)
	graph.edges = append(graph.edges,
		cutEdgeT{to: to, cost: cost}, cutEdgeT{to: from})
	graph.nodes[from] = append(graph.nodes[from], index)
	graph.nodes[to] = append(graph.nodes[to], index+1)
}

// Finds the cut with the lowest cost.  If there are several then it is one
// of those that cut the fewest edges and, of these, the one with the fewest
// nodes in the sink's set.  There is only one such cut, so the result
// doesn't depend on the order in which the edges were added.  Returns
// whether each node is in the sink's set.
//
// The cost of a minimum cut is equal to the largest amount that can flow
// from the source to the sink when each edge's cost is the most that can
// flow along it.  This finds such a flow using Dinic's algorithm.  Flow is
// added along shortest paths until no more can be, and then the nodes are
// divided by the edges that can't carry any more.
func (graph *CutGraphT) MinCut(source int, sink int) []bool {
	// Scaling the costs and adding one to each makes the number of edges
	// decide between cuts whose costs are equal.  Very large costs are
	// reduced to keep the sum of the capacities from overflowing.
	scale := uint64(len(graph.edges)/2 + 1)
	maxCost := math.MaxInt64/scale/scale - 1
	for i := range graph.edges {
		graph.edges[i].capacity = 0
		if i%2 == 0 {
			graph.edges[i].capacity = min(graph.edges[i].cost, maxCost)*scale + 1
		}
	}
	for {
		distances := graph.distances(source)
		if distances[sink] == -1 {
			break
		}
		unused := make([]int, len(graph.nodes))
		for graph.addFlow(source, sink, math.MaxUint64, distances, unused) != 0 {
		}
	}

	// Everything that can still send flow to the sink has to be in its set.
	inSinkSet := make([]bool, len(graph.nodes))
	inSinkSet[sink] = true
	todo := []int{sink}
	for i := 0; i < len(todo); i++ {
		for _, index := range graph.nodes[todo[i]] {
			from := graph.edges[index].to
			if !inSinkSet[from] && graph.edges[index^1].capacity != 0 {
				inSinkSet[from] = true
				todo = append(todo, from)
			}
		}
	}
	return inSinkSet
}

// The number of edges in the shortest path from 'source' to each node
// along edges that can carry more, or -1 if there is no such path.
func (graph *CutGraphT) distances(source int) []int {
	result := make([]int, len(graph.nodes))
	for i := range result {
		result[i] = -1
	}
	result[source] = 0
	todo := []int{source}
	for i := 0; i < len(todo); i++ {
		for _, index := range graph.nodes[todo[i]] {
			edge := graph.edges[index]
			if edge.capacity != 0 && result[edge.to] == -1 {
				result[edge.to] = result[todo[i]] + 1
				todo = append(todo, edge.to)
			}
		}
	}
	return result
}

// Adds as much flow as possible, up to 'limit', along one path from 'from'
// to the sink, going one further from the source with each edge.  Returns
// the amount added, which is zero if there is no path.  unused[n] is the
// position in nodes[n] of the first edge that might still be of use.
// Those before it have been found not to lead to the sink.
func (graph *CutGraphT) addFlow(
	from int,
	sink int,
	limit uint64,
	distances []int,
	unused []int,
) uint64 {
	if from == sink {
		return limit
	}
	for ; unused[from] < len(graph.nodes[from]); unused[from]++ {
		index := graph.nodes[from][unused[from]]
		edge := graph.edges[index]
		if edge.capacity == 0 || distances[edge.to] != distances[from]+1 {
			continue
		}
		flow := graph.addFlow(edge.to, sink, min(limit, edge.capacity),
			distances, unused)
		if flow != 0 {
			graph.edges[index].capacity -= flow
			graph.edges[index^1].capacity += flow
			return flow
		}
	}
	return 0
}
