// Copyright 2027 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package util

import (
	"math"
	"math/rand"
	"slices"
	"testing"
)

type testEdgeT struct {
	from int
	to   int
	cost uint64
}

// Node 0 is the source and node 1 is the sink.
func testMinCut(numNodes int, edges []testEdgeT) []bool {
	graph := NewCutGraph(numNodes)
	for _, edge := range edges {
		graph.AddEdge(edge.from, edge.to, edge.cost)
	}
	return graph.MinCut(0, 1)
}

// The best cut, found by trying all of them, and whether any other is
// just as good.
func bestCut(numNodes int, edges []testEdgeT) ([]bool, bool) {
	var best []bool
	bestScore := []uint64{}
	isTied := false
	for bits := range 1 << (numNodes - 2) {
		inSinkSet := make([]bool, numNodes)
		inSinkSet[1] = true
		// Cost, edges, and nodes, from most important to least.
		score := make([]uint64, 3)
		for i := 2; i < numNodes; i++ {
			if (bits>>(i-2))&1 == 1 {
				inSinkSet[i] = true
				score[2] += 1
			}
		}
		for _, edge := range edges {
			if !inSinkSet[edge.from] && inSinkSet[edge.to] {
				score[0] += edge.cost
				score[1] += 1
			}
		}
		order := slices.Compare(score, bestScore)
		if best == nil || order < 0 {
			best = inSinkSet
			bestScore = score
			isTied = false
		} else if order == 0 {
			isTied = true
		}
	}
	return best, isTied
}

func TestMinCutRandom(t *testing.T) {
	sizes := map[int]int{} // of the sink's set
	for seed := range 5000 {
		random := rand.New(rand.NewSource(int64(seed)))
		numNodes := 2 + random.Intn(8)
		// Small costs make for many ties.
		maxCost := []int{1, 3, 1000}[seed%3]
		edges := []testEdgeT{}
		for range random.Intn(4 * numNodes) {
			edges = append(edges, testEdgeT{random.Intn(numNodes),
				random.Intn(numNodes), uint64(random.Intn(maxCost + 1))})
		}
		expected, isTied := bestCut(numNodes, edges)
		if isTied {
			t.Fatalf("seed %d: there should be only one best cut", seed)
		}
		found := testMinCut(numNodes, edges)
		if !slices.Equal(found, expected) {
			t.Fatalf("seed %d: found %v, expected %v", seed, found, expected)
		}
		random.Shuffle(len(edges), func(i, j int) {
			edges[i], edges[j] = edges[j], edges[i]
		})
		if !slices.Equal(testMinCut(numNodes, edges), expected) {
			t.Fatalf("seed %d: the order of the edges matters", seed)
		}
		size := 0
		for _, inSinkSet := range found {
			if inSinkSet {
				size += 1
			}
		}
		sizes[size] += 1
	}
	if len(sizes) < 5 {
		t.Errorf("the cuts are all alike: %v", sizes)
	}
}

func TestMinCutTies(t *testing.T) {
	tests := []struct {
		name     string
		edges    []testEdgeT
		expected []bool
	}{
		{"the last of a row",
			[]testEdgeT{{0, 2, 5}, {2, 3, 5}, {3, 1, 5}},
			[]bool{false, true, false, false}},
		{"one edge instead of two",
			[]testEdgeT{{0, 2, 4}, {2, 3, 2}, {2, 1, 2}, {3, 1, 2}},
			[]bool{false, true, true, true}},
		{"one free edge instead of two",
			[]testEdgeT{{0, 2, 0}, {2, 3, 0}, {2, 1, 0}, {3, 1, 0}},
			[]bool{false, true, true, true}},
		{"costs come before the number of edges",
			[]testEdgeT{{0, 2, 5}, {2, 3, 2}, {2, 1, 2}, {3, 1, 2}},
			[]bool{false, true, false, false}},
		{"costs that overflow when they are scaled",
			[]testEdgeT{{0, 2, 1 << 62}, {2, 3, 7}, {3, 1, 1 << 62}},
			[]bool{false, true, false, true}},
		{"the largest possible costs",
			[]testEdgeT{{0, 2, math.MaxUint64}, {0, 3, math.MaxUint64},
				{2, 1, 7}, {3, 1, math.MaxUint64}},
			[]bool{false, true, false, false}},
	}
	for _, test := range tests {
		found := testMinCut(4, test.edges)
		if !slices.Equal(found, test.expected) {
			t.Errorf("%s: found %v, expected %v", test.name, found, test.expected)
		}
	}
}
