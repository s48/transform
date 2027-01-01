// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package regs

import (
	"maps"
	"math/rand"
	"slices"
	"strings"
	"testing"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Put every link in its own chain and assign registers greedily, in a
// random order, so that values move around as much as possible.
func TestMovesRandom(t *testing.T) {
	setTestRegisters(60)
	count := 0
	for seed := range 1000 {
		random := rand.New(rand.NewSource(int64(seed)))
		blocks := orderBlocks(randomTestBlocks(random, 10, 5, seed%2 == 0)[0])
		alloc := newTestAllocator(blocks)
		alloc.makeLinks(blocks)
		for _, link := range alloc.allLinks() {
			// And some are left in memory.
			if link.chain == nil && link.source == nil && random.Intn(4) < seed%5 {
				if link.followsAnchor {
					// It can only be in the anchor's chain.
					chain := link.starts[0].chain
					chain.addLink(link)
					alloc.unchainedLinks.Remove(link)
					chain.allowed &= alloc.allowedRegisters(&link.liveRange,
						testClass)
					continue
				}
				chain := newChain(link, testClass)
				alloc.unchainedLinks.Remove(link)
				chain.allowed = alloc.allowedRegisters(&link.liveRange, testClass)
				alloc.addChain(chain)
			}
		}
		alloc.startMerge(testClass)
		// Do only the empty paths, which merge directly connected chains.
		// Those come first, so the searches still in the queue after them
		// have none.
		for !alloc.searchQueue.Empty() {
			search := alloc.searchQueue.Dequeue()
			if !search.cancelled && search.leaves[0].direct {
				alloc.extendSearch(search)
			}
		}
		chains := alloc.sortedChains()
		random.Shuffle(len(chains), func(i, j int) {
			chains[i], chains[j] = chains[j], chains[i]
		})
		for _, chain := range chains {
			available := chain.allowed
			for other := range chain.conflicts {
				if other.Register != nil {
					available = testClass.RemoveRegister(available, other.Register)
				}
			}
			chain.Register = testClass.FirstRegister(available)
		}
		checkAllocation(t, alloc)
		alloc.markInMemory()
		moves, _ := alloc.findMoves(blocks)
		for _, callMoves := range moves {
			count += len(callMoves.Before) + len(callMoves.At)
		}
		for range 5 {
			simulate(t, random, blocks[0], moves, 60)
		}
	}
	if count < 1000 {
		t.Errorf("only %d moves", count)
	}
}

// A value that is moved between calls, and on the edges to and from a
// conditional.
func TestMovePlacement(t *testing.T) {
	setTestRegisters(10)
	x := &cps.VariableT{Name: "x", Id: 1}
	xs := []*cps.VariableT{x}
	blocks := makeTestBlocks([][]int{{1, 2}, {}, {}})
	blocks[0].addTestCall(nil, cps.EarlyRegUse, xs, cps.LateRegUse)
	blocks[0].addTestCall(xs, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[0].addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[1].addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[1].addTestCall(xs, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[2].addTestCall(xs, cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc := newTestAllocator(blocks)
	alloc.makeLinks(blocks)
	for _, chain := range alloc.sortedChains() {
		chain.Register = testClass.Registers[0]
	}
	setRegister := func(link *linkT, i int) RegLocationT {
		if link.chain == nil {
			alloc.addChain(newChain(link, testClass))
			alloc.unchainedLinks.Remove(link)
		}
		link.chain.Register = testClass.Registers[i]
		return RegLocationT{Register: link.chain.Register}
	}
	definition := setRegister(regAlloc(x).definition, 1)
	use := setRegister(regAlloc(x).uses[blocks[0].calls[1].Inputs[0]], 2)
	// The use's anchor ends at the call's early point, so the link after it
	// has to be in the same register.
	end := setRegister(blocks[0].endLinks[x], 2)
	top := setRegister(blocks[1].liveLinks[x].link, 4)
	// Contains no program points, as the use is in the first call.
	setRegister(blocks[2].liveLinks[x].link, 5)
	use1 := setRegister(regAlloc(x).uses[blocks[1].End.Inputs[0]], 6)
	use2 := setRegister(regAlloc(x).uses[blocks[2].End.Inputs[0]], 7)

	alloc.markInMemory()
	moves, _ := alloc.findMoves(blocks)
	tests := []struct {
		call *cps.CallNodeT
		move RegMoveT
	}{
		{blocks[0].calls[1], RegMoveT{definition, use}},
		{blocks[1].Start, RegMoveT{end, top}},
		{blocks[1].End, RegMoveT{top, use1}},
		{blocks[2].Start, RegMoveT{end, use2}},
	}
	for i, test := range tests {
		callMoves := moves[test.call]
		if callMoves == nil || len(callMoves.At) != 0 ||
			!slices.Equal(callMoves.Before, []RegMoveT{test.move}) {
			t.Errorf("wrong moves for test %d", i)
		}
	}
	if len(moves) != len(tests) {
		t.Errorf("moves at %d calls, expected %d", len(moves), len(tests))
	}
}

// A value that is passed around a loop without being used there, and for
// which there is no register, is stored once before the loop and loaded
// after it.  It is bound to 'a' outside the loop and 'q' inside.
func TestSpillAroundLoop(t *testing.T) {
	setTestRegisters(2)
	vars := testVars("a q x y")
	a, q, x, y := vars[0], vars[1], vars[2], vars[3]
	xy := []*cps.VariableT{x, y}
	qs := []*cps.VariableT{q}

	entry := makeRegBlock()
	entry.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{a}, cps.LateRegUse)
	entry.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	entry.addTestCall([]*cps.VariableT{a}, cps.EarlyRegUse, nil, cps.LateRegUse)
	loop := makeRegBlock()
	loop.addTestCall(nil, cps.EarlyRegUse, qs, cps.LateRegUse)
	loop.addTestCall(nil, cps.EarlyRegUse, xy, cps.LateRegUse)
	loop.addTestCall(xy, cps.EarlyRegUse, nil, cps.LateRegUse)
	back := makeRegBlock()
	back.addTestCall(qs, cps.EarlyRegUse, nil, cps.LateRegUse)
	exit := makeRegBlock()
	exit.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	exit.addTestCall(qs, cps.EarlyRegUse, nil, cps.LateRegUse)
	entry.makeTestJump(loop)
	back.makeTestJump(loop)
	loop.AddNext(back)
	loop.AddNext(exit)

	blocks := orderBlocks(entry)
	alloc := allocateTestBlocks(blocks)
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves(blocks)
	if frame.NumSlots != 1 {
		t.Errorf("%d slots, expected 1", frame.NumSlots)
	}
	slot := RegLocationT{}
	store := RegMoveT{RegLocationT{Register: Register(a)}, slot}
	load := RegMoveT{slot,
		RegLocationT{Register: ReferenceRegister(q, exit.End.Inputs[0])}}
	for _, block := range blocks {
		for i, call := range block.calls {
			moves := regMoves[call]
			if moves == nil {
				moves = &RegMovesT{}
			}
			if len(moves.At) != 0 {
				t.Errorf("there should be nothing to do at jumps")
			}
			expected := []RegMoveT{}
			if block == entry && i == 1 {
				expected = append(expected, store)
			} else if block == exit && len(moves.Before) != 0 {
				// It can be loaded at either call.
				expected = append(expected, load)
			}
			if !slices.Equal(moves.Before, expected) {
				t.Errorf("wrong moves %v", moves.Before)
			}
		}
	}
	for range 10 {
		simulate(t, rand.New(rand.NewSource(1)), entry, regMoves, 20)
	}
}

// Around the loop p and q are only ever passed to each other.
func TestUnusedOutputs(t *testing.T) {
	vars := testVars("a p q")
	a, p, q := vars[0], vars[1], vars[2]
	entry := makeRegBlock()
	entry.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{a}, cps.LateRegUse)
	entry.addTestCall([]*cps.VariableT{a, a}, cps.EarlyRegUse, nil, cps.LateRegUse)
	loop := makeRegBlock()
	loop.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{p, q}, cps.LateRegUse)
	loop.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	back := makeRegBlock()
	back.addTestCall([]*cps.VariableT{q, p}, cps.EarlyRegUse, nil, cps.LateRegUse)
	exit := makeRegBlock()
	exit.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	entry.makeTestJump(loop)
	back.makeTestJump(loop)
	loop.AddNext(back)
	loop.AddNext(exit)
	blocks := orderBlocks(entry)
	alloc := newTestAllocator(blocks)
	alloc.makeLinks(blocks)
	if len(alloc.allLinks()) != 1 {
		t.Errorf("only a's definition should have a link")
	}

	// They are needed if either one is used.
	exit.addTestCall([]*cps.VariableT{q}, cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc = newTestAllocator(blocks)
	alloc.makeLinks(blocks)
	for _, vart := range []*cps.VariableT{p, q} {
		if loop.liveLinks[vart] == nil || back.endLinks[vart] == nil {
			t.Errorf("%s should be live", vart.Name)
		}
	}
}

// Link a leads to b and c, b and c to d, and c also to e.  The value is used
// after d and e.
func TestSpillUp(t *testing.T) {
	setTestRegisters(2)
	vart := &cps.VariableT{Name: "v"}
	links := make([]*linkT, 5)
	for i := range links {
		links[i] = &linkT{id: i, variable: vart}
	}
	a, b, c, d, e := links[0], links[1], links[2], links[3], links[4]
	newAnchor := func() *linkT {
		anchor := &linkT{variable: vart, isAnchor: true}
		newChain(anchor, testClass)
		return anchor
	}
	top := newAnchor()
	joinLinks(top, a)
	joinLinks(a, b)
	joinLinks(a, c)
	joinLinks(b, d)
	joinLinks(c, d)
	joinLinks(c, e)
	joinLinks(d, newAnchor())
	joinLinks(e, newAnchor())
	expectSpilled := func(expected ...*linkT) {
		t.Helper()
		for _, link := range links {
			if link.spilled != slices.Contains(expected, link) {
				t.Errorf("link %d: spilled is %v", link.id, link.spilled)
			}
		}
	}
	alloc := &allocatorT{unchainedLinks: util.NewSet(links...)}
	alloc.spill(d)
	expectSpilled(d, b) // c may be used to get to e
	alloc.spill(e)
	expectSpilled(a, b, c, d, e)
	if top.spilled {
		t.Errorf("links in chains should not be spilled")
	}
}

// Parameter x arrives in a fixed register, is passed to a call, and is
// used after it along with the call's result.  Both have to be moved out
// of the fixed registers, and x into one for the call.
func TestFixedRegisters(t *testing.T) {
	setTestRegisters(4)
	vars := testVars("x y")
	x, y := vars[0], vars[1]
	block := makeRegBlock()
	block.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{x}, cps.LateRegUse)
	setTestFixed(block.outputSpecs[0])
	block.addTestCall([]*cps.VariableT{x}, cps.EarlyRegUse, []*cps.VariableT{y},
		cps.LateRegUse)
	setTestFixed(block.inputSpecs[1])
	setTestFixed(block.outputSpecs[1])
	block.End.Primop = testCallPrimopT{}
	block.addTestCall([]*cps.VariableT{x, y}, cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	calls := block.calls
	fixed := RegLocationT{Register: testFixedRegisters[0]}
	xRegister := RegLocationT{Register: ReferenceRegister(x, calls[2].Inputs[0])}
	yRegister := RegLocationT{Register: ReferenceRegister(y, calls[2].Inputs[1])}
	expected := map[*cps.CallNodeT]RegMovesT{
		calls[1]: {Before: []RegMoveT{{fixed, xRegister}},
			At: []RegMoveT{{xRegister, fixed}}},
		calls[2]: {Before: []RegMoveT{{fixed, yRegister}}},
	}
	for _, call := range calls {
		moves := regMoves[call]
		if moves == nil {
			moves = &RegMovesT{}
		}
		if !slices.Equal(moves.Before, expected[call].Before) ||
			!slices.Equal(moves.At, expected[call].At) {

			t.Errorf("wrong moves %v", *moves)
		}
	}
	if frame.NumSlots != 0 {
		t.Errorf("nothing should be spilled")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// A call's result that is only passed to another call is moved directly,
// or through a register, without using memory.
func TestFixedToFixed(t *testing.T) {
	setTestRegisters(4)
	vars := testVars("y")
	block := makeRegBlock()
	block.addTestCall(nil, cps.EarlyRegUse, vars, cps.LateRegUse)
	setTestFixed(block.outputSpecs[0])
	block.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(vars, cps.EarlyRegUse, nil, cps.LateRegUse)
	setTestFixed(block.inputSpecs[2])
	alloc := allocateTestBlocks([]*regBlockT{block})
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	if frame.NumSlots != 0 {
		t.Errorf("y should not be in memory")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// With fixed registers that can be allocated, values passed to and from
// a call are put in them, so there are no moves.
func TestFixedPreference(t *testing.T) {
	setTestRegisters(6)
	useAllocatedFixed(true)
	defer useAllocatedFixed(false)
	vars := testVars("x y z")
	x, y, z := vars[0], vars[1], vars[2]
	block := makeRegBlock()
	block.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{x, y}, cps.LateRegUse)
	block.addTestCall([]*cps.VariableT{y, x}, cps.EarlyRegUse, []*cps.VariableT{z},
		cps.LateRegUse)
	setTestFixed(block.inputSpecs[1])
	setTestFixed(block.outputSpecs[1])
	block.End.Primop = testCallPrimopT{}
	block.addTestCall([]*cps.VariableT{z}, cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, _ := alloc.findMoves([]*regBlockT{block})
	if len(regMoves) != 0 {
		for call, moves := range regMoves {
			t.Errorf("unexpected moves at %v: %v", call, *moves)
		}
	}
	if Register(x) != testFixedRegisters[1] ||
		Register(y) != testFixedRegisters[0] ||
		ReferenceRegister(z, block.End.Inputs[0]) != testFixedRegisters[0] {

		t.Errorf("values are not in their fixed registers")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// Two conflicting chains want the same register.  The one that wants it
// more gets it, even if it is not assigned first.
func TestPreferencePrecedence(t *testing.T) {
	setTestRegisters(4)
	r1 := testClass.Registers[1]
	for _, weights := range [][2]uint64{{1, 2}, {2, 1}} {
		a := newChain(&linkT{}, testClass)
		b := newChain(&linkT{}, testClass)
		a.conflicts.Add(b)
		b.conflicts.Add(a)
		preferences := map[*chainT]map[cps.RegisterT]uint64{
			a: {r1: weights[0]},
			b: {r1: weights[1]},
		}
		all := testClass.NewRegisterSet()
		a.Register = chooseRegister(a, all, preferences)
		b.Register = chooseRegister(b, testClass.RemoveRegister(all, a.Register),
			preferences)
		winner := a
		if weights[0] < weights[1] {
			winner = b
		}
		if winner.Register != r1 || a.Register == b.Register {
			t.Errorf("weights %v: a got %s and b got %s", weights, a.Register,
				b.Register)
		}
	}
}

// r is live throughout a loop and passed in a fixed register after it.
// t is created in the loop and passed in the same register there.  The
// two conflict, and t gets the register because it is in the loop.
func TestPreferenceLoopDepth(t *testing.T) {
	for _, order := range []string{"r t", "t r"} {
		setTestRegisters(4)
		useAllocatedFixed(true)
		vars := testVars(order)
		r, tv := vars[0], vars[1]
		if order == "t r" {
			r, tv = vars[1], vars[0]
		}
		entry := makeRegBlock()
		entry.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{r}, cps.LateRegUse)
		entry.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
		loop := makeRegBlock()
		loop.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
		loop.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{tv}, cps.LateRegUse)
		loop.addTestCall([]*cps.VariableT{tv}, cps.EarlyRegUse, nil, cps.LateRegUse)
		setTestFixed(loop.inputSpecs[2])
		loop.End.Primop = testCallPrimopT{}
		back := makeRegBlock()
		back.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
		exit := makeRegBlock()
		exit.addTestCall([]*cps.VariableT{r}, cps.EarlyRegUse, nil, cps.LateRegUse)
		setTestFixed(exit.inputSpecs[0])
		entry.makeTestJump(loop)
		back.makeTestJump(loop)
		loop.AddNext(back)
		loop.AddNext(exit)
		blocks := orderBlocks(entry)
		alloc := allocateTestBlocks(blocks)
		checkAllocation(t, alloc)
		fixed := testFixedRegisters[0]
		if Register(tv) != fixed || Register(r) == fixed {
			t.Errorf("%s: t is in %s and r in %s", order, Register(tv), Register(r))
		}
		useAllocatedFixed(false)
	}
}

// A call with two inputs that are both used afterwards, and an output.
// With two registers one of the inputs has to be in memory during the
// call.  It used to need three registers.
func TestInputsLiveAfter(t *testing.T) {
	setTestRegisters(2)
	vars := testVars("x y z")
	x, y, z := vars[0], vars[1], vars[2]
	block := makeRegBlock()
	block.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{x, y}, cps.LateRegUse)
	block.addTestCall([]*cps.VariableT{x, y}, cps.EarlyRegUse, []*cps.VariableT{z},
		cps.LateRegUse)
	block.addTestCall([]*cps.VariableT{z, x}, cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall([]*cps.VariableT{y}, cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	if frame.NumSlots == 0 {
		t.Errorf("something should be in memory")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// v's only use is in a fixed register, in a loop, so its links go around
// the loop without reaching an anchor.  It used to be left in memory.
func TestFixedUseInLoop(t *testing.T) {
	setTestRegisters(4)
	v := &cps.VariableT{Name: "v", Id: 1}
	entry := makeRegBlock()
	entry.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{v}, cps.LateRegUse)
	entry.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	loop := makeRegBlock()
	loop.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	loop.addTestCall([]*cps.VariableT{v}, cps.EarlyRegUse, nil, cps.LateRegUse)
	setTestFixed(loop.inputSpecs[1])
	loop.End.Primop = testCallPrimopT{}
	back := makeRegBlock()
	back.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	exit := makeRegBlock()
	exit.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	entry.makeTestJump(loop)
	back.makeTestJump(loop)
	loop.AddNext(back)
	loop.AddNext(exit)
	blocks := orderBlocks(entry)
	alloc := allocateTestBlocks(blocks)
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves(blocks)
	if frame.NumSlots != 0 {
		t.Errorf("v should not be in memory")
	}
	for range 5 {
		simulate(t, rand.New(rand.NewSource(1)), entry, regMoves, 10)
	}
}

// All links, sorted to get deterministic behavior: those in chains, in
// order, followed by the others.
func (alloc *allocatorT) allLinks() []*linkT {
	links := []*linkT{}
	for _, chain := range alloc.sortedChains() {
		links = append(links, chain.links...)
	}
	return append(links, slices.SortedFunc(maps.Keys(alloc.unchainedLinks),
		func(x, y *linkT) int { return x.id - y.id })...)
}

// Fixed registers that break the rules in checkFixedRegisters panic.  Each
// has a fixed register in a call that is neither the first nor the last.
func TestFixedRegisterRules(t *testing.T) {
	tests := []struct {
		name    string
		message string // part of the panic's message
		setup   func(block *regBlockT)
	}{
		{"mixed inputs", "both fixed and non-fixed", func(block *regBlockT) {
			block.inputSpecs[1][0] = &cps.RegUseSpecT{PhaseOffset: cps.EarlyRegUse,
				Class: testClass,
				Fixed: testFixedRegisters[0]}
			block.End.Primop = testCallPrimopT{}
		}},
		{"unclobbered input", "of a fixed input",
			func(block *regBlockT) { setTestFixed(block.inputSpecs[1]) }},
		{"unclobbered output", "of a fixed output",
			func(block *regBlockT) { setTestFixed(block.outputSpecs[1]) }},
		{"early output", "early fixed output", func(block *regBlockT) {
			setTestFixed(block.outputSpecs[1])
			block.outputSpecs[1][0].PhaseOffset = cps.EarlyRegUse
			block.End.Primop = testCallPrimopT{}
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			setTestRegisters(4)
			vars := testVars("x y z")
			x, y, z := vars[0], vars[1], vars[2]
			block := makeRegBlock()
			block.addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{x, y},
				cps.LateRegUse)
			block.addTestCall([]*cps.VariableT{x, y}, cps.EarlyRegUse,
				[]*cps.VariableT{z}, cps.LateRegUse)
			test.setup(block)
			block.addTestCall([]*cps.VariableT{x, y, z}, cps.EarlyRegUse, nil,
				cps.LateRegUse)
			defer func() {
				message, _ := recover().(string)
				if !strings.Contains(message, test.message) {
					t.Errorf("panicked with %q", message)
				}
			}()
			allocateTestBlocks([]*regBlockT{block})
		})
	}
}
