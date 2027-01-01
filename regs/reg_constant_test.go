// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package regs

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/s48/transform/cps"
)

// Constant c is bound first and used last.  In between there are two
// other variables, which need two registers.
func constantTestBlock() (*regBlockT, *cps.VariableT) {
	vars := testVars("c x y")
	xy := vars[1:]
	block := makeRegBlock()
	block.addTestConstant(vars[0])
	block.addTestCall(nil, cps.EarlyRegUse, xy, cps.LateRegUse)
	block.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(xy, cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(vars[:1], cps.EarlyRegUse, nil, cps.LateRegUse)
	return block, vars[0]
}

func TestConstantInRegister(t *testing.T) {
	setTestRegisters(3)
	block, c := constantTestBlock()
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	// It is loaded right after where it is bound, and stays in a register.
	use := ReferenceRegister(c, block.End.Inputs[0])
	expected := []RegMoveT{{RegLocationT{Constant: regAlloc(c).constant},
		RegLocationT{Register: use}}}
	moves := regMoves[block.calls[1]]
	if len(regMoves) != 1 || moves == nil || !slices.Equal(moves.Before, expected) ||
		frame.NumSlots != 0 {
		t.Errorf("wrong moves")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// Without a register for it the constant is loaded just where it is used.
func TestConstantLoaded(t *testing.T) {
	setTestRegisters(2)
	block, c := constantTestBlock()
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	if Register(c) != nil {
		t.Errorf("constant should not be loaded where it is bound")
	}
	use := ReferenceRegister(c, block.End.Inputs[0])
	expected := []RegMoveT{{RegLocationT{Constant: regAlloc(c).constant},
		RegLocationT{Register: use}}}
	moves := regMoves[block.End]
	if frame.NumSlots != 0 || len(regMoves) != 1 || moves == nil ||
		!slices.Equal(moves.Before, expected) {
		t.Errorf("wrong moves")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}

// Output p's value only comes from constants.
func TestConstantArguments(t *testing.T) {
	setTestRegisters(3)
	vars := testVars("c d p x")
	c, d, p, x := vars[0], vars[1], vars[2], vars[3]
	blocks := []*regBlockT{makeRegBlock(), makeRegBlock(), makeRegBlock(),
		makeRegBlock()}
	blocks[0].addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{x}, cps.LateRegUse)
	blocks[1].addTestConstant(c)
	blocks[1].addTestCall([]*cps.VariableT{c}, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[2].addTestConstant(d)
	blocks[2].addTestCall([]*cps.VariableT{d}, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[3].addTestCall(nil, cps.EarlyRegUse, []*cps.VariableT{p}, cps.LateRegUse)
	blocks[3].addTestCall([]*cps.VariableT{x}, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[3].addTestCall([]*cps.VariableT{p}, cps.EarlyRegUse, nil, cps.LateRegUse)
	blocks[0].AddNext(blocks[1])
	blocks[0].AddNext(blocks[2])
	blocks[1].makeTestJump(blocks[3])
	blocks[2].makeTestJump(blocks[3])
	alloc := allocateTestBlocks(blocks)
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves(blocks)
	// The constants are loaded directly into p's register at the jumps.
	pRegister := RegLocationT{Register: ReferenceRegister(p,
		blocks[3].End.Inputs[0])}
	for i, constant := range []*cps.VariableT{c, d} {
		jump := blocks[i+1].End
		expected := []RegMoveT{{RegLocationT{Constant: regAlloc(constant).constant},
			pRegister}}
		moves := regMoves[jump]
		// Either before the jump or as part of it.
		if moves == nil ||
			!slices.Equal(slices.Concat(moves.Before, moves.At), expected) {

			t.Errorf("wrong moves for %s", constant.Name)
		}
	}
	if len(regMoves) != 2 || frame.NumSlots != 0 {
		t.Errorf("wrong moves")
	}
	random := rand.New(rand.NewSource(1))
	for range 10 {
		simulate(t, random, blocks[0], regMoves, 10)
	}
}

// There is a register for only one of v and c while x is live.  c's path
// is shorter, but v gets the register because c is a constant.
func TestConstantPriority(t *testing.T) {
	setTestRegisters(2)
	vars := testVars("v c x")
	block := makeRegBlock()
	block.addTestCall(nil, cps.EarlyRegUse, vars[:1], cps.LateRegUse)
	block.addTestConstant(vars[1])
	block.addTestCall(nil, cps.EarlyRegUse, vars[2:], cps.LateRegUse)
	block.addTestCall(nil, cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(vars[2:], cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(vars[1:2], cps.EarlyRegUse, nil, cps.LateRegUse)
	block.addTestCall(vars[:1], cps.EarlyRegUse, nil, cps.LateRegUse)
	alloc := allocateTestBlocks([]*regBlockT{block})
	checkAllocation(t, alloc)
	regMoves, frame := alloc.findMoves([]*regBlockT{block})
	if frame.NumSlots != 0 {
		t.Errorf("v should not be spilled")
	}
	simulate(t, rand.New(rand.NewSource(1)), block, regMoves, 1)
}
