// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"math/bits"
)

// Primitive operations.

// Every call has a primitive operation that defines what the call does.

type PrimopT interface {
	Name() string
	// The return values are the inputs' and outputs' register usages.
	RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT)
}

// The simplify method optimizes the call based on its arguments,
// constant folding, for example, or how its output is or is not
// used.  The method must obey the following constraints:
//   - It must not examine or change anything higher in the code,
//     for example at the sources of its inputs.
//   - MarkChanged must be called on any call that is modified,
//     either this call itself or any calls below it.
//   - If it makes no changes it must call SimplifyNext(call).
// Primops that do not have any specific optimizations should have
// a simplifier that just calls DefaultSimplify(call).

type SimplifierT interface {
	Simplify(call *CallNodeT)
}

// Primops that cause any state change must implement this and
// return true.
type SideAffectorT interface {
	SideEffects() bool
}

func (node *CallNodeT) HasSideEffects() bool {
	primop, okay := node.Primop.(SideAffectorT)
	if okay {
		return primop.SideEffects()
	} else {
		return false
	}
}

// ToCps is implemented by 'macro' primops that handle their own
// expansion into CPS nodes.  The primop that constructs the call
// does need to be included in the construction.
//   args
//      The inputs to the call.  Any of these that are not included in
//      the constructed CPS must be passed to Erase.
//   resultVars
//      The outputs for the call.  These must become outputs to some call.
//   calls
//      Calls must be constructed using this.  The available
//      methods are defined in node_util.go.

type CompilatorT interface {
	ToCps(args []NodeT, resultVars []*VariableT, calls *CallsT)
}

var PrimopTable = map[string]PrimopT{}

func LookupPrimop(name string) PrimopT {
	primop := PrimopTable[name]
	if primop == nil {
		panic(fmt.Sprintf("no primop named '%s'", name))
	}
	return primop
}

// Primops that call a procedure implement this.
type CallsProcPrimopT interface {
	CalledProc(*CallNodeT) *CallNodeT // Proc being called.
}

//----------------------------------------------------------------
// How primops use registers.

const (
	EarlyRegUse = -1
	LateRegUse  = 0
)

// How a primop uses a register for one of a call's inputs or outputs.
type RegUseSpecT struct {
	PhaseOffset int // EarlyRegUse or LateRegUse
	Class       *RegisterClassT
	// If non-nil the value has to be in this register, which is not one
	// that the allocator assigns.  The value is moved there, or from there,
	// as part of the call.  Used for passing arguments and return values.
	Fixed RegisterT
}

// For values passed by jumps, which only need to be in some register, as
// they just pass values along.  The generic primops in base_primop.go also use
// it for JumpLambda outputs and procedure arguments, which back ends
// replace with their own register usage.
var jumpRegisterClass = &RegisterClassT{Name: "jump", Registers: nil}
var JumpRegUseSpec = &RegUseSpecT{Class: jumpRegisterClass, PhaseOffset: EarlyRegUse}

// A set of registers.
type RegisterClassT struct {
	Name string
	// These are initialized by SetRegisters.
	Registers     []RegisterT // only those registers that can be allocated
	RegisterIndex map[RegisterT]int
}

func (class *RegisterClassT) SetRegisters(allRegisters []RegisterT, usableMask uint64) {
	registerIndex := map[RegisterT]int{}
	usable := []RegisterT{}
	for i, reg := range allRegisters {
		reg.SetClass(class)
		if (usableMask>>i)&1 == 1 {
			registerIndex[reg] = len(usable)
			usable = append(usable, reg)
		}
	}
	class.Registers = usable
	class.RegisterIndex = registerIndex
}

// Use masks for register sets, as is traditional.
type RegisterSetT uint64

func (set RegisterSetT) Size() int {
	return bits.OnesCount64(uint64(set))
}

// Primops whose calls change the values of some registers, other than
// those for their outputs, implement this.  Values that are live across
// such a call cannot be in those registers.
type ClobbersRegistersT interface {
	ClobberedRegisters(call *CallNodeT) []RegisterT
}

// All of the class's registers.
func (class *RegisterClassT) NewRegisterSet() RegisterSetT {
	return RegisterSetT((uint64(1) << len(class.Registers)) - 1)
}

func (class *RegisterClassT) RemoveRegister(
	set RegisterSetT,
	reg RegisterT,
) RegisterSetT {
	return set & ^(1 << class.RegisterIndex[reg])
}

// Return the lowest-numbered register in the set.
func (class *RegisterClassT) FirstRegister(set RegisterSetT) RegisterT {
	mask := uint64(set)
	if mask == 0 {
		panic("no register available")
	}
	index := bits.TrailingZeros64(mask)
	reg := class.Registers[index]
	if reg == nil {
		panic(fmt.Sprintf("no register %d in class %s", index, class.Name))
	}
	return reg
}

//----------------------------------------------------------------

type RegisterT interface {
	SetClass(*RegisterClassT) // for initialization
	Class() *RegisterClassT
	String() string
	Number() int
}
