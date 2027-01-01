// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"go/token"
	"go/types"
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
//   - It must not undo any other transformation, as simplification
//     would then not terminate.
//   - If it makes no changes it must simplify the call's next calls
//     and those of its inputs that are lambdas, as DefaultSimplify(call)
//     does.
// Primops that do not have any specific optimizations need not
// implement this; DefaultSimplify is used for them.  How the
// simplifier works is described at the top of simplify/simplify.go.

type SimplifierT interface {
	Simplify(call *CallNodeT)
}

// The kinds of side effect that a call can have, as a set of bits.
type EffectsT uint8

const (
	// The call changes memory or other state, as a store, a procedure
	// call, or printing does.
	WritesState EffectsT = 1 << iota
	// The call's outputs depend on memory or other state, as a load's
	// does.
	ReadsState
	// The call may trap, as a division by a value that may be zero does.
	MayTrap
	// The call allocates a new object, so that two calls give different
	// objects.
	Allocates
)

// Primops whose calls can have side effects must implement this.
// SideEffects returns the kinds of side effect that 'call' can have,
// or zero if it has none.
type SideAffectorT interface {
	SideEffects(call *CallNodeT) EffectsT
}

// The kinds of side effect that 'node' can have (see SideAffectorT).
func (node *CallNodeT) SideEffects() EffectsT {
	primop, okay := node.Primop.(SideAffectorT)
	if okay {
		return primop.SideEffects(node)
	} else {
		return 0
	}
}

// Whether 'node' must be kept even if its outputs are not used: it
// changes state or may trap.
func (node *CallNodeT) MustBeKept() bool {
	return node.SideEffects()&(WritesState|MayTrap) != 0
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

// Primops whose calls compute a value by integer arithmetic on their
// inputs implement this, for passes such as the strength reduction of
// induction variables (see loop/induction.go).  Expression returns how call
// computes its one output from its two inputs, x and y, or NoExpression
// if it doesn't compute it by such arithmetic, as when the call can trap
// or its result wraps at fewer than 64 bits.  The int64 is the constant
// k of ScaledAddExpression and is otherwise unused.  For example, the
// address of the element at index y in an array of 8-byte elements at x
// is ScaledAddExpression with k = 8.
type ExpressionPrimopT interface {
	Expression(call *CallNodeT) (ExpressionT, int64)
}

type ExpressionT int

const (
	NoExpression        ExpressionT = iota
	AddExpression                   // x + y
	SubtractExpression              // x - y
	TimesExpression                 // x * y
	ShiftLeftExpression             // x << y
	ScaledAddExpression             // x + y*k
)

// The expression for 'call', or NoExpression if there is none (see
// ExpressionPrimopT).
func CallExpression(call *CallNodeT) (ExpressionT, int64) {
	primop, isExpression := call.Primop.(ExpressionPrimopT)
	if !isExpression || len(call.Outputs) != 1 || len(call.Inputs) != 2 {
		return NoExpression, 0
	}
	return primop.Expression(call)
}

// Primops whose calls are conditionals that compare two integers or
// pointers implement this, for passes such as linear-function test
// replacement (see loop/test_replacement.go).  Comparison returns token.LSS if
// call tests whether input 0 is less than input 1, token.EQL if it tests
// whether they are equal, or token.ILLEGAL if it does neither, as for a
// comparison of strings.  The primop must choose how to compare from the
// types of the inputs, so that a call whose inputs are replaced by
// values of another type, such as pointers in place of signed integers,
// compares them correctly.
type ComparisonPrimopT interface {
	Comparison(call *CallNodeT) token.Token
}

// The comparison that 'call' does, or token.ILLEGAL if it does none
// (see ComparisonPrimopT).
func CallComparison(call *CallNodeT) token.Token {
	primop, isComparison := call.Primop.(ComparisonPrimopT)
	if !isComparison || len(call.Inputs) != 2 {
		return token.ILLEGAL
	}
	return primop.Comparison(call)
}

// What a value in a loop will be once the loop is vectorized, which means
// that each trip through it does what several did before.  Each of those trips
// has its own lane in the vector registers.
type VectorStatusT struct {
	Kind VectorKindT
	Step int64 // only for SteppedValue and NextValue
	// Only for TotalValue.  The parameter of the loop's lambda that has the
	// total at the start of each trip.
	Total *VariableT
}

type VectorKindT int

const (
	// The loop can't be vectorized if this value is used.
	UnknownValue VectorKindT = iota
	// The value is the same in every lane, and is left as it is.
	UniformValue
	// The value goes up by Step from each lane to the next.  It is left as it
	// is, which makes it the value for the first lane.
	SteppedValue
	// What a SteppedValue will be on the next trip.  This isn't Step more than
	// it is now, as it was in the original loop, but that times the number of
	// lanes that are used.
	NextValue
	// The value is a vector, with a separate value in each lane.
	VectorValue
	// The value is a vector that has part of a running total in each lane.  The
	// parts are added together after the loop, which gives the same total as
	// adding everything in order would.  As no lane has what the total would
	// have been in the original loop, all that can be done with it in the loop is
	// to add to it.
	TotalValue
)

// Primops with calls that a vector primop can do for several trips through a
// loop at once implement this, for the vectorizer (see loop/vectorize.go).
// 'inputs' has the status of each of the call's inputs.  VectorCall returns
// nil if there is no vector primop for the call with those.
type VectorizablePrimopT interface {
	VectorCall(call *CallNodeT, inputs []VectorStatusT) *VectorCallT
}

// How to do a call for several trips at once.  The vector call has the same
// inputs as the original with one more at the end, which is the number of
// lanes to use.  Those that are UniformValues are still scalars.  Its output,
// if it has one, is a VectorValue or, if it adds to a total, a TotalValue.
type VectorCallT struct {
	Primop     PrimopT
	OutputType types.Type // nil if there is no output
	// The index of the input that is the address of the first element, for
	// a load or a store, or -1.  The other elements follow that one, so the
	// input must be a SteppedValue whose Step is the size of an element.
	AddressIndex int
	// The index of the input that is a TotalValue that the call adds to, or -1.
	// This is the vector call's first input.
	TotalIndex int
	Lanes      int // the largest number of lanes that there can be
}

// How to do 'call' for several trips at once, or nil if it can't be (see
// VectorizablePrimopT).
func VectorCall(call *CallNodeT, inputs []VectorStatusT) *VectorCallT {
	primop, isVectorizable := call.Primop.(VectorizablePrimopT)
	if !isVectorizable {
		return nil
	}
	return primop.VectorCall(call, inputs)
}

// A back end's vector types implement this.  Loop-invariant code motion doesn't
// move calls that produce values of these types.  A moved call's output is live
// throughout the loop, and vectors can't be spilled, so moving one is only safe
// if nothing in the loop, or between the moved call and the loop, changes the
// vector registers, and if there are enough of them.  None of that is checked.
type StaysInLoopTypeT interface {
	StaysInLoop()
}

var PrimopTable = map[string]PrimopT{}

func LookupPrimop(name string) PrimopT {
	primop := PrimopTable[name]
	if primop == nil {
		panic(fmt.Sprintf("no primop named '%s'", name))
	}
	return primop
}

// Primops that call a procedure, such as procCall, implement this.  The
// procedure is input CalledArg(), and the arguments start at input
// ArgumentStart(); any inputs between are compile-time only.  The
// continuation is output 0 of the called procedure, so argument
// ArgumentStart()+i is its output i+1.  InlineProcedureCall makes any
// changes the call needs and then calls TurnCallIntoLet.
type ProcCallPrimopT interface {
	CalledArg(call *CallNodeT) int
	ArgumentStart() int
	InlineProcedureCall(call *CallNodeT, proc *CallNodeT)
}

// Whether 'node' calls a procedure (see ProcCallPrimopT).
func (node *CallNodeT) IsProcCall() bool {
	_, okay := node.Primop.(ProcCallPrimopT)
	return okay
}

// The primop of 'node', which calls a procedure.
func procCallPrimop(node *CallNodeT) ProcCallPrimopT {
	primop, okay := node.Primop.(ProcCallPrimopT)
	if !okay {
		panic("not a procedure call: " + CallString(node))
	}
	return primop
}

// The index of the input of 'node', which calls a procedure, that is the
// called procedure.
func (node *CallNodeT) CalledArg() int {
	return procCallPrimop(node).CalledArg(node)
}

// The index of the first argument of 'node', which calls a procedure.
func (node *CallNodeT) ArgumentStart() int {
	return procCallPrimop(node).ArgumentStart()
}

// Inlines 'proc' as the procedure called by 'call'.
func InlineProcedureCall(call *CallNodeT, proc *CallNodeT) {
	procCallPrimop(call).InlineProcedureCall(call, proc)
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

// A set of registers.
type RegisterClassT struct {
	Name string
	// These are initialized by SetRegisters.
	Registers     []RegisterT // only those registers that can be allocated
	RegisterIndex map[RegisterT]int
}

func (class *RegisterClassT) SetRegisters(
	allRegisters []RegisterT,
	usableMask uint64,
) {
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

// Primops whose instructions change the register that has one of a call's
// inputs, leaving their output there, implement this.  The input has to be
// copied first if its value is used again or if the output is in some other
// register, so the allocator puts the two in the same register if it can.
type UpdatesInputT interface {
	// The index of the input that is changed into the call's only output.
	UpdatedInput(call *CallNodeT) int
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
