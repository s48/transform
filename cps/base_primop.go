// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Generic primops, which a back end embeds in its own primops, adding
// how they use registers and the code that they generate.

package cps

import (
	"fmt"
	"slices"
	"strconv"

	"go/constant"
	"go/token"
)

func init() { fmt.Scanf("") } // appease the import gods

// We just have one register class.

type registerT struct {
	class  *RegisterClassT
	name   string
	number int
}

func (reg *registerT) SetClass(class *RegisterClassT) { reg.class = class }
func (reg *registerT) Class() *RegisterClassT         { return reg.class }
func (reg *registerT) String() string                 { return reg.name }
func (reg *registerT) Number() int                    { return reg.number }

const (
	numRegs     = 7
	allRegsMask = (1 << numRegs) - 1
)

var GeneralRegister = &RegisterClassT{Name: "r"}

var procOutputSpecs = make([]*RegUseSpecT, numRegs+1)
var inputSpec = &RegUseSpecT{PhaseOffset: EarlyRegUse, Class: GeneralRegister}
var outputSpec = &RegUseSpecT{Class: GeneralRegister}

func init() {
	registers := make([]RegisterT, numRegs)
	for i := range numRegs {
		registers[i] = &registerT{GeneralRegister, "r" + strconv.Itoa(i), i}
		procOutputSpecs[i] = &RegUseSpecT{Class: GeneralRegister}
	}
	GeneralRegister.SetRegisters(registers, allRegsMask)
}

func registerUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsageSpec(call, inputSpec, outputSpec)
}

// Use 'inputSpec' for all inputs and 'outputSpec' for all outputs.

func registerUsageSpec(call *CallNodeT,
	inputSpec *RegUseSpecT,
	outputSpec *RegUseSpecT) ([]*RegUseSpecT, []*RegUseSpecT) {

	inputs := make([]*RegUseSpecT, len(call.Inputs))
	for i, input := range call.Inputs {
		if IsReferenceNode(input) { // Don't require registers for literals
			inputs[i] = inputSpec
		}
	}
	outputs := make([]*RegUseSpecT, len(call.Outputs))
	for i := range call.Outputs {
		outputs[i] = outputSpec
	}
	return inputs, outputs
}

//----------------------------------------------------------------
// The simplifiers here are the ones used.  The register usage is a
// placeholder, in the one register class above, which a back end
// replaces (see regBlockT.Initialize in regs).

// No macros...

type ProcLambdaPrimopT struct{}

func (primop *ProcLambdaPrimopT) Name() string             { return "procLambda" }
func (primop *ProcLambdaPrimopT) SideEffects() bool        { return false }
func (primop *ProcLambdaPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *ProcLambdaPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	if call.parent == nil {
		return nil, procOutputSpecs[:len(call.Outputs)]
	} else {
		return registerUsageSpec(call, nil, JumpRegUseSpec)
	}
}

type JumpLambdaPrimopT struct {
}

func (primop *JumpLambdaPrimopT) Name() string             { return "jumpLambda" }
func (primop *JumpLambdaPrimopT) SideEffects() bool        { return false }
func (primop *JumpLambdaPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *JumpLambdaPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsageSpec(call, nil, JumpRegUseSpec)
}

type LetPrimopT struct{}

func (primop *LetPrimopT) Name() string             { return "let" }
func (primop *LetPrimopT) SideEffects() bool        { return false }
func (primop *LetPrimopT) Simplify(call *CallNodeT) { SimplifyLet(call) }
func (primop *LetPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return nil, nil
}

type MakeCellPrimopT struct{}

func (primop *MakeCellPrimopT) Name() string             { return "makeCell" }
func (primop *MakeCellPrimopT) SideEffects() bool        { return false }
func (primop *MakeCellPrimopT) Simplify(call *CallNodeT) { SimplifyMakeCell(call) }
func (primop *MakeCellPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("Generating code for " + primop.Name())
}

type CellRefPrimopT struct{}

func (primop *CellRefPrimopT) Name() string             { return "cellRef" }
func (primop *CellRefPrimopT) SideEffects() bool        { return true }
func (primop *CellRefPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *CellRefPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("Generating code for " + primop.Name())
}

type CellSetPrimopT struct{}

func (primop *CellSetPrimopT) Name() string             { return "cellSet" }
func (primop *CellSetPrimopT) SideEffects() bool        { return true }
func (primop *CellSetPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *CellSetPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("Generating code for " + primop.Name())
}

type PointerSetPrimopT struct{}

func (primop *PointerSetPrimopT) Name() string             { return "pointerSet" }
func (primop *PointerSetPrimopT) SideEffects() bool        { return true }
func (primop *PointerSetPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *PointerSetPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return nil, nil
}

type LetrecPrimopT struct{}

func (primop *LetrecPrimopT) Name() string             { return "letrec" }
func (primop *LetrecPrimopT) SideEffects() bool        { return false }
func (primop *LetrecPrimopT) Simplify(call *CallNodeT) { SimplifyLetrec(call) }
func (primop *LetrecPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return nil, nil
}

type JumpPrimopT struct{}

func (primop *JumpPrimopT) Name() string             { return "jump" }
func (primop *JumpPrimopT) SideEffects() bool        { return false }
func (primop *JumpPrimopT) Simplify(call *CallNodeT) { SimplifyJump(call) }
func (primop *JumpPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	// The arguments are in registers, including literals, which get
	// loadReg calls of their own.  The jump target does not need one.
	inputs, outputs := registerUsageSpec(call, nil, nil)
	for i := 1; i < len(inputs); i++ {
		inputs[i] = JumpRegUseSpec
	}
	return inputs, outputs
}

type ProcCallPrimopT struct{}

func (primop *ProcCallPrimopT) Name() string             { return "procCall" }
func (primop *ProcCallPrimopT) SideEffects() bool        { return true }
func (primop *ProcCallPrimopT) Simplify(call *CallNodeT) { SimplifyProcCall(call) }
func (primop *ProcCallPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsageSpec(call, JumpRegUseSpec, outputSpec)
}
func (primop *ProcCallPrimopT) CalledProc(call *CallNodeT) *CallNodeT {
	return CalledLambda(call)
}

type ReturnPrimopT struct{}

func (primop *ReturnPrimopT) Name() string             { return "return" }
func (primop *ReturnPrimopT) SideEffects() bool        { return false }
func (primop *ReturnPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *ReturnPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	inputs := make([]*RegUseSpecT, len(call.Inputs))
	for i := range len(call.Inputs) - 1 {
		inputs[i+1] = inputSpec
	}
	return inputs, nil
}

// Load a register with an immediage value.
type LoadRegPrimopT struct{}

func (primop *LoadRegPrimopT) Name() string             { return "loadReg" }
func (primop *LoadRegPrimopT) SideEffects() bool        { return false }
func (primop *LoadRegPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *LoadRegPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return nil, nil
}

type IfPrimopT struct{}

func (primop *IfPrimopT) Name() string             { return "if" }
func (primop *IfPrimopT) SideEffects() bool        { return false }
func (primop *IfPrimopT) Simplify(call *CallNodeT) { simplifyIf(call) }
func (primop *IfPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("Generating code for " + primop.Name())
}

func simplifyIf(call *CallNodeT) {
	x := call.Inputs[0]
	if IsLiteralNode(x) {
		value := x.(*LiteralNodeT).Constant()
		if value.Kind() == constant.Bool {
			nextIndex := 1
			if constant.BoolVal(value) {
				nextIndex = 0
			}
			ReplaceNext(call, DetachNext(call.Next[nextIndex]))
			return
		}
	}
	DefaultSimplify(call)
}

type IfLtPrimopT struct{}

func (primop *IfLtPrimopT) Name() string      { return "if<" }
func (primop *IfLtPrimopT) SideEffects() bool { return false }
func (primop *IfLtPrimopT) Simplify(call *CallNodeT) {
	simplifyCond(call, token.LSS)
}

func (primop *IfLtPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsage(call)
}

type IfEqPrimopT struct{}

func (primop *IfEqPrimopT) Name() string      { return "if=" }
func (primop *IfEqPrimopT) SideEffects() bool { return false }
func (primop *IfEqPrimopT) Simplify(call *CallNodeT) {
	simplifyCond(call, token.EQL)
}
func (primop *IfEqPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsage(call)
}

func simplifyCond(call *CallNodeT, tok token.Token) {
	x := call.Inputs[0]
	y := call.Inputs[1]
	if IsLiteralNode(x) && IsLiteralNode(y) {
		nextIndex := 1
		if constant.Compare(x.(*LiteralNodeT).Constant(),
			tok,
			y.(*LiteralNodeT).Constant()) {

			nextIndex = 0
		}
		ReplaceNext(call, DetachNext(call.Next[nextIndex]))
	} else {
		DefaultSimplify(call)
	}
}

var goOpToken = map[string]token.Token{"+": token.ADD,
	"-":  token.SUB,
	"*":  token.MUL,
	"/":  token.QUO_ASSIGN, // constant.BinaryOp(QUO) gives a rational; QUO_ASSIGN truncates to an integer
	"%":  token.REM,
	"&":  token.AND,
	"|":  token.OR,
	"^":  token.XOR,
	"&^": token.AND_NOT,
}

// Operators whose operands can be swapped.
var commutativeOps = map[string]bool{"+": true, "*": true, "&": true, "|": true, "^": true}

func SimplifyArithBinop(call *CallNodeT) {
	x := call.Inputs[0]
	y := call.Inputs[1]
	name := call.Primop.Name()
	CheckDivisor(call)
	if IsLiteralNode(x) {
		if IsLiteralNode(y) {
			xLit := x.(*LiteralNodeT)
			xLit.Value = constant.BinaryOp(xLit.Constant(),
				goOpToken[name],
				y.(*LiteralNodeT).Constant())
			WrapIntLiteral(xLit)
			DetachInput(y)
			RemoveNullInputs(call, 1)
			call.Primop = LookupPrimop("let")
			MarkChanged(call)
			return
		} else if !IsLiteralNode(y) && commutativeOps[name] {
			// If only one literal put it second.  This makes code
			// generation easier and will help with simplifying
			// expressions like '(x + 3) + 4'.
			temp := DetachInput(x)
			AttachInput(call, 0, DetachInput(y))
			AttachInput(call, 1, temp)
			MarkChanged(call)
			return
		}
	}
	DefaultSimplify(call)
}

type CompPrimopT struct {
	MyName     string
	CondPrimop string
	CondNegate bool
}

func (primop *CompPrimopT) Name() string      { return primop.MyName }
func (primop *CompPrimopT) SideEffects() bool { return false }
func (primop *CompPrimopT) Simplify(call *CallNodeT) {
	SimplifyBooleanOp(call, primop.CondPrimop, primop.CondNegate)
}
func (primop *CompPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("Generating code for " + primop.Name())
}

type LenPrimopT struct{}

func (primop *LenPrimopT) Name() string             { return "len" }
func (primop *LenPrimopT) SideEffects() bool        { return false }
func (primop *LenPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *LenPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsage(call)
}

type SliceIndexPrimopT struct{}

func (primop *SliceIndexPrimopT) Name() string             { return "sliceIndex" }
func (primop *SliceIndexPrimopT) SideEffects() bool        { return false }
func (primop *SliceIndexPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *SliceIndexPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsage(call)
}

type PointerRefPrimopT struct{}

func (primop *PointerRefPrimopT) Name() string             { return "pointerRef" }
func (primop *PointerRefPrimopT) SideEffects() bool        { return false }
func (primop *PointerRefPrimopT) Simplify(call *CallNodeT) { DefaultSimplify(call) }
func (primop *PointerRefPrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	return registerUsage(call)
}

// methodValue(m, x) is the method value x.m, a procedure that calls the
// method 'm' with 'x' as its receiver.  'x' has already been adjusted
// to the method's receiver type.  A call to the method value is a call
// to 'm' with 'x' as its first argument, which the simplifier makes it,
// so that the method can be inlined.  If the method value is still
// used as a value after that, the back end makes it a closure that
// holds the receiver.  The method has no closure parameter, as calls
// through the closure enter it at an entry point that replaces the
// closure with the receiver.
type MethodValuePrimopT struct{}

func (primop *MethodValuePrimopT) Name() string      { return "methodValue" }
func (primop *MethodValuePrimopT) SideEffects() bool { return false }

// The rest of the tree is simplified first, so that the calls changed
// here have been simplified, as ReplaceInput marks them as changed.
func (primop *MethodValuePrimopT) Simplify(call *CallNodeT) {
	simplifyInputs(call)
	SimplifyNext(call)
	for _, ref := range slices.Clone(call.Outputs[0].Refs) {
		caller := ref.Parent()
		if caller.Primop.Name() == "procCall" && ref.Index() == 0 {
			InsertInput(caller, 1, CopyNodeTree(call.Inputs[1]))
			ReplaceInput(ref, CopyNodeTree(call.Inputs[0]))
		}
	}
}

// The back end provides the register usage.
func (primop *MethodValuePrimopT) RegisterUsage(call *CallNodeT) ([]*RegUseSpecT, []*RegUseSpecT) {
	panic("methodValue has no register usage in the CPS package")
}
