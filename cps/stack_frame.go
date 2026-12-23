// Copyright 2025 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// The goal here is to deallocate stack-allocated objects when on
// procedure returns and loop back edges.  Deallocation is done by
// saving and restoring a stack allocation pointer.
//     frame := pushFrame()
//     ...
//     popFrame(frame)
// pushFrame returns the current stack allocation pointer and popFrame
// sets it.  In order to preserve the ordering of pushes, allocations
// and pops across optimizations the current frame pointer is an
// explicit argument to pushFrame and to all stack allocation
// functions.  Procedures get passed the current frame as an
// additional argument.
//     frameB := pushFrame(frameA)
//     ...
//     x := make(size, frameB)
//     ...
//     popFrame(frameB)
// The frame values need to follow the control flow, which doesn't
// necessarily line up with the lexical scoping, so they are stored in
// cells.  The cells will be elided by the conversion to SSA.

package cps

import (
	"fmt"
	"slices"

	"go/types"
)

func AddStackFrames(proc *CallNodeT, frameType types.Type) {
	blocks := FindBasicBlocks[*frameBlockT](proc, makeFrameBlock)

	loopHeaders := FindLoopBlocks(
		blocks,
		func(block *frameBlockT) []*frameBlockT { return block.next },
		setBlockLoop)

	//	for _, loop := range loopHeaders {
	//		fmt.Printf("loop: %s %d (%s)", loop, loop.loopDepth, loop.loopParent)
	//		for block := range loop.loopBlocks {
	//			fmt.Printf(" %s", block)
	//		}
	//		fmt.Printf("\n")
	//	}

	contVar := proc.Outputs[0]
	frameVar := MakeVariable("frame", frameType)
	frameVar.Binder = proc
	proc.Outputs = append([]*VariableT{contVar, frameVar}, proc.Outputs[1:]...)

	makeCellCall := proc.Next[0]
	procFrameVar := addFramePush(proc, frameVar)
	insertCall(proc.Next[0], "makeCell", procFrameVar)
	blocks[0].frameVar = procFrameVar

	// Add a cell for each loop's saved frame pointer.
	for _, header := range loopHeaders {
		outerFrameVar := procFrameVar
		if header.loopParent != nil {
			outerFrameVar = header.loopParent.frameVar
		}
		header.frameVar = addFramePush(header.start, outerFrameVar)
		insertCall(makeCellCall, "makeCell", header.frameVar)
	}

	for _, block := range blocks {
		addStackFrameRefs(block, procFrameVar)
	}

	for _, block := range blocks {
		block.start.Block = nil
	}

	// fmt.Printf("======== frames ========\n")
	// PpCps(proc)
	// fmt.Printf("====== end frames ======\n")
}

type frameBlockT struct {
	start    *CallNodeT
	end      *CallNodeT
	next     []*frameBlockT
	previous []*frameBlockT

	loopHeader *frameBlockT // nil if not in a loop
	loopDepth  int

	// Only loop headers have these.
	loopParent *frameBlockT // outer loop, if any
	frameVar   *VariableT
}

func makeFrameBlock() *frameBlockT {
	return &frameBlockT{}
}

func (block *frameBlockT) Initialize(start *CallNodeT, end *CallNodeT) {
	block.start = start
	block.end = end
}

func (block *frameBlockT) AddNext(rawNext BasicBlockT) {
	next := rawNext.(*frameBlockT)
	Push(&block.next, next)
	Push(&next.previous, block)
}

func (block *frameBlockT) GetEnd() *CallNodeT {
	return block.end
}

func (block *frameBlockT) String() string {
	return fmt.Sprintf("%s_%d", block.start.Name, block.start.Id)
}

func setBlockLoop(
	block *frameBlockT,
	loopHeader *frameBlockT,
	loopParent *frameBlockT,
	loopDepth int) {

	block.loopHeader = loopHeader
	block.loopParent = loopParent
	block.loopDepth = loopDepth
}

// How primops tell us that they do stack allocation.
type StackAllocator interface {
	IsStackAllocator() bool
}

func IsStackAllocator(rawPrimop PrimopT) bool {
	switch primop := rawPrimop.(type) {
	case StackAllocator:
		return primop.IsStackAllocator()
	default:
		return false
	}
}

func addStackFrameRefs(block *frameBlockT, procFrameVar *VariableT) {
	var frameVar *VariableT
	if block.loopHeader == nil {
		frameVar = procFrameVar
	} else {
		frameVar = block.loopHeader.frameVar
	}
	for call := block.start; call != block.end; call = call.Next[0] {
		for _, node := range call.Inputs {
			if IsProcLambdaNode(node) {
				AddStackFrames(node.(*CallNodeT), CellContentsType(frameVar))
			}
		}
		if IsStackAllocator(call.Primop) {
			addFrameInput(call, frameVar)
		}
	}
	if len(block.end.Next) == 2 {
		for _, next := range block.next {
			if next.loopHeader != block.loopHeader {
				addFramePop(next.start, frameVar)
			}
		}
	} else if len(block.end.Next) == 0 {
		end := block.end
		switch end.Primop.Name() {
		case "return":
			addFramePop(end, procFrameVar)
		case "jump":
			target := block.next[0]
			if target.loopDepth < block.loopDepth || target == block.loopHeader {
				addFramePop(end, jumpFrameVar(block, target))
			}
		default:
			panic("unexpected no-next call " + end.String())
		}
	}
}

func addFramePush(call *CallNodeT, outerFrameVar *VariableT) *VariableT {
	frameType := outerFrameVar.Type
	if IsCellVariable(outerFrameVar) {
		frameType = CellContentsType(outerFrameVar)
		temp := MakeVariable("frame", frameType)
		call = insertCall(call.Next[0], "cellRef", temp, outerFrameVar)
		outerFrameVar = temp
	}
	frameVar := MakeVariable("frame", frameType)
	call = insertCall(call.Next[0], "framePush", frameVar, outerFrameVar)
	cellFrameVar := MakeVariable("frame", types.NewPointer(frameType))
	insertCall(call.Next[0], "cellSet", nil, cellFrameVar, frameVar)
	MarkChanged(call)
	return cellFrameVar
}

func jumpFrameVar(from *frameBlockT, to *frameBlockT) *VariableT {
	// fmt.Printf("jump from %s(%d) to %s(%d)\n", from, from.loopDepth, to, to.loopDepth)
	delta := from.loopDepth - to.loopDepth
	for ; 0 < delta; delta-- {
		from = from.loopHeader.loopParent
	}
	return from.loopHeader.frameVar
}

func addFramePop(call *CallNodeT, frameVar *VariableT) {
	parent := call.Parent()
	temp := MakeVariable("frame", CellContentsType(frameVar))
	insertCall(call, "cellRef", temp, frameVar)
	insertCall(call, "framePop", nil, temp)
	MarkChanged(parent)
}

// A procedure call gets the frame variable as its first argument, to
// line up with the procedure's frame argument.  For everything else
// it is put at the end.

func addFrameInput(call *CallNodeT, frameVar *VariableT) {
	temp := MakeVariable("v", CellContentsType(frameVar))
	insertCall(call, "cellRef", temp, frameVar)
	inputs := call.Inputs
	index := len(inputs)
	if call.IsProcCall() {
		index = call.ArgumentStart()
		call.Inputs = slices.Concat(inputs[:index], []NodeT{nil}, inputs[index:])
		for i, input := range call.Inputs[index+1:] {
			input.SetIndex(index + 1 + i)
		}
	} else {
		call.Inputs = append(inputs, nil)
	}
	AttachInput(call, index, MakeReferenceNode(temp))
}

// Add a call ahead of 'next' that calls 'primop' on 'args' and has
// 'result' as an output, if non-nil.

func insertCall(next *CallNodeT,
	primop string,
	result *VariableT,
	args ...*VariableT) *CallNodeT {

	var results []*VariableT
	if result != nil {
		results = []*VariableT{result}
	}
	argNodes := make([]NodeT, len(args))
	for i, arg := range args {
		argNodes[i] = MakeReferenceNode(arg)
	}
	call := MakeCall(LookupPrimop(primop), results, argNodes...)
	parent := next.Parent()
	index := next.Index()
	DetachNext(next)
	AttachNext(parent, call, index)
	AttachNext(call, next)
	return call
}
