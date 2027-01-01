// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Finding the pointers whose data is only read.
//
// A pointer's data is only read if nothing that is done with the pointer,
// or with a pointer made from it, can write the data or put the pointer
// where it might be used later.  The back end uses this to find package
// variables whose values never change.
//
// This follows a pointer from the variable that it is bound to, forward
// through that variable's references:
//   - to a pointer into its data, such as to an array's element
//   - to the parameter of a jump lambda or of a package procedure that it
//     is passed to
// Any other use must be by a primop that says that it doesn't keep the
// pointer (see InputKeptT) or write through it (see InputWrittenT), or
// else the data might be written.  Aliases need no more than this, as
// every pointer to the data is made from the ones that are followed.

package cps

import (
	"github.com/s48/transform/util"
)

// Implemented by the primops that write memory, but only through some of
// their inputs.  InputWritten returns whether 'call' may write the data
// that its i'th input points to.  A call that has the WritesState side
// effect and whose primop doesn't implement this may write through any of
// its inputs.
type InputWrittenT interface {
	InputWritten(call *CallNodeT, i int) bool
}

// Implemented by primops that take aggregates as inputs.  InputKept
// returns true if 'call' keeps or returns a pointer to, or into, its i'th
// input, and false if it uses the input only while it runs.
type InputKeptT interface {
	InputKept(call *CallNodeT, i int) bool
}

// Implemented by primops that make pointers into aggregates, such as to an
// array's element.  PointerIntoInput returns true if 'call's first output
// is a pointer into its i'th input, and it does not otherwise keep the
// input.  Any other outputs must not refer to the input.
type PointerIntoInputT interface {
	PointerIntoInput(call *CallNodeT, i int) bool
}

// The flag on a package procedure's variable that says which of its
// parameters' data is only read, a []bool.  FindReadOnly sets it for the
// procedures of the package being compiled, and the back end sets it
// beforehand for those of the packages compiled earlier.  The
// continuation is not a parameter.
const ReadOnlyParamsFlag = "readOnlyParams"

// Returns those of 'pointers' whose data is only read, and sets
// ReadOnlyParamsFlag on the variables of 'procs', which are all of the
// package's procedures.  A parameter that isn't a pointer counts as only
// read.
func FindReadOnly(
	procs []PackageProcT,
	pointers []*VariableT,
) util.SetT[*VariableT] {
	finder := &readOnlyFinderT{
		procs:   map[*VariableT]*CallNodeT{},
		seen:    util.NewSet[*VariableT](),
		sources: map[*VariableT][]*VariableT{},
		written: util.NewSet[*VariableT](),
	}
	for _, proc := range procs {
		finder.procs[proc.Var] = proc.Val
	}
	for _, pointer := range pointers {
		finder.reach(pointer)
	}
	for _, proc := range procs {
		for _, param := range proc.Val.Outputs[1:] {
			finder.reach(param)
		}
	}
	for 0 < len(finder.queue) {
		pointer := finder.queue[0]
		finder.queue = finder.queue[1:]
		for _, ref := range pointer.Refs {
			finder.followReference(pointer, ref)
		}
	}
	finder.markSources()

	for _, proc := range procs {
		readOnly := make([]bool, len(proc.Val.Outputs)-1)
		for i, param := range proc.Val.Outputs[1:] {
			readOnly[i] = !finder.written.Contains(param)
		}
		proc.Var.Flags[ReadOnlyParamsFlag] = readOnly
	}
	result := util.NewSet[*VariableT]()
	for _, pointer := range pointers {
		if !finder.written.Contains(pointer) {
			result.Add(pointer)
		}
	}
	return result
}

type readOnlyFinderT struct {
	procs map[*VariableT]*CallNodeT // the package's procedures
	// The variables found so far, and those of them whose references
	// haven't been followed.
	seen  util.SetT[*VariableT]
	queue []*VariableT
	// For each variable, those that its value may come from: they hold
	// the same pointer, or one that it is a pointer into the data of.
	sources map[*VariableT][]*VariableT
	// The variables whose data may be written.
	written util.SetT[*VariableT]
}

func (finder *readOnlyFinderT) reach(pointer *VariableT) {
	if !finder.seen.Contains(pointer) {
		finder.seen.Add(pointer)
		Push(&finder.queue, pointer)
	}
}

func (finder *readOnlyFinderT) flows(from *VariableT, to *VariableT) {
	finder.sources[to] = append(finder.sources[to], from)
	finder.reach(to)
}

// Follows 'pointer' through 'ref', one of its references: to another
// variable, or to a use that may write its data, or to neither.
func (finder *readOnlyFinderT) followReference(
	pointer *VariableT,
	ref *ReferenceNodeT,
) {
	call := ref.parent
	i := ref.index
	if call.IsProcCall() {
		finder.followArgument(pointer, call, i)
		return
	}
	if call.Primop.Name() == "jump" {
		finder.flows(pointer, CalledLambda(call).Outputs[i-1])
		return
	}
	pointerInto, isPointerInto := call.Primop.(PointerIntoInputT)
	if isPointerInto && pointerInto.PointerIntoInput(call, i) {
		finder.flows(pointer, call.Outputs[0])
		return
	}
	inputKept, isInputKept := call.Primop.(InputKeptT)
	if !isInputKept || inputKept.InputKept(call, i) {
		finder.written.Add(pointer)
		return
	}
	if call.SideEffects()&WritesState != 0 {
		inputWritten, isInputWritten := call.Primop.(InputWrittenT)
		if !isInputWritten || inputWritten.InputWritten(call, i) {
			finder.written.Add(pointer)
		}
	}
}

// Follows 'pointer', which is input 'i' of 'call', a procedure call, to
// the procedure's parameter.  A procedure that isn't known might do
// anything with it.  'pointer' may also be the called procedure itself,
// if that is a parameter of the procedure that 'call' is in, and calling
// it might write the data that it points to.  Its index is before
// ArgumentStart, so 'param' is then negative.
func (finder *readOnlyFinderT) followArgument(
	pointer *VariableT,
	call *CallNodeT,
	i int,
) {
	callee := call.InputVariable(call.CalledArg())
	param := i - call.ArgumentStart()
	if callee != nil && 0 <= param {
		proc := finder.procs[callee]
		if proc != nil && param+1 < len(proc.Outputs) {
			finder.flows(pointer, proc.Outputs[param+1])
			return
		}
		readOnly, isKnown := callee.Flags[ReadOnlyParamsFlag].([]bool)
		if proc == nil && isKnown && param < len(readOnly) && readOnly[param] {
			return
		}
	}
	finder.written.Add(pointer)
}

// Adds to 'written' the variables that the values of those already in it
// may come from.
func (finder *readOnlyFinderT) markSources() {
	queue := finder.written.Members()
	for 0 < len(queue) {
		last := len(queue) - 1
		pointer := queue[last]
		queue = queue[:last]
		for _, source := range finder.sources[pointer] {
			if !finder.written.Contains(source) {
				finder.written.Add(source)
				queue = append(queue, source)
			}
		}
	}
}
