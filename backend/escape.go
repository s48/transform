// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package backend

import (
	"fmt"
	"go/types"

	"github.com/s48/transform/cps"
)

// Escape analysis: finding the objects made by 'new' that a back end
// can put in the frame of the procedure that makes them, instead of on
// the heap.  It is done on the package's procedures once they have been
// simplified, and before closure conversion, so that free variables are
// still references from nested procedures.
//
// The values followed are the objects made by 'new' and the parameters
// of the known procedures, each with a valueLinkT.  The known procedures
// are the package's procedures and the procedures nested in them that
// are bound by let or letrec.  A value escapes if any of the references
// to it:
//   - is returned;
//   - is in a nested procedure, found by going up from the reference
//     to the first procedure lambda, which is not the one that the value
//     is made in or is a parameter of;
//   - is passed to a procedure that isn't known, unless it is one of a
//     package compiled earlier, whose parameter doesn't escape;
//   - is passed to a jump, which goes to a lambda's parameter;
//   - is kept by a primop, which includes being stored in an object,
//     or is used by a primop that doesn't say how it uses it (see
//     InputKeptT).
// A primop that makes a pointer into the value, such as a pointer to one
// of its fields (see PointerIntoInputT), or into its data, such as a
// slice's elements (see RefersToInputDataT), doesn't make it escape, but
// the references to that pointer are checked in the same way.
//
// A pointer into the value may also be stored as the data of a new
// object, as a slice of an array is a new record that points into the
// array (see StoresInInputT).  The value is then added to the sources of
// the new object, and its use count goes up, as for a parameter, below.
//
// A value passed to a parameter of a known procedure is added to the
// parameter's sources, and its use count goes up.  The references to
// the parameter are then checked in the same way.  Once they all have
// been, a value that doesn't escape, and has a use count of zero, can be
// in the frame, or, for a parameter, doesn't let the values passed to it
// escape: the use counts of its sources go down, which may let them be
// in the frame, or not escape, in turn.
// Parameters of procedures that call each other, directly or not, never
// get to zero.
// Which of each procedure's parameters escape is recorded on its
// variable (EscapingParamsFlag), for the back end to keep for the
// packages compiled later, whose procedure-call primop gives it back
// (EscapingParamsT).
//
// As the address of an object in the frame is never stored, other than
// as the data of another object in the frame, and the procedures that
// it is passed to don't keep it, it can only be used while the
// procedure that makes it is running.  An object made in a loop is dead
// by the time the loop comes around and makes another one, as its
// address can't be passed back to the start of the loop.

// The flag on the output variable of a call to 'new' whose object can
// be in the frame.
const NoEscapeFlag = "noEscape"

// The flag on a package procedure's variable that says which of its
// parameters escape, a []bool.
const EscapingParamsFlag = "escapingParams"

// Implemented by primops whose outputs may refer to the data that an
// input refers to, such as the elements of a slice, which are in an
// object of their own.  RefersToInputData returns true if 'call's
// outputs may refer to the data of its i'th input.  Only the outputs
// that may hold an address are followed (see mayHoldAddress).
type RefersToInputDataT interface {
	RefersToInputData(call *cps.CallNodeT, i int) bool
}

// Implemented by primops that store an address as the data of a new
// object, where every primop that reads it from there says so with
// RefersToInputDataT, as a slice's data pointer is in its record.
// StoredInInput returns the index of the input that is the new object
// that 'call' stores its i'th input in, or -1 if it isn't stored that
// way.
type StoresInInputT interface {
	StoredInInput(call *cps.CallNodeT, i int) int
}

// Implemented by the procedure-call primop.  For a call to a procedure
// of a package compiled earlier, EscapingParams returns which of its
// parameters escape, and nil for any other call.  Parameter i is input
// i+1 of the call, after the procedure.
type EscapingParamsT interface {
	EscapingParams(call *cps.CallNodeT) []bool
}

// How a value that may not escape is used.
type valueLinkT struct {
	source        *cps.CallNodeT // the call to 'new', nil for a parameter
	valueUseCount int            // the parameters that it is passed to
	escapes       bool
	// For a parameter, the values passed to it.
	valueSources []*valueLinkT
}

type escapeAnalysisT struct {
	// The known procedures, by their variables.
	procs map[*cps.VariableT]*cps.CallNodeT
	// The values: the objects made by 'new', in the order found, and by
	// their output variables, and the parameters.
	objects    []*valueLinkT
	newObjects map[*cps.VariableT]*valueLinkT
	params     map[*cps.VariableT]*valueLinkT
	// The parameters whose references have yet to be checked.
	pending []*cps.VariableT
	// Why each value that escapes does, for debugging.
	reasons map[*valueLinkT]string
}

// Sets NoEscapeFlag on the outputs of the calls to 'new' in the package
// procedures 'procs', and in the procedures nested in them, whose
// objects can be in their procedures' frames, and EscapingParamsFlag on
// 'vars', the procedures' variables.  If 'debug' is true it prints what
// it finds.
func FindEscapes(vars []*cps.VariableT, procs []*cps.CallNodeT, debug bool) {
	analysis := &escapeAnalysisT{
		procs:      map[*cps.VariableT]*cps.CallNodeT{},
		newObjects: map[*cps.VariableT]*valueLinkT{},
		params:     map[*cps.VariableT]*valueLinkT{},
		reasons:    map[*valueLinkT]string{},
	}
	for i, vart := range vars {
		analysis.procs[vart] = procs[i]
		procs[i].SetFlag(1)
	}
	for lambda := range cps.Lambdas {
		if lambda.CallType == cps.ProcLambda {
			vart := cps.LambdaBinding(lambda)
			if vart != nil {
				analysis.procs[vart] = lambda
				lambda.SetFlag(1)
			}
		}
	}
	// All of the objects are found first, as they may be stored in
	// each other.
	for _, proc := range procs {
		var find func(call *cps.CallNodeT)
		find = func(call *cps.CallNodeT) {
			if call.Primop != nil && call.Primop.Name() == "new" {
				link := &valueLinkT{source: call}
				analysis.objects = append(analysis.objects, link)
				analysis.newObjects[call.Outputs[0]] = link
			}
			for _, input := range call.Inputs {
				if cps.IsCallNode(input) {
					find(input.(*cps.CallNodeT))
				}
			}
			for _, next := range call.Next {
				find(next)
			}
		}
		find(proc)
	}
	for _, link := range analysis.objects {
		analysis.checkReferences(link.source.Outputs[0], link, procOf(link.source))
	}
	// All of the parameters are checked, as other packages may call the
	// procedures.
	for _, proc := range procs {
		for _, param := range proc.Outputs[1:] {
			if mayHoldAddress(param.Type) {
				analysis.paramLink(param)
			}
		}
	}
	for 0 < len(analysis.pending) {
		param := analysis.pending[0]
		analysis.pending = analysis.pending[1:]
		analysis.checkReferences(param, analysis.params[param], procOf(param.Binder))
	}
	analysis.propagate()
	for _, link := range analysis.objects {
		if isSafe(link) {
			link.source.Outputs[0].Flags[NoEscapeFlag] = true
		}
	}
	for i, proc := range procs {
		escaping := make([]bool, len(proc.Outputs)-1)
		for j, param := range proc.Outputs[1:] {
			link := analysis.params[param]
			escaping[j] = link != nil && !isSafe(link)
		}
		vars[i].Flags[EscapingParamsFlag] = escaping
	}
	if debug {
		analysis.print(vars, procs)
	}
	for _, proc := range analysis.procs {
		proc.SetFlag(0)
	}
}

// Whether the value of 'link' doesn't escape, once the use counts have
// been lowered.
func isSafe(link *valueLinkT) bool {
	return !link.escapes && link.valueUseCount == 0
}

// Lowers the use counts of the sources of the values that don't escape
// and have use counts of zero, and so on for the sources whose use
// counts that brings to zero.
func (analysis *escapeAnalysisT) propagate() {
	ready := []*valueLinkT{}
	for _, link := range analysis.objects {
		if isSafe(link) {
			ready = append(ready, link)
		}
	}
	for _, link := range analysis.params {
		if isSafe(link) {
			ready = append(ready, link)
		}
	}
	for 0 < len(ready) {
		link := ready[len(ready)-1]
		ready = ready[:len(ready)-1]
		for _, source := range link.valueSources {
			source.valueUseCount -= 1
			if isSafe(source) {
				ready = append(ready, source)
			}
		}
	}
}

// Checks the references to 'value', which is the value of 'link', or a
// pointer into it, and is made in, or is a parameter of, 'proc'.
func (analysis *escapeAnalysisT) checkReferences(value *cps.VariableT, link *valueLinkT, proc *cps.CallNodeT) {
	if link.escapes {
		return
	}
	for _, ref := range value.Refs {
		reason := analysis.checkReference(ref, link, proc)
		if reason != "" {
			link.escapes = true
			analysis.reasons[link] = reason
			break
		}
	}
}

// Checks 'ref', a reference to the value of 'link', or to a pointer
// into it, which is made in, or is a parameter of, 'proc'.  Returns why
// the value escapes, or "" if this doesn't make it escape.
func (analysis *escapeAnalysisT) checkReference(ref *cps.ReferenceNodeT, link *valueLinkT, proc *cps.CallNodeT) string {
	call := ref.Parent()
	if procOf(call) != proc {
		return "in a nested procedure"
	}
	index := ref.Index()
	primop := call.Primop
	switch primop.Name() {
	case "return":
		return "returned"
	case "procCall":
		return analysis.passParam(call, index, link)
	case "jump":
		return "passed to a jump"
	}
	pointerInto, isPointerInto := primop.(cps.PointerIntoInputT)
	if isPointerInto && pointerInto.PointerIntoInput(call, index) {
		analysis.checkReferences(call.Outputs[0], link, proc)
		return ""
	}
	refersToData, isRefersToData := primop.(RefersToInputDataT)
	if isRefersToData && refersToData.RefersToInputData(call, index) {
		// An output that can't hold an address, such as a new slice's
		// length, doesn't refer to the data.
		for _, output := range call.Outputs {
			if mayHoldAddress(output.Type) {
				analysis.checkReferences(output, link, proc)
			}
		}
		return ""
	}
	storesIn, isStoresIn := primop.(StoresInInputT)
	if isStoresIn {
		index := storesIn.StoredInInput(call, index)
		if 0 <= index {
			container := analysis.newObjects[call.InputVariable(index)]
			if container != nil {
				container.valueSources = append(container.valueSources, link)
				link.valueUseCount += 1
				return ""
			}
		}
	}
	inputKept, isInputKept := primop.(cps.InputKeptT)
	if !isInputKept {
		return "used by " + primop.Name()
	}
	if inputKept.InputKept(call, index) {
		return "kept by " + primop.Name()
	}
	return ""
}

// The value of 'link' is input 'index' of 'call', a procCall.  If it is
// an argument to a known procedure, it is added to the sources of the
// parameter, whose references are checked if they haven't been already.
// If it is an argument to a procedure of a package compiled earlier, it
// escapes only if the parameter does.
// Returns why it escapes, or "".
func (analysis *escapeAnalysisT) passParam(call *cps.CallNodeT, index int, link *valueLinkT) string {
	if index == 0 {
		return "called"
	}
	callee := analysis.procs[call.InputVariable(0)]
	if callee == nil {
		var escaping []bool
		primop, isEscaping := call.Primop.(EscapingParamsT)
		if isEscaping {
			escaping = primop.EscapingParams(call)
		}
		if escaping == nil {
			return "passed to a procedure that isn't known"
		}
		if len(escaping) < index || escaping[index-1] {
			return "passed to a parameter that escapes"
		}
		return ""
	}
	// The procedure is input 0, and its continuation is its output 0,
	// so the arguments and the parameters have the same indexes.
	if len(callee.Outputs) <= index {
		return "passed to a procedure"
	}
	paramLink := analysis.paramLink(callee.Outputs[index])
	paramLink.valueSources = append(paramLink.valueSources, link)
	link.valueUseCount += 1
	return ""
}

// The link for the parameter 'param', which is made, and its
// references queued to be checked, the first time it is needed.
func (analysis *escapeAnalysisT) paramLink(param *cps.VariableT) *valueLinkT {
	link := analysis.params[param]
	if link == nil {
		link = &valueLinkT{}
		analysis.params[param] = link
		analysis.pending = append(analysis.pending, param)
	}
	return link
}

// Whether a value of type 'typ' may be the address of an object.
// Integers and booleans can't, and native types that are integers say
// so with IntegerTypeT.
func mayHoldAddress(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, isInteger := typ.(cps.IntegerTypeT)
	if isInteger {
		return false
	}
	basic, isBasic := typ.Underlying().(*types.Basic)
	return !isBasic || basic.Info()&(types.IsNumeric|types.IsBoolean) == 0
}

// The procedure lambda that 'call' is in.
func procOf(call *cps.CallNodeT) *cps.CallNodeT {
	for call.CallType != cps.ProcLambda {
		call = call.Parent()
	}
	return call
}

// Prints, for each package procedure, and each known procedure nested in
// it, its parameters that values are passed to, and the objects made in
// it, and whether each escapes.
func (analysis *escapeAnalysisT) print(vars []*cps.VariableT, procs []*cps.CallNodeT) {
	for i, proc := range procs {
		analysis.printProc(vars[i].Name, proc)
		analysis.printNested(proc)
	}
}

// Prints the known procedures nested in 'call', in the order that they
// are found going down from it.
func (analysis *escapeAnalysisT) printNested(call *cps.CallNodeT) {
	for _, input := range call.Inputs {
		if cps.IsCallNode(input) {
			lambda := input.(*cps.CallNodeT)
			if lambda.CallType == cps.ProcLambda {
				vart := cps.LambdaBinding(lambda)
				if vart != nil {
					analysis.printProc(fmt.Sprintf("%s_%d", vart.Name, vart.Id), lambda)
				}
			}
			analysis.printNested(lambda)
		}
	}
	for _, next := range call.Next {
		analysis.printNested(next)
	}
}

// Prints the parameters of the procedure 'proc', called 'name', that
// values are passed to, and the objects made in it, and whether each
// escapes.
func (analysis *escapeAnalysisT) printProc(name string, proc *cps.CallNodeT) {
	fmt.Printf("%s escapes:\n", name)
	for _, param := range proc.Outputs[1:] {
		link := analysis.params[param]
		if link != nil {
			fmt.Printf("  parameter %s: %s\n", param.Name, analysis.where(link, "safe"))
		}
	}
	for _, link := range analysis.objects {
		if cps.MarkedAncestor(link.source) == proc {
			output := link.source.Outputs[0]
			fmt.Printf("  %s_%d %s: %s\n", output.Name, output.Id,
				cps.TheFileSet.Position(link.source.Source()), analysis.where(link, "frame"))
		}
	}
}

// Where the value of 'link' is, 'ok' if it doesn't escape.
func (analysis *escapeAnalysisT) where(link *valueLinkT, ok string) string {
	if link.escapes {
		return "escapes, " + analysis.reasons[link]
	}
	if link.valueUseCount != 0 {
		return "escapes, passed to a parameter, or stored in an object, that may escape"
	}
	return ok
}
