// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"go/token"
	"go/types"
	"maps"
)

// The code here linearizes CPS nodes into 'templates' that can
// be used to recreate copies of the original nodes.  The intended
// use is to allow functions to be templated in one package and
// inlined in another.
//
// Only package-level procedures can be templated.  Every variable
// they reference is either bound within the procedure or is a package
// variable, which is referred to by its package path and name.
//
// Source positions are kept as a file name and an offset, as each
// compilation has its own token.FileSet.  The file must be in the
// FileSet of the compilation that the template is printed in.

// The templates are in tree order: each call is followed by its inputs
// and then its next calls.
func MakeTemplate(proc *CallNodeT, fileSet *token.FileSet) []NodeTemplateT {
	maker := &templateMakerT{binderDepth: 1, fileSet: fileSet}
	maker.call(proc)
	return maker.templates
}

type templateMakerT struct {
	// The depth of the next binder.  Each call's flag is set to its
	// depth while its inputs and next calls are being templated.  Depths
	// start at 1, so a call with a zero flag is not in the procedure.
	binderDepth int
	templates   []NodeTemplateT
	fileSet     *token.FileSet
}

// A source position, as a file name and an offset in the file, or the
// empty file name for token.NoPos.
type templatePosT struct {
	file   string
	offset int
}

func (maker *templateMakerT) pos(pos token.Pos) templatePosT {
	if !pos.IsValid() {
		return templatePosT{}
	}
	file := maker.fileSet.File(pos)
	return templatePosT{file.Name(), file.Offset(pos)}
}

func (maker *templateMakerT) add(template NodeTemplateT) {
	maker.templates = append(maker.templates, template)
}

type NodeTemplateT interface {
	print(printer *templatePrinterT) NodeT
}

type templatePrinterT struct {
	templates []NodeTemplateT
	next      int // index of the next template to print
	// The calls, from the root down, that bind the variables in scope.
	binders []*CallNodeT
	lookup  func(packagePath string, name string) *VariableT
	files   map[string]*token.File
}

func (printer *templatePrinterT) pos(pos templatePosT) token.Pos {
	if pos.file == "" {
		return token.NoPos
	}
	file := printer.files[pos.file]
	if file == nil {
		panic("PrintTemplate: no file " + pos.file)
	}
	return file.Pos(pos.offset)
}

// Remakes the procedure from its templates.  'lookup' returns the
// variable for a package variable, from its package path and name.
// The source positions are put in 'fileSet'.
func PrintTemplate(
	templates []NodeTemplateT,
	lookup func(packagePath string, name string) *VariableT,
	fileSet *token.FileSet,
) *CallNodeT {
	files := map[string]*token.File{}
	fileSet.Iterate(func(file *token.File) bool {
		files[file.Name()] = file
		return true
	})
	printer := &templatePrinterT{templates: templates, lookup: lookup, files: files}
	proc := printer.print().(*CallNodeT)
	if printer.next != len(templates) {
		panic(fmt.Sprintf("PrintTemplate used %d of %d templates",
			printer.next, len(templates)))
	}
	return proc
}

func (printer *templatePrinterT) print() NodeT {
	template := printer.templates[printer.next]
	printer.next += 1
	return template.print(printer)
}

//----------------------------------------------------------------

type literalTemplateT struct {
	Value  ConstantT
	Type   types.Type
	Source templatePosT
}

func (maker *templateMakerT) literal(node *LiteralNodeT) {
	maker.add(&literalTemplateT{
		Value:  node.Value,
		Type:   node.Type,
		Source: maker.pos(node.source),
	})
}

func (template *literalTemplateT) print(printer *templatePrinterT) NodeT {
	return &LiteralNodeT{
		Value:     template.Value,
		Type:      template.Type,
		NodeBaseT: NodeBaseT{source: printer.pos(template.Source)}}
}

//----------------------------------------------------------------

type referenceTemplateT struct {
	binderIndex int
	outputIndex int
	source      templatePosT
}

type packageReferenceTemplateT struct {
	packagePath string
	name        string
	source      templatePosT
}

func (maker *templateMakerT) reference(node *ReferenceNodeT) {
	vart := node.Variable
	if vart.HasFlag(PackageFlag) {
		packageName := vart.Flags[PackageFlag].(PackageNameT)
		maker.add(&packageReferenceTemplateT{
			packagePath: packageName.PackagePath(),
			name:        packageName.ObjectName(),
			source:      maker.pos(node.source),
		})
		return
	}
	binder := vart.Binder
	if binder == nil || binder.flag == 0 {
		panic(fmt.Sprintf("variable %s is not bound in the templated procedure", vart))
	}
	outputIndex := -1
	for i, output := range binder.Outputs {
		if output == vart {
			outputIndex = i
			break
		}
	}
	if outputIndex < 0 {
		panic(fmt.Sprintf("variable %s is not an output of its binder", vart))
	}
	maker.add(&referenceTemplateT{
		binderIndex: binder.flag - 1,
		outputIndex: outputIndex,
		source:      maker.pos(node.source),
	})
}

func (template *referenceTemplateT) print(printer *templatePrinterT) NodeT {
	binder := printer.binders[template.binderIndex]
	node := MakeReferenceNode(binder.Outputs[template.outputIndex])
	node.source = printer.pos(template.source)
	return node
}

func (template *packageReferenceTemplateT) print(printer *templatePrinterT) NodeT {
	vart := printer.lookup(template.packagePath, template.name)
	if vart == nil {
		panic(fmt.Sprintf("no package variable %s.%s", template.packagePath, template.name))
	}
	node := MakeReferenceNode(vart)
	node.source = printer.pos(template.source)
	return node
}

//----------------------------------------------------------------

type callTemplateT struct {
	callType   CallTypeT
	primopName string
	inputCount int
	outputs    []*varTemplateT
	nextCount  int
	name       string
	source     templatePosT
}

// A variable, with a copy of its flags, which a back end may use to
// keep information about it.
type varTemplateT struct {
	Name   string
	Type   types.Type
	Source templatePosT
	Flags  map[string]any
}

func (maker *templateMakerT) call(call *CallNodeT) {
	call.flag = maker.binderDepth
	maker.binderDepth += 1
	varTemplates := make([]*varTemplateT, len(call.Outputs))
	for i, output := range call.Outputs {
		varTemplates[i] = &varTemplateT{
			Name:   output.Name,
			Type:   output.Type,
			Source: maker.pos(output.Source),
			Flags:  maps.Clone(output.Flags)}
	}
	template := &callTemplateT{
		callType:   call.CallType,
		primopName: call.Primop.Name(),
		inputCount: len(call.Inputs),
		outputs:    varTemplates,
		nextCount:  len(call.Next),
		name:       call.Name,
		source:     maker.pos(call.source),
	}
	maker.add(template)
	for _, rawInput := range call.Inputs {
		switch input := rawInput.(type) {
		case *LiteralNodeT:
			maker.literal(input)
		case *ReferenceNodeT:
			maker.reference(input)
		case *CallNodeT:
			maker.call(input)
		}
	}
	for _, next := range call.Next {
		maker.call(next)
	}
	call.flag = 0
	maker.binderDepth -= 1
}

// The call is pushed onto the binders before its inputs are printed, as
// the inputs to a letrec can refer to its outputs.
func (template *callTemplateT) print(printer *templatePrinterT) NodeT {
	outputs := make([]*VariableT, len(template.outputs))
	for i, output := range template.outputs {
		outputs[i] = MakeVariable(output.Name, output.Type, printer.pos(output.Source))
		maps.Copy(outputs[i].Flags, output.Flags)
	}
	call := MakeCall(LookupPrimop(template.primopName), outputs)
	call.CallType = template.callType
	call.Name = template.name
	call.source = printer.pos(template.source)
	call.Inputs = make([]NodeT, template.inputCount)
	call.Next = make([]*CallNodeT, template.nextCount)
	printer.binders = append(printer.binders, call)
	for i := range call.Inputs {
		AttachInput(call, i, printer.print())
	}
	for i := range call.Next {
		AttachNext(call, printer.print().(*CallNodeT), i)
	}
	printer.binders = printer.binders[:len(printer.binders)-1]
	if call.IsLambda() {
		Lambdas.Add(call)
	}
	return call
}
