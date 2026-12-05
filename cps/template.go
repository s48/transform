// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"go/token"
	"go/types"
)

// The code here linearizes CPS nodes into 'templates' that can
// be used to recreate copies of the original nodes.  The intended
// use is to allow functions to be templated in one package and
// inlined in another.
//
// Only package-level procedures can be templated.  Every variable
// they reference is either bound within the procedure or is a package
// variable, which is referred to by its package path and name.

// Flags the front end puts on package variables, naming them in a way
// that is the same in every package.
const PackagePathFlag = "packagePath" // the import path of its package
const ObjectNameFlag = "objectName"   // 'name' or, for methods, 'T.name'

// The templates are in tree order: each call is followed by its inputs
// and then its next calls.
func MakeTemplate(proc *CallNodeT) []NodeTemplateT {
	maker := &templateMakerT{binderDepth: 1}
	maker.call(proc)
	return maker.templates
}

type templateMakerT struct {
	// The depth of the next binder.  Each call's flag is set to its
	// depth while its inputs and next calls are being templated.  Depths
	// start at 1, so a call with a zero flag is not in the procedure.
	binderDepth int
	templates   []NodeTemplateT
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
}

// Remakes the procedure from its templates.  'lookup' returns the
// variable for a package variable, from its package path and name.
func PrintTemplate(
	templates []NodeTemplateT,
	lookup func(packagePath string, name string) *VariableT,
) *CallNodeT {
	printer := &templatePrinterT{templates: templates, lookup: lookup}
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
	Source token.Pos
}

func (maker *templateMakerT) literal(node *LiteralNodeT) {
	maker.add(&literalTemplateT{
		Value:  node.Value,
		Type:   node.Type,
		Source: node.source,
	})
}

func (template *literalTemplateT) print(printer *templatePrinterT) NodeT {
	return &LiteralNodeT{
		Value:     template.Value,
		Type:      template.Type,
		NodeBaseT: NodeBaseT{source: template.Source}}
}

//----------------------------------------------------------------

type referenceTemplateT struct {
	binderIndex int
	outputIndex int
	source      token.Pos
}

type packageReferenceTemplateT struct {
	packagePath string
	name        string
	source      token.Pos
}

func (maker *templateMakerT) reference(node *ReferenceNodeT) {
	vart := node.Variable
	if vart.HasFlag("package") {
		packagePath, hasPath := vart.Flags[PackagePathFlag].(string)
		name, hasName := vart.Flags[ObjectNameFlag].(string)
		if !hasPath || !hasName {
			panic(fmt.Sprintf("package variable %s has no package path or name", vart))
		}
		maker.add(&packageReferenceTemplateT{
			packagePath: packagePath,
			name:        name,
			source:      node.source,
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
		source:      node.source,
	})
}

func (template *referenceTemplateT) print(printer *templatePrinterT) NodeT {
	binder := printer.binders[template.binderIndex]
	node := MakeReferenceNode(binder.Outputs[template.outputIndex])
	node.source = template.source
	return node
}

func (template *packageReferenceTemplateT) print(printer *templatePrinterT) NodeT {
	vart := printer.lookup(template.packagePath, template.name)
	if vart == nil {
		panic(fmt.Sprintf("no package variable %s.%s", template.packagePath, template.name))
	}
	node := MakeReferenceNode(vart)
	node.source = template.source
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
	source     token.Pos
}

type varTemplateT struct {
	Name   string
	Type   types.Type
	Source token.Pos
}

func (maker *templateMakerT) call(call *CallNodeT) {
	call.flag = maker.binderDepth
	maker.binderDepth += 1
	varTemplates := make([]*varTemplateT, len(call.Outputs))
	for i, output := range call.Outputs {
		varTemplates[i] = &varTemplateT{
			Name:   output.Name,
			Type:   output.Type,
			Source: output.Source}
	}
	template := &callTemplateT{
		callType:   call.CallType,
		primopName: call.Primop.Name(),
		inputCount: len(call.Inputs),
		outputs:    varTemplates,
		nextCount:  len(call.Next),
		name:       call.Name,
		source:     call.source,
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
		outputs[i] = MakeVariable(output.Name, output.Type, output.Source)
	}
	call := MakeCall(LookupPrimop(template.primopName), outputs)
	call.CallType = template.callType
	call.Name = template.name
	call.source = template.source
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
