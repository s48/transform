// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Keeping track of where we are in the Go AST.

type envT struct {
	// Lexical environment ----------------

	// types.Obj -> the lexically-bound variables, one for each part of
	// the object's type
	bindings map[types.Object][]*VariableT
	// A stack of continuation variables to call at returns.
	returnVars util.StackT[*VariableT]
	// A stack, in step with returnVars, of the identifiers of the
	// current procedure's named results, or nil if they are not named.
	// A 'return' with no values returns these variables' values.
	namedResults util.StackT[[]*ast.Ident]
	// For adding 'makeCell' calls at the beginning.
	currentBlock util.StackT[*CallsT]
	// Variables bound to 'continue', 'break', and 'fallthrough'
	// continuations.  There are stacks with the current values on
	// top, for 'break' and 'continuation' statements without labels,
	// and binding tables for those with labels.
	continueVars    util.StackT[*VariableT]
	breakVars       util.StackT[*VariableT]
	fallthroughVars util.StackT[*VariableT]
	continueLabels  BindingsT
	breakLabels     BindingsT

	// This top-level form ----------------
	// The local variables whose addresses are taken and whose types
	// have several parts (see findAddressTaken).
	addressTaken util.SetT[types.Object]
	// The types of the 'nil's in this form, found by findNilTypes.
	nilTypes map[*ast.Ident]types.Type

	// Package environment ----------------
	frontEnd *FrontEndT

	// Frontend state ----------------
	// collect package variables as they are referenced
	newPackageVars []*VariableT
	// The variables of the forwarders for method expressions, by name
	// (see ForwarderT).
	forwarders map[string]*VariableT
}

type BindingsT map[types.Object]*VariableT

// A package-level variable's package and name, which are the same in
// every package that refers to it, what it is bound to, and its
// types.Object, if it is declared in the source.  It is the value of the
// variable's PackageFlag.
type PackageBindingT struct {
	Path   string       // the import path of its package
	Name   string       // 'name' or, for methods, 'T.name'
	Kind   PackageKindT // what it is bound to
	Object types.Object // nil if it is not declared in the source
	// The declaration of a function or method of the package being
	// compiled, which ConvertFuncs converts; nil otherwise.
	Decl *ast.FuncDecl
	// Returns a new copy of a procedure of another package, made from its
	// template, to be inlined in place of a reference to it.  The back
	// end sets this for the procedures that have templates; it is nil for
	// everything else.
	CopyProc func() *CallNodeT
}

func (binding *PackageBindingT) PackagePath() string { return binding.Path }
func (binding *PackageBindingT) ObjectName() string  { return binding.Name }

// What a package-level variable is bound to: a Go variable, a function,
// or a method.  A method takes its receiver where a function takes its
// closure.
type PackageKindT int

const (
	PackageFunction PackageKindT = iota
	PackageMethod
	PackageVariable
)

// The package binding of 'vart', or nil if it is not a package-level
// variable.
func PackageBinding(vart *VariableT) *PackageBindingT {
	binding, _ := vart.Flags[PackageFlag].(*PackageBindingT)
	return binding
}

// Whether 'vart' is a package-level variable bound to a 'kind'.
func IsPackageKind(vart *VariableT, kind PackageKindT) bool {
	binding := PackageBinding(vart)
	return binding != nil && binding.Kind == kind
}

// Whether 'vart' is bound to a package-level Go variable.
func IsPackageVar(vart *VariableT) bool {
	return IsPackageKind(vart, PackageVariable)
}

// Whether 'vart' is bound to a method.
func IsMethod(vart *VariableT) bool {
	return IsPackageKind(vart, PackageMethod)
}

// Whether 'vart' is bound to a package-level function or method.
func IsPackageProc(vart *VariableT) bool {
	return IsPackageKind(vart, PackageFunction) || IsPackageKind(vart, PackageMethod)
}

// 'break' with a label means to jump to the statement after the labeled
// for/switch/select
//    label foo:
//    statement {
//        break foo
//    }
// is the same as
//    statement {
//        goto foo
//    }
//    label foo:
// A labeled loop statement has three possible targets, the normal one for goto,
// a second one for break, and a third for continue.  At this point we don't
// handle labels for break and continue.

func MakeEnv(frontEnd *FrontEndT) *envT {
	return &envT{
		frontEnd:       frontEnd,
		newPackageVars: nil,
		forwarders:     map[string]*VariableT{},
		nilTypes:       map[*ast.Ident]types.Type{},
		bindings:       map[types.Object][]*VariableT{},
		addressTaken:   util.NewSet[types.Object](),
		continueLabels: BindingsT{},
		breakLabels:    BindingsT{}}
}

// The value of the constant 'value', of type 'typ'.  A constant of a
// type with several parts, such as a string, is split into its parts by
// the constantParts primop, which the back end provides.
func (env *envT) constantValue(
	value constant.Value,
	typ types.Type,
	pos token.Pos,
	calls *CallsT,
) valueT {
	literal := MakeLiteral(value, typ)
	if len(env.frontEnd.parts(typ)) == 1 {
		return valueT{literal}
	}
	return makeExprTypeCall("constantParts", pos, typ, env, calls, literal)[0]
}

// Bind a variable declared in the source with no initial value, which
// starts with its type's zero value, as for 'var x T'.
func (env *envT) bindZeroVar(ident *ast.Ident, calls *CallsT) {
	vars := env.bindLocalVar(ident)
	defaultValue := LookupPrimop("defaultValue")
	for _, vart := range vars {
		if IsCellVariable(vart) {
			valueVars := env.makePartVars(ident.Name, CellContentsType(vart))
			calls.AddCall(defaultValue, valueVars, nil)
			calls.BuildNoOutputCall("cellSet",
				append([]any{vart}, anyNodes(references(valueVars))...)...)
		} else {
			calls.AddCall(defaultValue, []*VariableT{vart}, nil)
		}
	}
}

// New variables named 'name', one for each part of a value of type
// 'typ', with the source position 'source', if any.
func (env *envT) makePartVars(
	name string,
	typ types.Type,
	source ...token.Pos,
) []*VariableT {
	parts := env.frontEnd.parts(typ)
	vars := make([]*VariableT, len(parts))
	for i, part := range parts {
		vars[i] = MakeVariable(name, part, source...)
	}
	return vars
}

// 'tuple' with each type replaced with its parts.
func (env *envT) partsTuple(tuple *types.Tuple) *types.Tuple {
	vars := []*types.Var{}
	split := false
	for i := range tuple.Len() {
		parts := env.frontEnd.parts(tuple.At(i).Type())
		if len(parts) != 1 {
			split = true
		}
		for _, part := range parts {
			vars = append(vars, types.NewVar(tuple.At(i).Pos(), tuple.At(i).Pkg(),
				tuple.At(i).Name(), part))
		}
	}
	if !split {
		return tuple
	}
	return types.NewTuple(vars...)
}

// Binds 'ident', which is declared in the source, to new variables, one
// for each part of its type, or, if its address is taken, to one for
// all of it (see findAddressTaken).
func (env *envT) bindIdent(ident *ast.Ident) []*VariableT {
	obj := env.frontEnd.TypesInfo.ObjectOf(ident)
	if obj == nil {
		panic("no type object for identifier '" + ident.Name + "'")
	}
	var vars []*VariableT
	if env.addressTaken.Contains(obj) {
		vars = []*VariableT{MakeVariable(ident.Name, obj.Type(), ident.Pos())}
	} else {
		vars = env.makePartVars(ident.Name, obj.Type(), ident.Pos())
	}
	env.bindings[obj] = vars
	return vars
}

// Finds the local variables in 'node', a function declaration or a
// package variable's initializer, whose addresses are taken, as by
// '&x', and whose types have several parts.  Such a variable is not
// split into its parts: it has one cell, which holds all of them, so
// that its address is the cell's.
func (env *envT) findAddressTaken(node ast.Node) {
	ast.Inspect(node, func(node ast.Node) bool {
		unary, isUnary := node.(*ast.UnaryExpr)
		if isUnary && unary.Op == token.AND {
			ident, isIdent := ast.Unparen(unary.X).(*ast.Ident)
			if isIdent {
				obj := env.frontEnd.TypesInfo.Uses[ident]
				if obj != nil && 1 < len(env.frontEnd.parts(obj.Type())) {
					env.addressTaken.Add(obj)
				}
			}
		}
		return true
	})
}

// Bind a variable declared in the source, with a cell for each part of
// its type.  An aggregate part does not need a cell, as assigning to it
// copies into the aggregate that it already refers to (see
// PointerLhsT).
func (env *envT) bindLocalVar(ident *ast.Ident) []*VariableT {
	vars := env.bindIdent(ident)
	for _, vart := range vars {
		if !isAggregateType(vart.Type) {
			vart.Type = types.NewPointer(vart.Type)
			env.addMakeCell(vart)
		}
	}
	return vars
}

// Bind a variable declared in the source to an initial value.  If
// 'copyValue' is true an aggregate value is copied.
func (env *envT) bindLocalVarToValue(
	ident *ast.Ident,
	value valueT,
	copyValue bool,
	calls *CallsT,
) {
	vars := env.bindLocalVar(ident)
	if len(vars) != len(value) {
		// One cell holds all of the parts (see findAddressTaken).
		calls.BuildNoOutputCall("cellSet",
			append([]any{vars[0]}, anyNodes(value)...)...)
		return
	}
	for i, vart := range vars {
		part := value[i]
		if IsCellVariable(vart) {
			calls.BuildNoOutputCall("cellSet", vart, part)
		} else {
			if copyValue {
				part = freshAggregateCopy(part, vart.Type, calls)
			}
			calls.BuildVarCall("let", vart, part)
		}
	}
}

func (env *envT) addMakeCell(vart *VariableT) {
	env.currentBlock.Top().AddFirst(MakeCall(LookupPrimop("makeCell"),
		[]*VariableT{vart}))
}

func (env *envT) lookupBinding(ident *ast.Ident) []*VariableT {
	obj := env.frontEnd.TypesInfo.ObjectOf(ident)
	if obj == nil {
		return nil
	}
	vars, found := env.bindings[obj]
	if found {
		return vars
	}
	vart := env.frontEnd.Bindings[obj]
	if vart != nil {
		return []*VariableT{vart}
	}
	return nil
}

// The variables bound to 'ident': a local's, one for each part of its
// type, or a package-level one's, or nil if it isn't bound.
func (env *envT) lookupVars(ident *ast.Ident) []*VariableT {
	obj := env.frontEnd.TypesInfo.ObjectOf(ident)
	if obj == nil {
		return nil
	}
	vars, found := env.bindings[obj]
	if found {
		return vars
	}
	vart := env.frontEnd.Bindings[obj]
	if vart != nil {
		return []*VariableT{vart}
	}
	return nil
}

// Called before making a reference to 'vart'.  The first reference to a
// package variable may be to a function that needs to be converted.
func (env *envT) notePackageRef(vart *VariableT) {
	if vart.HasFlag(PackageFlag) && len(vart.Refs) == 0 {
		Push(&env.newPackageVars, vart)
	}
}

// The variable bound to 'obj', which is declared at the package level.
func (env *envT) lookupObj(obj types.Object) *VariableT {
	if obj == nil {
		return nil
	}
	return env.frontEnd.Bindings[obj]
}

// The parts of one Go value, a node for each (see FrontEndT.parts).
type valueT []NodeT

// The node of 'value', which has one part.
func (value valueT) single() NodeT {
	if len(value) != 1 {
		panic(fmt.Sprintf("a value with %d parts where one part is needed",
			len(value)))
	}
	return value[0]
}

// The parts of 'values', in order.
func flatten(values []valueT) []NodeT {
	return slices.Concat(values...)
}

// The nodes of 'nodes', as the inputs that BuildNoOutputCall and the
// like take.
func anyNodes(nodes []NodeT) []any {
	return Map(func(node NodeT) any { return node }, nodes)
}

// A reference to each of 'vars'.
func references(vars []*VariableT) valueT {
	value := make(valueT, len(vars))
	for i, vart := range vars {
		value[i] = MakeReferenceNode(vart)
	}
	return value
}

//----------------------------------------------------------------
// Variables bound to labels.

// Add breakVar and, optionally, continueVar to the known labels.
func (env *envT) addLabels(breakVar, continueVar *VariableT, label *ast.Ident) {
	env.breakVars.Push(breakVar)
	if continueVar != nil {
		env.continueVars.Push(continueVar)
	}
	if label != nil {
		obj := env.frontEnd.TypesInfo.ObjectOf(label)
		env.breakLabels[obj] = breakVar
		if continueVar != nil {
			env.continueLabels[obj] = continueVar
		}
	}
}

func (env *envT) lookupBreak(ident *ast.Ident) *VariableT {
	if ident == nil {
		return env.breakVars.Top()
	} else {
		return env.breakLabels[env.frontEnd.TypesInfo.ObjectOf(ident)]
	}
}

func (env *envT) lookupContinue(ident *ast.Ident) *VariableT {
	if ident == nil {
		return env.continueVars.Top()
	} else {
		return env.continueLabels[env.frontEnd.TypesInfo.ObjectOf(ident)]
	}
}
