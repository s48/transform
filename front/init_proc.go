// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"go/ast"
	"go/types"
	"slices"

	. "github.com/s48/transform/cps"
)

// Makes the initialization procedure, '(init)', of the package being
// compiled, which does the initializations that are not static and then
// calls the 'init' functions.  Returns its variable and its CPS, or nil
// and nil if there is nothing to do.  Imported packages are compiled
// separately, each with its own initialization procedure, and the back
// end arranges for the packages to be initialized in order.
func (frontEnd *FrontEndT) makeInitProc(env *envT) (*VariableT, *CallNodeT) {
	pkg := frontEnd.CompiledPackage()
	inits := []*types.Initializer{}
	for _, init := range pkg.InitOrder {
		if !frontEnd.isStaticInit(init) {
			inits = append(inits, init)
		}
	}
	if len(inits) == 0 && len(frontEnd.initFuncVars) == 0 {
		return nil, nil
	}
	vart := MakeVariable("(init)",
		types.NewSignatureType(nil, nil, nil, nil, nil, false))
	vart.Flags[PackageFlag] = &PackageBindingT{
		Path: pkg.TypesPackage.Path(),
		Name: "(init)",
		Kind: PackageFunction,
	}
	contVar := MakeVariable("c", types.NewTuple())
	lambda := MakeLambda("(init)", ProcLambda, []*VariableT{contVar})
	TopLambda = lambda
	calls := MakeCalls()
	env.currentBlock.Push(calls)
	for _, init := range inits {
		env.findNilTypes(init.Rhs)
		env.findAddressTaken(init.Rhs)
		values := cpsExpr(init.Rhs, env, calls)
		for i, lhs := range init.Lhs {
			if lhs.Name() == "_" {
				EraseAll(values[i])
			} else {
				lhsVar := frontEnd.Bindings[lhs]
				cpsLhs := packageVarLhs(env, lhsVar, lhs.Pos(), calls)
				cpsLhs.write(values[i], calls)
			}
		}
	}
	for _, initFunc := range frontEnd.initFuncVars {
		env.notePackageRef(initFunc)
		calls.BuildNoOutputCall("procCall", initFunc)
		calls.SetLastSource(PackageBinding(initFunc).Decl.Name.Pos())
	}
	calls.BuildFinalCall("return", 0, contVar)
	env.currentBlock.Pop()
	calls.AddFirst(lambda)
	SetLambdaScopes(lambda)
	CheckNode(lambda)
	return vart, lambda
}

// Whether the initializer 'init' is done statically, as its one
// variable's value is a constant, nil, or a composite literal of
// integer constants.
func (frontEnd *FrontEndT) isStaticInit(init *types.Initializer) bool {
	// Several variables share an initializer only when it is a
	// multi-valued expression, such as a call, which is never static.
	if len(init.Lhs) != 1 {
		return false
	}
	typeAndValue := frontEnd.TypesInfo.Types[init.Rhs]
	if typeAndValue.Value != nil || typeAndValue.IsNil() {
		return true
	}
	_, isStatic := frontEnd.staticLiteral(init.Rhs)
	return isStatic
}

// The constants in 'x', and whether it is a composite literal that can
// be static data: an array or struct whose elements are all integer
// constants or such literals.  Elements that are not given are zero, and
// so a literal with none has no constants.
func (frontEnd *FrontEndT) staticLiteral(x ast.Expr) ([]LiteralElementT, bool) {
	literal, isLiteral := ast.Unparen(x).(*ast.CompositeLit)
	if !isLiteral || !isStoredInPlace(frontEnd.TypesInfo.Types[literal].Type) {
		return nil, false
	}
	elements := []LiteralElementT{}
	isStatic := frontEnd.addStaticElements(literal, []int{}, &elements)
	return elements, isStatic
}

// Adds the constants in 'x', which is at 'path' in the literal, to
// 'elements', and returns whether all of its elements are integer
// constants or literals that can be static.
func (frontEnd *FrontEndT) addStaticElements(
	x *ast.CompositeLit,
	path []int,
	elements *[]LiteralElementT,
) bool {
	for _, elt := range literalElts(x, frontEnd.TypesInfo) {
		eltPath := append(slices.Clone(path), int(elt.index))
		nested, isNested := ast.Unparen(elt.value).(*ast.CompositeLit)
		if isNested {
			if !(isStoredInPlace(frontEnd.TypesInfo.Types[nested].Type) &&
				frontEnd.addStaticElements(nested, eltPath, elements)) {
				return false
			}
		} else {
			typeAndValue := frontEnd.TypesInfo.Types[elt.value]
			basic, isBasic := typeAndValue.Type.Underlying().(*types.Basic)
			if typeAndValue.Value == nil || !isBasic ||
				basic.Info()&types.IsInteger == 0 {

				return false
			}
			Push(elements, LiteralElementT{eltPath, typeAndValue.Value})
		}
	}
	return true
}
