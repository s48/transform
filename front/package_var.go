// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"go/ast"
	"go/token"
	"go/types"

	. "github.com/s48/transform/cps"
)

// A package variable is a static location.  packageAddress(x) is the
// address of the package variable 'x', and reads and writes go through
// it with pointerRef and pointerSet, as for any other pointer.  An
// aggregate's address is its value, as for local aggregates (see
// PointerLhsT).  The variable 'x' itself has the variable's Go type, and
// is only an input to packageAddress.
//
// A variable whose initializer is a constant, or nil, or that has none,
// starts with that value in its static location.  The others are
// initialized by the package initialization procedure, '(init)', in the
// order that go/types gives, which then calls the package's 'init'
// functions.

// A package variable and the value it starts with: a literal, or nil
// for zero.
type PackageVarT struct {
	Var   *VariableT
	Value *LiteralNodeT
}

// The package variables of the package being compiled, in source order,
// with their static values.
func (frontEnd *FrontEndT) PackageVars() []PackageVarT {
	return frontEnd.packageVars
}

// Adds 'vart', a package variable of the package being compiled whose
// initializer is 'value', or nil for none or a shared one, to the
// package variables.  Declarations are processed in source order.
func (frontEnd *FrontEndT) addPackageVar(vart *VariableT, value ast.Expr) {
	packageVar := PackageVarT{Var: vart}
	if value != nil {
		typeAndValue := frontEnd.TypesInfo.Types[value]
		if typeAndValue.Value != nil {
			packageVar.Value = MakeLiteral(typeAndValue.Value, vart.Type)
		}
	}
	frontEnd.packageVars = append(frontEnd.packageVars, packageVar)
}

// Whether the initializer 'init' is done statically, as its one
// variable's value is a constant or nil.
func (frontEnd *FrontEndT) isStaticInit(init *types.Initializer) bool {
	if len(init.Lhs) != 1 {
		return false
	}
	typeAndValue := frontEnd.TypesInfo.Types[init.Rhs]
	return typeAndValue.Value != nil || typeAndValue.IsNil()
}

// Makes the initialization procedure, '(init)', of the package being
// compiled, which does the initializations that are not static and then
// calls the 'init' functions.  Its declaration is in its binding, from
// which ConvertFuncs converts it, but it is not in packageFuncs.
// Returns its variable, or nil if there is nothing to do.  Imported
// packages are compiled separately, each with its own initialization
// procedure, and the back end arranges for the packages to be
// initialized in order.
func (frontEnd *FrontEndT) makeInitProc() *VariableT {
	stmts := []ast.Stmt{}
	pkg := frontEnd.CompiledPackage()
	for _, init := range pkg.InitOrder {
		if frontEnd.isStaticInit(init) {
			continue
		}
		lhs := make([]ast.Expr, len(init.Lhs))
		for i, vart := range init.Lhs {
			lhs[i] = frontEnd.varIdents[vart]
		}
		stmts = append(stmts, &ast.AssignStmt{
			Lhs:    lhs,
			TokPos: init.Rhs.Pos(),
			Tok:    token.ASSIGN,
			Rhs:    []ast.Expr{init.Rhs}})
	}
	for _, packageFunc := range frontEnd.packageFuncs {
		funcDecl := packageFunc.Decl
		if funcDecl.Recv != nil || funcDecl.Name.Name != "init" {
			continue
		}
		// The call has no results.  The type is recorded for
		// cpsCallExpr.
		call := &ast.CallExpr{Fun: funcDecl.Name, Lparen: funcDecl.Name.End()}
		frontEnd.TypesInfo.Types[call] = types.TypeAndValue{Type: types.NewTuple()}
		stmts = append(stmts, &ast.ExprStmt{X: call})
	}
	if len(stmts) == 0 {
		return nil
	}
	name := &ast.Ident{Name: "(init)"}
	signature := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	frontEnd.TypesInfo.Defs[name] =
		types.NewFunc(token.NoPos, pkg.TypesPackage, name.Name, signature)
	decl := &ast.FuncDecl{
		Name: name,
		Type: &ast.FuncType{Params: &ast.FieldList{}},
		Body: &ast.BlockStmt{List: stmts},
	}
	vart := frontEnd.bindPackageIdent(name)
	PackageBinding(vart).Decl = decl
	return vart
}
