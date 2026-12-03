// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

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

// The location of the package variable 'vart'.
func packageVarLhs(env *envT, vart *VariableT, pos token.Pos, calls *CallsT) *PointerLhsT {
	if isAggregateType(vart.Type) {
		address := calls.BuildCall("packageAddress", vart.Name, vart.Type, vart)
		calls.SetLastSource(pos)
		return &PointerLhsT{env, "", "", address, pos, false}
	}
	address := calls.BuildCall("packageAddress", vart.Name, types.NewPointer(vart.Type), vart)
	calls.SetLastSource(pos)
	return &PointerLhsT{env, "pointerRef", "pointerSet", address, pos, false}
}

// A package variable and the value it starts with: a literal, or nil
// for zero.
type PackageVarT struct {
	Var   *VariableT
	Value *LiteralNodeT
}

// The package variables of the package being compiled, in source order,
// with their static values.
func (frontEnd *FrontEndT) PackageVars() []PackageVarT {
	result := []PackageVarT{}
	compiled := frontEnd.CompiledPackage().TypesPackage
	for vart, value := range frontEnd.Values {
		if vart.Flags["object"].(types.Object).Pkg() != compiled {
			continue
		}
		packageVar := PackageVarT{Var: vart}
		if value != nil {
			typeAndValue := frontEnd.TypesInfo.Types[value]
			if typeAndValue.Value != nil {
				packageVar.Value = MakeLiteral(typeAndValue.Value, vart.Type)
			}
		}
		result = append(result, packageVar)
	}
	slices.SortFunc(result, func(x, y PackageVarT) int {
		return int(x.Var.Source) - int(y.Var.Source)
	})
	return result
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
// calls the 'init' functions.  It is added to the package's procedures,
// which ConvertFuncs converts.  Returns its variable, or nil if there is
// nothing to do.  Imported packages are compiled separately, each with
// its own initialization procedure, and the back end arranges for the
// packages to be initialized in order.
func (frontEnd *FrontEndT) MakeInitProc() *VariableT {
	pos := token.NoPos
	stmts := []ast.Stmt{}
	pkg := frontEnd.CompiledPackage()
	for _, init := range pkg.InitOrder {
		if frontEnd.isStaticInit(init) {
			continue
		}
		lhs := []ast.Expr{}
		for _, vart := range init.Lhs {
			lhs = append(lhs, frontEnd.varIdents[vart])
		}
		if pos == token.NoPos {
			pos = init.Rhs.Pos()
		}
		stmts = append(stmts, &ast.AssignStmt{
			Lhs:    lhs,
			TokPos: init.Rhs.Pos(),
			Tok:    token.ASSIGN,
			Rhs:    []ast.Expr{init.Rhs}})
	}
	for _, astFile := range pkg.AstFiles {
		for _, decl := range astFile.Decls {
			funcDecl, isFunc := decl.(*ast.FuncDecl)
			if !isFunc || funcDecl.Recv != nil || funcDecl.Name.Name != "init" {
				continue
			}
			if pos == token.NoPos {
				pos = funcDecl.Pos()
			}
			// The call has no results.  The type is recorded for
			// cpsCallExpr.
			call := &ast.CallExpr{Fun: funcDecl.Name, Lparen: funcDecl.Name.End()}
			frontEnd.TypesInfo.Types[call] = types.TypeAndValue{Type: types.NewTuple()}
			stmts = append(stmts, &ast.ExprStmt{X: call})
		}
	}
	if len(stmts) == 0 {
		return nil
	}
	name := &ast.Ident{Name: "(init)", NamePos: pos}
	signature := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	frontEnd.TypesInfo.Defs[name] =
		types.NewFunc(pos, pkg.TypesPackage, name.Name, signature)
	decl := &ast.FuncDecl{
		Name: name,
		Type: &ast.FuncType{Func: pos, Params: &ast.FieldList{}},
		Body: &ast.BlockStmt{Lbrace: pos, List: stmts, Rbrace: pos},
	}
	vart := frontEnd.bindPackageIdent(name)
	frontEnd.Funcs[vart] = decl
	return vart
}
