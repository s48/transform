// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"go/ast"
	"go/token"
	"go/types"
	"math/big"

	. "github.com/s48/transform/cps"
)

// go/types gives every 'nil' the type 'untyped nil', even where it is
// implicitly converted to a pointer, slice, or procedure type.  This is
// true of all of the types.Info maps: Types has 'untyped nil', Uses has
// the universe's *types.Nil, whose type is also 'untyped nil', and
// neither Defs nor Instances has an entry.  It is deliberate: go/types
// marks a nil only by its type, and keeps it untyped for tools such as
// vet (see implicitTypeAndValue in go/types/expr.go, and
// go.dev/issue/13061).
//
// The Go compiler does not have this problem.  It uses its own copy of
// the type checker, cmd/compile/internal/types2, which marks a nil with
// an operand mode of its own ('nilvalue') and so can record the type
// the nil is converted to.  The compiler's noder then makes a nil as
// the zero value of that type (exprZero in noder/writer.go).  types2 is
// internal to the Go tree and cannot be imported.
//
// The front end needs the type to make the value, so findNilTypes finds
// it from the context: the other operand of == or !=, the variable or
// location being assigned, the parameter, result, field, or element
// type, a conversion's type, or a switch's tag.  As in the compiler, a
// nil is then the zero value of its type (cpsNil).  A 'nil' whose type
// is not found is reported when it is converted.

func findNilTypes(decl *ast.FuncDecl, env *envT) {
	info := env.typeInfo
	exprType := func(expr ast.Expr) types.Type {
		typeAndValue, found := info.Types[expr]
		if found {
			return typeAndValue.Type
		}
		ident, isIdent := expr.(*ast.Ident)
		if isIdent {
			obj := info.ObjectOf(ident)
			if obj != nil {
				return obj.Type()
			}
		}
		return nil
	}
	setType := func(expr ast.Expr, typ types.Type) {
		ident, isIdent := ast.Unparen(expr).(*ast.Ident)
		if !isIdent || typ == nil {
			return
		}
		if info.Types[ident].IsNil() {
			env.nilTypes[ident] = typ
		}
	}
	// The signatures of the enclosing functions, innermost last, for
	// 'return'.
	signatures := []*types.Signature{}
	// The node stack, to know when a function is left.
	stack := []ast.Node{}
	ast.Inspect(decl, func(node ast.Node) bool {
		if node == nil {
			top := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			switch top.(type) {
			case *ast.FuncDecl, *ast.FuncLit:
				signatures = signatures[:len(signatures)-1]
			}
			return true
		}
		stack = append(stack, node)
		switch x := node.(type) {
		case *ast.FuncDecl:
			signatures = append(signatures, info.Defs[x.Name].Type().(*types.Signature))
		case *ast.FuncLit:
			signatures = append(signatures, info.Types[x].Type.(*types.Signature))
		case *ast.BinaryExpr:
			if x.Op == token.EQL || x.Op == token.NEQ {
				setType(x.X, exprType(x.Y))
				setType(x.Y, exprType(x.X))
			}
		case *ast.AssignStmt:
			if len(x.Lhs) == len(x.Rhs) {
				for i, lhs := range x.Lhs {
					setType(x.Rhs[i], exprType(lhs))
				}
			}
		case *ast.ValueSpec:
			if len(x.Names) == len(x.Values) {
				for i, name := range x.Names {
					setType(x.Values[i], info.ObjectOf(name).Type())
				}
			}
		case *ast.ReturnStmt:
			results := signatures[len(signatures)-1].Results()
			if len(x.Results) == results.Len() {
				for i, result := range x.Results {
					setType(result, results.At(i).Type())
				}
			}
		case *ast.CallExpr:
			findCallNilTypes(x, info, setType)
		case *ast.CompositeLit:
			findLiteralNilTypes(x, info, setType)
		case *ast.SwitchStmt:
			if x.Tag != nil {
				tagType := exprType(x.Tag)
				for _, stmt := range x.Body.List {
					for _, value := range stmt.(*ast.CaseClause).List {
						setType(value, tagType)
					}
				}
			}
		}
		return true
	})
}

// A conversion's argument has the conversion's type.  A call's
// arguments have the types of its parameters.  The signature recorded
// for a builtin, such as 'append', is the one for that call.
func findCallNilTypes(
	call *ast.CallExpr,
	info *types.Info,
	setType func(ast.Expr, types.Type),
) {
	if info.Types[call.Fun].IsType() {
		if len(call.Args) == 1 {
			setType(call.Args[0], info.Types[call].Type)
		}
		return
	}
	funType := info.Types[call.Fun].Type
	if funType == nil {
		return
	}
	signature, isSignature := funType.Underlying().(*types.Signature)
	if !isSignature {
		return
	}
	params := signature.Params()
	for i, arg := range call.Args {
		var paramType types.Type
		if signature.Variadic() && params.Len()-1 <= i {
			paramType = params.At(params.Len() - 1).Type()
			if !call.Ellipsis.IsValid() {
				paramType = paramType.(*types.Slice).Elem()
			}
		} else if i < params.Len() {
			paramType = params.At(i).Type()
		}
		setType(arg, paramType)
	}
}

// A literal's elements have its field or element types.
func findLiteralNilTypes(
	literal *ast.CompositeLit,
	info *types.Info,
	setType func(ast.Expr, types.Type),
) {
	literalType := info.Types[literal].Type
	if literalType == nil {
		return
	}
	switch typ := literalType.Underlying().(type) {
	case *types.Struct:
		for i, elt := range literal.Elts {
			keyValue, isKeyed := elt.(*ast.KeyValueExpr)
			if isKeyed {
				index := structFieldIndex(typ, keyValue.Key.(*ast.Ident).Name)
				setType(keyValue.Value, typ.Field(int(index)).Type())
			} else {
				setType(elt, typ.Field(i).Type())
			}
		}
	case *types.Array:
		setElementNilTypes(literal, typ.Elem(), setType)
	case *types.Slice:
		setElementNilTypes(literal, typ.Elem(), setType)
	}
}

func setElementNilTypes(
	literal *ast.CompositeLit,
	elemType types.Type,
	setType func(ast.Expr, types.Type),
) {
	for _, elt := range literal.Elts {
		keyValue, isKeyed := elt.(*ast.KeyValueExpr)
		if isKeyed {
			elt = keyValue.Value
		}
		setType(elt, elemType)
	}
}

// The value of a 'nil' of type 'typ' is the type's zero value.  The
// only interface type allowed is Go's built-in error (see error.go).
func cpsNil(ident *ast.Ident, env *envT, calls *CallsT) valueT {
	typ := env.nilTypes[ident]
	if typ == nil {
		panic("the type of nil is not known at " + source(ident.Pos()))
	}
	switch typ.Underlying().(type) {
	case *types.Pointer, *types.Slice, *types.Signature:
		return makeExprTypeCall("defaultValue", ident.Pos(), typ, env, calls)[0]
	}
	if IsErrorType(typ) {
		return makeExprTypeCall("defaultValue", ident.Pos(), typ, env, calls)[0]
	}
	panic("nil of type " + typ.String() + " is not supported at " + source(ident.Pos()))
}

// x == nil or x != nil, for a slice x, compares the slice's data
// pointer, slicePointer(x, 0), with nil.  slicePointer takes all of the
// slice's parts.
func cpsSliceNilComparison(x *ast.BinaryExpr, env *envT, calls *CallsT) ([]valueT, bool) {
	if x.Op != token.EQL && x.Op != token.NEQ {
		return nil, false
	}
	slice := x.X
	if env.typeInfo.Types[ast.Unparen(slice)].IsNil() {
		slice = x.Y
	} else if !env.typeInfo.Types[ast.Unparen(x.Y)].IsNil() {
		return nil, false
	}
	sliceType, isSlice := env.typeInfo.Types[slice].Type.Underlying().(*types.Slice)
	if !isSlice {
		return nil, false
	}
	value := cpsArguments([]ast.Expr{slice}, env, calls)[0]
	pointerType := types.NewPointer(sliceType.Elem())
	zero := MakeLiteral(big.NewInt(0), types.Typ[types.Int])
	data := makeExprTypeCall("slicePointer", x.OpPos, pointerType, env, calls, append(value, zero)...)[0].single()
	null := makeExprTypeCall("defaultValue", x.OpPos, pointerType, env, calls)[0].single()
	return makeExprCall(x.Op.String(), x.OpPos, x, env, calls, data, null), true
}
