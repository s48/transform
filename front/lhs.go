// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math/big"

	. "github.com/s48/transform/cps"
)

// Handling the Left-Hand Side of expressions.  For a LHS we may
// either be:
//  - getting the value
//  - setting the value
//  - both, for operators like += and ++

type LhsT interface {
	read(calls *CallsT) valueT
	write(value valueT, calls *CallsT)
	valueType() types.Type
}

// I know of four kinds of LHS expressions: identifiers, index
// expressions (x[y]), star expressions (*x), and field selectors (x.f).
// For identifiers if newOkay is true this is a definition and a new
// variable can be created (I suspect this is a must).  Index expressions
// can be for arrays, slices, strings, and maps.  So far we only handle
// slices and arrays.

func cpsLhs(astNode ast.Expr, newOkay bool, env *envT, calls *CallsT) LhsT {
	astNode = ast.Unparen(astNode) // remove any parens
	switch x := astNode.(type) {
	case *ast.Ident:
		vars := env.lookupVars(x)
		isNew := false
		if vars == nil {
			if !newOkay {
				panic(fmt.Sprintf("unbound variable %s", x.Name))
			}
			vars = env.bindLocalVar(x)
			isNew = true
		}
		if len(vars) == 1 {
			if IsPackageVar(vars[0]) {
				return packageVarLhs(env, vars[0], x.NamePos, calls)
			} else {
				return localVarLhs(env, vars[0], x.NamePos, isNew)
			}
		}
		parts := make([]LhsT, len(vars))
		for i, vart := range vars {
			parts[i] = localVarLhs(env, vart, x.NamePos, isNew)
		}
		return &partsLhsT{parts, env.frontEnd.TypesInfo.ObjectOf(x).Type()}
	case *ast.IndexExpr:
		// The indexed value's parts, followed by the index.
		args := cpsArguments([]ast.Expr{x.X, x.Index}, env, calls)
		xValue := args[0]
		xType := env.frontEnd.TypesInfo.Types[x.X].Type
		if len(xValue) == 1 {
			xValue[0], xType = derefArrayPointer(xValue[0], xType, calls)
		}
		var indexPrimop string
		var elemType types.Type
		switch xType := xType.Underlying().(type) {
		case *types.Slice:
			indexPrimop = "sliceIndex"
			elemType = xType.Elem()
		case *types.Array:
			indexPrimop = "arrayIndex"
			elemType = xType.Elem()
		case *types.Basic:
			// A string's bytes are indexed like a slice's elements.  The
			// type checker has made sure that they are only read.
			if xType.Info()&types.IsString == 0 {
				panic(fmt.Sprintf("indexing a %s is not supported at %s", xType,
					source(astNode.Pos())))
			}
			indexPrimop = "sliceIndex"
			elemType = types.Typ[types.Byte]
		default:
			panic(fmt.Sprintf("Indexed LHS of unexpected type '%s' at %s",
				xType,
				source(astNode.Pos())))
		}
		// An aggregate element is stored in place, so its address is
		// its value; see PointerLhsT.
		readPrimop := "pointerRef"
		pointerType := types.Type(types.NewPointer(elemType))
		if isAggregateType(elemType) {
			readPrimop = ""
			pointerType = elemType
		}
		pointerVar := MakeVariable("v", pointerType)
		calls.AddPrimopVarsCall(indexPrimop, []*VariableT{pointerVar},
			append(xValue, args[1].single())...)
		calls.SetLastSource(x.Lbrack)
		return &PointerLhsT{env, readPrimop, "pointerSet", pointerVar,
			x.Lbrack, false}
	case *ast.SelectorExpr:
		if isQualifiedIdent(x, env) {
			// A variable of another package.
			return cpsLhs(x.Sel, false, env, calls)
		}
		return cpsFieldLhs(x, env, calls)
	case *ast.StarExpr:
		pointer := cpsExpr(x.X, env, calls)[0].single()
		pointerType := env.frontEnd.TypesInfo.Types[x.X].Type
		valueType := pointerType.Underlying().(*types.Pointer).Elem()
		if isAggregateType(valueType) {
			// See the R-value case in cpsExpr.
			valueVar := MakeVariable("v", valueType)
			calls.BuildVarCall("pointerToAggregate", valueVar, pointer)
			calls.SetLastSource(x.Star)
			return &PointerLhsT{env, "", "pointerSet", valueVar, x.Star, false}
		}
		pointerVar := MakeVariable("v", pointerType)
		calls.BuildVarCall("let", pointerVar, pointer)
		return &PointerLhsT{env, "pointerRef", "pointerSet", pointerVar,
			x.Star, false}
	default:
		panic(fmt.Sprintf("unrecognized LHS %T %+v", astNode, astNode))
	}
}

// x.f, where 'x' is a struct or a pointer to one.  The selection's
// index path goes through any embedded fields, and a pointer, either
// 'x' or an embedded pointer field, is followed automatically.  Each
// step is fieldPointer(struct, i), giving the field's address, which
// for an aggregate field is its value.
func cpsFieldLhs(x *ast.SelectorExpr, env *envT, calls *CallsT) LhsT {
	selection := env.frontEnd.TypesInfo.Selections[x]
	if selection == nil || selection.Kind() != types.FieldVal {
		panic(fmt.Sprintf("unsupported selector expression at %s", source(x.Pos())))
	}
	value := cpsArguments([]ast.Expr{x.X}, env, calls)[0].single()
	return cpsFieldPath(env, value, env.frontEnd.TypesInfo.Types[x.X].Type,
		selection.Index(), x.Sel.Pos(), calls)
}

// The L-value at the end of a path of field indexes starting from
// 'value', of type 'typ'.
func cpsFieldPath(
	env *envT,
	value NodeT,
	typ types.Type,
	path []int,
	pos token.Pos,
	calls *CallsT,
) LhsT {
	for i, fieldIndex := range path {
		pointer, isPointer := typ.Underlying().(*types.Pointer)
		if isPointer {
			typ = pointer.Elem()
			structVar := calls.BuildCall("pointerToAggregate", "v", typ, value)
			calls.SetLastSource(pos)
			value = MakeReferenceNode(structVar)
		}
		fieldType := typ.Underlying().(*types.Struct).Field(fieldIndex).Type()
		index := MakeLiteral(big.NewInt(int64(fieldIndex)), types.Typ[types.Int])
		readPrimop := "pointerRef"
		pointerType := types.Type(types.NewPointer(fieldType))
		if isAggregateType(fieldType) {
			readPrimop = ""
			pointerType = fieldType
		}
		pointerVar := MakeVariable("v", pointerType)
		calls.BuildVarCall("fieldPointer", pointerVar, value, index)
		calls.SetLastSource(pos)
		lhs := &PointerLhsT{env, readPrimop, "pointerSet", pointerVar, pos, false}
		if i == len(path)-1 {
			return lhs
		}
		value, typ = lhs.read(calls).single(), fieldType
	}
	panic("empty selection path")
}

// The location of the package variable 'vart'.
func packageVarLhs(
	env *envT,
	vart *VariableT,
	pos token.Pos,
	calls *CallsT,
) *PointerLhsT {
	if isAggregateType(vart.Type) {
		address := calls.BuildCall("packageAddress", vart.Name, vart.Type, vart)
		calls.SetLastSource(pos)
		return &PointerLhsT{env, "", "", address, pos, false}
	}
	address := calls.BuildCall("packageAddress", vart.Name,
		types.NewPointer(vart.Type), vart)
	calls.SetLastSource(pos)
	return &PointerLhsT{env, "pointerRef", "pointerSet", address, pos, false}
}

func assignCells(
	lhss []ast.Expr,
	values []valueT,
	newOkay bool,
	env *envT,
	calls *CallsT,
) {
	if len(lhss) != len(values) {
		panic(fmt.Sprintf("wrong number of values in assignment %d != %d", len(lhss),
			len(values)))
	}
	for i, lhs := range lhss {
		switch x := lhs.(type) {
		case *ast.Ident:
			if x.Name == "_" {
				EraseAll(values[i])
				continue
			}
		}
		cpsLhs(lhs, newOkay, env, calls).write(values[i], calls)
	}
}

// The location of the local variable 'vart', which is a cell, or, for
// an aggregate, the aggregate's value.
func localVarLhs(env *envT, vart *VariableT, pos token.Pos, isNew bool) LhsT {
	if IsCellVariable(vart) {
		return &PointerLhsT{env, "cellRef", "cellSet", vart, pos, isNew}
	} else if isAggregateType(vart.Type) {
		// The variable is the aggregate's value; see bindLocalVar.
		return &PointerLhsT{env, "", "", vart, pos, isNew}
	} else {
		panic("non-cell variable in LHS")
	}
}

// The location of a local variable of a type with several parts, each
// of which has its own location (see bindLocalVar).
type partsLhsT struct {
	parts []LhsT
	typ   types.Type
}

func (lhs *partsLhsT) read(calls *CallsT) valueT {
	value := make(valueT, len(lhs.parts))
	for i, part := range lhs.parts {
		value[i] = part.read(calls).single()
	}
	return value
}

func (lhs *partsLhsT) write(value valueT, calls *CallsT) {
	for i, part := range lhs.parts {
		part.write(valueT{value[i]}, calls)
	}
}

func (lhs *partsLhsT) valueType() types.Type {
	return lhs.typ
}

// An LHS where the location is a single variable, which so
// far is all of them.
//
// Aggregates (arrays and structs) are values in Go, but an aggregate
// value here is a reference to its data, so they are copied when
// stored.  Reading an aggregate gives a reference to it where it is,
// without copying it.  For a part of an aggregate that is itself an
// aggregate (a[i] when 'a' is an array of arrays) the reference is the
// part's address, which is what lets a[i][j] be an L-value.  Writing
// an aggregate copies it, into the one already in the location, or,
// for a new variable, into a new one.  A value with several parts is
// read with one output for each part, and written with one input for
// each.
type PointerLhsT struct {
	env         *envT
	readPrimop  string // "" if 'pointer' is the value, for an aggregate part
	writePrimop string
	pointer     *VariableT
	source      token.Pos
	isNew       bool // the location is a variable being defined
}

func (lhs *PointerLhsT) read(calls *CallsT) valueT {
	node := MakeReferenceNode(lhs.pointer)
	if lhs.readPrimop == "" {
		return valueT{node}
	}
	valueVars := lhs.env.makePartVars(lhs.pointer.Name, lhs.valueType())
	calls.AddPrimopVarsCall(lhs.readPrimop, valueVars, node)
	calls.SetLastSource(lhs.source)
	return references(valueVars)
}

func (lhs *PointerLhsT) write(value valueT, calls *CallsT) {
	if isAggregateType(lhs.valueType()) {
		node := value.single()
		if lhs.isNew {
			// A new aggregate variable, bound to a copy.
			node = freshAggregateCopy(node, lhs.valueType(), calls)
			calls.BuildVarCall("let", lhs.pointer, node)
			return
		} else {
			calls.BuildNoOutputCall("copyAggregate", lhs.read(calls).single(), node)
			calls.SetLastSource(lhs.source)
			return
		}
	}
	calls.BuildNoOutputCall(lhs.writePrimop,
		append([]any{lhs.pointer}, anyNodes(value)...)...)
}

// Arrays and structs.  Slices and strings are not aggregates: a value
// of either is its parts (see FrontEndT.parts), and assigning to one
// replaces them, as for any other value that is not an aggregate.
func isAggregateType(typ types.Type) bool {
	switch typ.Underlying().(type) {
	case *types.Array, *types.Struct:
		return true
	}
	return false
}

// If 'typ' is an aggregate type, returns a copy of 'value' in a new
// one, otherwise returns 'value'.
func freshAggregateCopy(value NodeT, typ types.Type, calls *CallsT) NodeT {
	if !isAggregateType(typ) {
		return value
	}
	copyVar := MakeVariable("v", typ)
	calls.BuildVarCall("new", copyVar)
	calls.BuildNoOutputCall("copyAggregate", copyVar, value)
	return MakeReferenceNode(copyVar)
}

// 'pointer' is a pointer to the value, except for an aggregate part or
// variable, where it is the value itself.
func (lhs *PointerLhsT) valueType() types.Type {
	if lhs.readPrimop == "" {
		return lhs.pointer.Type
	} else {
		return lhs.pointer.Type.(*types.Pointer).Elem()
	}
}
