// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Converting Go ASTs into CPS.  This is far from complete.

package front

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"slices"

	. "github.com/s48/transform/cps"
)

// The values of 'astNode', usually one but more for a call with several
// results, each with its parts.
func cpsExpr(astNode ast.Expr, env *envT, calls *CallsT) []valueT {
	astNode = cleanExpr(astNode, env) // remove any parens or type parameters
	// A constant, such as 5, a constant from another package, or 1<<63,
	// is its value as go/types computed it, with the type go/types gave it.
	typeAndValue := env.frontEnd.TypesInfo.Types[astNode]
	if typeAndValue.IsValue() && typeAndValue.Value != nil {
		return []valueT{env.constantValue(typeAndValue.Value, typeAndValue.Type,
			astNode.Pos(), calls)}
	}
	switch x := astNode.(type) {
	case *ast.Ident:
		return []valueT{cpsIdent(x, false, env, calls)}
	case *ast.CompositeLit:
		return cpsCompositeLit(x, env, calls)
	case *ast.UnaryExpr:
		op := x.Op.String()
		switch op {
		case "!":
			// works as-is
		case "-":
			op = "negate"
		case "^":
			op = "bitwiseNot"
		case "&":
			return cpsAddressOf(x, env, calls)
		default:
			panic(fmt.Sprintf("unrecognized unary operator '%s' at %s", op,
				source(x.Pos())))
		}
		value := cpsArguments([]ast.Expr{x.X}, env, calls)[0].single()
		return makeExprCall(op, x.OpPos, x, env, calls, value)
	case *ast.BinaryExpr:
		if x.Op.String() == "&&" || x.Op.String() == "||" {
			return cpsAndOrExpr(x, env, calls)
		} else if x.Op.String() == "<=" || x.Op.String() == ">" {
			primop := ">="
			if x.Op.String() == ">" {
				primop = "<"
			}
			inputs := cpsArguments([]ast.Expr{x.Y, x.X}, env, calls)
			return makeExprCall(primop, x.OpPos, x, env, calls, flatten(inputs)...)
		} else {
			results, isSliceNil := cpsSliceNilComparison(x, env, calls)
			if isSliceNil {
				return results
			}
			inputs := cpsArguments([]ast.Expr{x.X, x.Y}, env, calls)
			primop := binaryPrimop(x.Op.String(),
				env.frontEnd.TypesInfo.Types[x.X].Type)
			return makeExprCall(primop, x.OpPos, x, env, calls, flatten(inputs)...)
		}
	case *ast.IndexExpr:
		return []valueT{cpsLhs(x, false, env, calls).read(calls)}
	case *ast.CallExpr:
		return cpsCallExpr(x, env, calls)
	case *ast.ArrayType:
		// The type of the expression is the type expression.
		return []valueT{{MakeLiteral(nil, env.frontEnd.TypesInfo.Types[x].Type)}}
	case *ast.SliceExpr:
		return cpsSliceExpr(x, env, calls)
	case *ast.FuncLit: // .Type *FuncType   .Body *BlockStmt
		return []valueT{{CpsFunc("@", nil, x.Type, x.Body,
			env.frontEnd.TypesInfo.Types[x].Type, env)}}
	case *ast.SelectorExpr:
		if isQualifiedIdent(x, env) {
			// A variable or function of another package.
			return []valueT{cpsIdent(x.Sel, false, env, calls)}
		}
		selection := env.frontEnd.TypesInfo.Selections[x]
		if selection != nil && selection.Kind() == types.FieldVal {
			return []valueT{cpsFieldLhs(x, env, calls).read(calls)}
		}
		if selection != nil && selection.Kind() == types.MethodVal {
			return []valueT{{cpsMethodValue(x, selection, env, calls)}}
		}
		if selection != nil && selection.Kind() == types.MethodExpr {
			return []valueT{{cpsMethodExpr(x, selection, env)}}
		}
		panic(fmt.Sprintf("unhandled selector expression %s", source(x.Pos())))
	case *ast.StarExpr:
		pointer := cpsArguments([]ast.Expr{x.X}, env, calls)[0].single()
		pointerVar := pointer.(*ReferenceNodeT).Variable
		valueType := pointerVar.Type.(*types.Pointer).Elem()
		// A pointer to an aggregate is the aggregate's value (see
		// PointerLhsT), with a different type.
		primop := "pointerRef"
		if isAggregateType(valueType) {
			primop = "pointerToAggregate"
		}
		valueVars := env.makePartVars(pointerVar.Name, valueType)
		calls.AddPrimopVarsCall(primop, valueVars, pointer)
		calls.SetLastSource(x.Star)
		return []valueT{references(valueVars)}
	default:
		panic(fmt.Sprintf("unrecognized expression %T %s", astNode,
			source(astNode.Pos())))
	}
}

// Remove any parens or applications of generics to types.
// If this is a generic being applied to a type we ignore the
// index.  The type checker has already taken it into account.

func cleanExpr(astNode ast.Expr, env *envT) ast.Expr {
	astNode = ast.Unparen(astNode) // remove any parens
	switch x := astNode.(type) {
	case *ast.IndexExpr:
		if env.frontEnd.TypesInfo.Types[x.Index].IsType() {
			return cleanExpr(x.X, env)
		}
	}
	return astNode
}

func cpsIdent(ident *ast.Ident, isCalled bool, env *envT, calls *CallsT) valueT {
	typeAndValue := env.frontEnd.TypesInfo.Types[ident]
	if typeAndValue.IsValue() && typeAndValue.Value != nil {
		return env.constantValue(typeAndValue.Value, typeAndValue.Type,
			ident.Pos(), calls)
	}
	if typeAndValue.IsNil() {
		return cpsNil(ident, env, calls)
	}
	vars := env.lookupVars(ident)
	if vars == nil {
		// It's a Go built-in like 'len', 'make', or 'uint64' (in a
		// cast). We assume it's implemented by a primop.  Uses[ident]
		// is non-nil for source packages (e.g. vpu) and nil for
		// 'len'.  Defs[ident] is also nil for 'len'.  The 'builtin'
		// package has documentation for all of Go's builtin names,
		// but I can't find a programatic list anywhere.
		primop := LookupPrimop(ident.Name)
		if primop == nil {
			panic(fmt.Sprintf("unbound variable %s", ident.Name))
		}
		if !isCalled {
			panic(fmt.Sprintf("primop referenced in non-call position %s",
				ident.Name))
		}
		vart := MakeVariable(ident.Name, typeAndValue.Type, ident.Pos())
		vart.Flags["primop"] = primop
		vars = []*VariableT{vart}
	}
	// A cell may hold several parts (see findAddressTaken), so the
	// number of nodes isn't known in advance.
	value := valueT{}
	for _, vart := range vars {
		env.notePackageRef(vart)
		if IsPackageVar(vart) {
			return packageVarLhs(env, vart, ident.Pos(), calls).read(calls)
		} else if vart.HasFlag(PackageFlag) {
			// A 'func' is referred to directly, whether or not it is being
			// called.
			value = append(value, MakeReferenceNode(vart))
		} else if IsCellVariable(vart) {
			contents := env.makePartVars(vart.Name, CellContentsType(vart))
			calls.AddPrimopVarsCall("cellRef", contents, MakeReferenceNode(vart))
			value = append(value, references(contents)...)
		} else {
			value = append(value, MakeReferenceNode(vart))
		}
	}
	return value
}

// makeLiteral(k, i1, ..., ik, x, ...) where each value 'x' follows the
// path of literal indexes to the element or field it goes in: i1 in the
// literal, i2 in that, and so on.  A key is a field name for a struct
// and a constant index for an array or slice.  An element without a
// key goes in the position after the previous one, or in the first one.
// Elements and fields not given are zero.
//
// A nested literal of an array or struct, which is stored in place, is
// made in place: its elements are values of the outer literal, with
// longer paths.  Other nested literals, such as slices, are made
// separately.  A value with several parts has each part as a value of
// its own, whose path ends with the part's index.
func cpsCompositeLit(x *ast.CompositeLit, env *envT, calls *CallsT) []valueT {
	inputs := []NodeT{}
	cpsLiteralElements(x, []int64{}, &inputs, env, calls)
	return makeExprCall("makeLiteral", x.Lbrace, x, env, calls, inputs...)
}

// Adds the inputs for the elements of 'x', which is at 'path' in the
// literal being made.
func cpsLiteralElements(
	x *ast.CompositeLit,
	path []int64,
	inputs *[]NodeT,
	env *envT,
	calls *CallsT,
) {
	intType := types.Typ[types.Int]
	for _, elt := range literalElts(x, env.frontEnd.TypesInfo) {
		eltPath := append(slices.Clone(path), elt.index)
		nested, isNested := ast.Unparen(elt.value).(*ast.CompositeLit)
		if isNested && isStoredInPlace(env.frontEnd.TypesInfo.Types[nested].Type) {
			cpsLiteralElements(nested, eltPath, inputs, env, calls)
		} else {
			value := cpsArguments([]ast.Expr{elt.value}, env, calls)[0]
			for part, node := range value {
				partPath := eltPath
				if len(value) != 1 {
					partPath = append(slices.Clone(eltPath), int64(part))
				}
				Push(inputs, NodeT(MakeLiteral(big.NewInt(int64(len(partPath))),
					intType)))
				for _, i := range partPath {
					Push(inputs, NodeT(MakeLiteral(big.NewInt(i), intType)))
				}
				Push(inputs, node)
			}
		}
	}
}

// An element of a composite literal and its index: the index of its
// field in a struct, or its index in an array or slice.
type literalEltT struct {
	index int64
	value ast.Expr
}

// The elements of the composite literal 'x' and their indexes.  A key
// is a field name for a struct and a constant index for an array or
// slice.  An element without a key goes in the position after the
// previous one, or in the first one.
func literalElts(x *ast.CompositeLit, info *types.Info) []literalEltT {
	structType, isStruct := info.Types[x].Type.Underlying().(*types.Struct)
	elts := make([]literalEltT, len(x.Elts))
	index := int64(0)
	for i, elt := range x.Elts {
		keyValue, isKeyed := elt.(*ast.KeyValueExpr)
		if isKeyed {
			elt = keyValue.Value
			if isStruct {
				index = structFieldIndex(structType, keyValue.Key.(*ast.Ident).Name)
			} else {
				key := info.Types[keyValue.Key].Value
				index, _ = constant.Int64Val(constant.ToInt(key))
			}
		}
		elts[i] = literalEltT{index, elt}
		index += 1
	}
	return elts
}

// Arrays and structs are stored in place.  A slice's elements are in a
// separate array.
func isStoredInPlace(typ types.Type) bool {
	switch typ.Underlying().(type) {
	case *types.Array, *types.Struct:
		return true
	}
	return false
}

func structFieldIndex(structType *types.Struct, name string) int64 {
	for i := range structType.NumFields() {
		if structType.Field(i).Name() == name {
			return int64(i)
		}
	}
	panic(fmt.Sprintf("struct %s has no field %s", structType, name))
}

// Whether 'x' is a qualified identifier, pkg.Name, which names something
// in another package.
func isQualifiedIdent(x *ast.SelectorExpr, env *envT) bool {
	ident, isIdent := x.X.(*ast.Ident)
	if !isIdent {
		return false
	}
	_, isPackage := env.frontEnd.TypesInfo.Uses[ident].(*types.PkgName)
	return isPackage
}

// &X is the location that cpsLhs(X) reads and writes.  An aggregate's
// location is its data, which is also its value (see PointerLhsT), so
// only the type changes.

func cpsAddressOf(x *ast.UnaryExpr, env *envT, calls *CallsT) []valueT {
	operand := ast.Unparen(x.X)
	operandType := env.frontEnd.TypesInfo.Types[operand].Type
	literal, isLiteral := operand.(*ast.CompositeLit)
	if isLiteral {
		// &T{...} is a pointer to a new T.  The literal is newly
		// made each time it is evaluated, and an aggregate's
		// value is its data.  A slice's value is a pointer to
		// its record, not a location, so it is put in a new cell.
		value := cpsCompositeLit(literal, env, calls)[0]
		if !isAggregateType(operandType) {
			cell := calls.BuildCall("makeCell", "v", types.NewPointer(operandType))
			calls.SetLastSource(x.OpPos)
			calls.BuildNoOutputCall("cellSet",
				append([]any{cell}, anyNodes(value)...)...)
			return []valueT{{MakeReferenceNode(cell)}}
		}
		pointerVar := calls.BuildCall("aggregateToPointer", "v",
			types.NewPointer(operandType), value.single())
		calls.SetLastSource(x.OpPos)
		return []valueT{{MakeReferenceNode(pointerVar)}}
	}
	if isAggregateType(operandType) {
		value := cpsLhs(operand, false, env, calls).read(calls).single()
		pointerVar := calls.BuildCall("aggregateToPointer", "v",
			types.NewPointer(operandType), value)
		calls.SetLastSource(x.OpPos)
		return []valueT{{MakeReferenceNode(pointerVar)}}
	}
	switch operand := operand.(type) {
	case *ast.Ident:
		vars := env.lookupVars(operand)
		if len(vars) == 1 && IsCellVariable(vars[0]) {
			return []valueT{{MakeReferenceNode(vars[0])}}
		}
		if len(vars) == 1 && IsPackageVar(vars[0]) {
			lhs := packageVarLhs(env, vars[0], x.OpPos, calls)
			return []valueT{{MakeReferenceNode(lhs.pointer)}}
		}
	case *ast.IndexExpr, *ast.StarExpr, *ast.SelectorExpr:
		lhs := cpsLhs(operand, false, env, calls).(*PointerLhsT)
		return []valueT{{MakeReferenceNode(lhs.pointer)}}
	}
	panic(fmt.Sprintf("taking the address of %T is not supported at %s",
		operand, source(x.OpPos)))
}

// && and || require conditionals because the second argument is
// evaluated only if the first is true (&&) or false (||).

func cpsAndOrExpr(binaryExpr *ast.BinaryExpr, env *envT, calls *CallsT) []valueT {
	joinVar := MakeVariable("join", nil)
	valueVar := MakeVariable("v", types.Typ[types.Bool])
	joinLambda := MakeLambda("c", JumpLambda, []*VariableT{valueVar})
	calls.BuildVarCall("let", joinVar, joinLambda)

	secondIfTrue := makeBoolJump(joinVar, true)
	secondIfFalse := makeBoolJump(joinVar, false)
	secondIf := MakeCalls()
	xCond := cpsExpr(binaryExpr.X, env, calls)[0].single()
	yCond := cpsExpr(binaryExpr.Y, env, secondIf)[0].single()

	makeIf(yCond, secondIfTrue, secondIfFalse, nil, binaryExpr.OpPos, secondIf)

	if binaryExpr.Op.String() == "&&" {
		ifFalse := makeBoolJump(joinVar, false)
		makeIf(xCond, secondIf, ifFalse, nil, binaryExpr.OpPos, calls)
	} else {
		ifTrue := makeBoolJump(joinVar, true)
		makeIf(xCond, ifTrue, secondIf, nil, binaryExpr.OpPos, calls)
	}
	calls.SetLast(joinLambda)
	return []valueT{{MakeReferenceNode(valueVar)}}
}

func cpsSliceExpr(x *ast.SliceExpr, env *envT, calls *CallsT) []valueT {
	// slice(x, low, high, max), with the defaults filled in, where x
	// is all of the parts of the value being sliced.  The back end
	// checks the bounds.
	value := cpsArguments([]ast.Expr{x.X}, env, calls)[0]
	valueType := env.frontEnd.TypesInfo.Types[x.X].Type
	if len(value) == 1 {
		value[0], valueType = derefArrayPointer(value[0], valueType, calls)
	}
	copies := func() []NodeT { return Map(CopyNodeTree, value) }
	intType := types.Typ[types.Int]
	var length, capacity func() NodeT
	switch valueType := valueType.Underlying().(type) {
	case *types.Array:
		length = func() NodeT {
			return MakeLiteral(big.NewInt(valueType.Len()), intType)
		}
		capacity = length
	case *types.Slice:
		length = func() NodeT {
			return makeExprTypeCall("len", x.Rbrack, intType, env, calls, copies()...)[0].single()
		}
		capacity = func() NodeT {
			return makeExprTypeCall("cap", x.Rbrack, intType, env, calls, copies()...)[0].single()
		}
	case *types.Basic:
		// A string has no capacity, and no 'max' (s[i:j:k] is not
		// allowed), so its length is used.
		if valueType.Info()&types.IsString == 0 {
			panic(fmt.Sprintf("slicing a %s is not supported at %s", valueType,
				source(x.Pos())))
		}
		length = func() NodeT {
			return makeExprTypeCall("len", x.Rbrack, intType, env, calls, copies()...)[0].single()
		}
		capacity = length
	default:
		panic(fmt.Sprintf("slicing a %s is not supported at %s", valueType,
			source(x.Pos())))
	}
	bound := func(expr ast.Expr, missing func() NodeT) NodeT {
		if expr == nil {
			return missing()
		}
		return cpsArguments([]ast.Expr{expr}, env, calls)[0].single()
	}
	low := bound(x.Low, func() NodeT { return MakeLiteral(big.NewInt(0), intType) })
	high := bound(x.High, length)
	max := bound(x.Max, capacity)
	return makeExprCall("slice", x.Lbrack, x, env, calls,
		append(value, low, high, max)...)
}

// A call has a value for each of its results, each with its parts.  Its
// arguments are the parts of its argument values, in order.
func cpsCallExpr(callExpr *ast.CallExpr, env *envT, calls *CallsT) []valueT {
	// A call with a constant value, such as len(a) for an array 'a',
	// does not evaluate its arguments.
	typeAndValue := env.frontEnd.TypesInfo.Types[callExpr]
	if typeAndValue.Value != nil {
		return []valueT{env.constantValue(typeAndValue.Value, typeAndValue.Type,
			callExpr.Pos(), calls)}
	}
	if env.frontEnd.TypesInfo.Types[callExpr.Fun].IsType() {
		return cpsConversion(callExpr, env, calls)
	}
	length, isArrayLength := arrayLength(callExpr, env)
	if isArrayLength {
		// The argument contains a call, so it is evaluated for that.
		EraseAll(cpsExpr(callExpr.Args[0], env, calls)[0])
		return []valueT{{MakeLiteral(big.NewInt(length), types.Typ[types.Int])}}
	}
	// The called expression, including a method's receiver, comes first,
	// as any calls in it are before those in the arguments.
	fun, object, adjustment := cpsCalledExpr(callExpr.Fun, env, calls)
	args := cpsArguments(callExpr.Args, env, calls)
	isMethodCall := object != nil
	if isMethodCall {
		args = append([]valueT{object}, args...)
	} else {
		x, selection := methodExprSelection(callExpr.Fun, env)
		if selection != nil {
			// T.m(x, ...), whose first argument is the receiver.
			args[0], adjustment =
				methodReceiver(env, args[0], selection.Recv(), selection, true,
					x.Sel.Pos(), calls)
			isMethodCall = true
		}
	}
	var resultTypes []types.Type
	switch resultType := env.frontEnd.TypesInfo.Types[callExpr].Type.(type) {
	case *types.Tuple:
		for i := range resultType.Len() {
			resultTypes = append(resultTypes, resultType.At(i).Type())
		}
	default:
		resultTypes = []types.Type{resultType}
	}
	resultVars := []*VariableT{}
	results := make([]valueT, len(resultTypes))
	for i, typ := range resultTypes {
		vars := env.makePartVars("v", typ)
		resultVars = append(resultVars, vars...)
		results[i] = references(vars)
	}
	var primop any
	funRef, isRef := fun.(*ReferenceNodeT)
	if isRef {
		primop = funRef.Variable.Flags["primop"]
	}
	inputs := flatten(args)
	if primop == nil && isVariadicCall(callExpr, env) {
		panic("a call to a variadic function is not supported at " +
			source(callExpr.Lparen))
	}
	if primop != nil {
		// nothing to do
	} else if isMethodCall {
		inputs = append([]NodeT{fun, MakeReceiverAdjustment(adjustment)}, inputs...)
		primop = LookupPrimop("methodCall")
	} else {
		inputs = append([]NodeT{fun}, inputs...)
		primop = LookupPrimop("procCall")
	}
	calls.AddCall(primop.(PrimopT), resultVars, inputs)
	calls.SetLastSource(callExpr.Lparen)
	return results
}

// Whether 'callExpr' calls a variadic function or method with separate
// arguments for the variadic parameter, which is not supported, as they
// are not put in a slice.  A call f(..., s...) passes the slice 's'
// itself, as any other argument is passed.
func isVariadicCall(callExpr *ast.CallExpr, env *envT) bool {
	signature, isSignature := env.frontEnd.TypesInfo.Types[callExpr.Fun].Type.Underlying().(*types.Signature)
	return isSignature && signature.Variadic() && !callExpr.Ellipsis.IsValid()
}

// T(x), converting x to type T.  Conversions between integer types use
// the primop named for the target's underlying type, such as "int8", so
// a named type, or an alias such as byte, is converted like its
// underlying type, and the result has the target type.  string(b) and
// []byte(s), for a []byte b and a string s, copy the bytes, with
// bytesToString and stringToBytes.  Converting a string to another
// string type changes only its type.  T(nil) is the nil of type T, which
// findNilTypes gives the 'nil'.  [N]T(s), for a slice s, copies s's
// first N elements into a new array with sliceToArray.  Other
// conversions are not supported.
func cpsConversion(callExpr *ast.CallExpr, env *envT, calls *CallsT) []valueT {
	target := env.frontEnd.TypesInfo.Types[callExpr].Type
	valueType := env.frontEnd.TypesInfo.Types[callExpr.Args[0]].Type
	unsupported := func() {
		panic(fmt.Sprintf("conversion from %s to %s is not supported at %s",
			valueType, target, source(callExpr.Pos())))
	}
	// Changing only the type: a 'let' of the value's parts to new
	// variables, of the parts of the target type.
	retype := func(value valueT) []valueT {
		results := env.makePartVars("v", target)
		calls.AddPrimopVarsCall("let", results, value...)
		return []valueT{references(results)}
	}
	if env.frontEnd.TypesInfo.Types[callExpr.Args[0]].IsNil() {
		return retype(cpsArguments(callExpr.Args, env, calls)[0])
	}
	_, isArray := target.Underlying().(*types.Array)
	_, isSlice := valueType.Underlying().(*types.Slice)
	if isArray && isSlice {
		value := cpsArguments(callExpr.Args, env, calls)[0]
		return makeExprCall("sliceToArray", callExpr.Lparen, callExpr, env, calls,
			value...)
	}
	if isStringType(target) || isStringType(valueType) {
		value := cpsArguments(callExpr.Args, env, calls)[0]
		if isStringType(target) && isStringType(valueType) {
			return retype(value)
		} else if isStringType(target) && isByteSlice(valueType) {
			return makeExprCall("bytesToString", callExpr.Lparen, callExpr, env,
				calls, value...)
		} else if isByteSlice(target) && isStringType(valueType) {
			return makeExprCall("stringToBytes", callExpr.Lparen, callExpr, env,
				calls, value...)
		}
		unsupported()
	}
	basic, isBasic := target.Underlying().(*types.Basic)
	if !isBasic {
		unsupported()
	}
	value := cpsArguments(callExpr.Args, env, calls)[0].single()
	// byte and rune are aliases for uint8 and int32, and go/types gives
	// their types their own names.
	primop := types.Typ[basic.Kind()].Name()
	return makeExprCall(primop, callExpr.Lparen, callExpr, env, calls, value)
}

func isStringType(typ types.Type) bool {
	basic, isBasic := typ.Underlying().(*types.Basic)
	return isBasic && basic.Info()&types.IsString != 0
}

// Whether 'typ' is a slice of bytes, which may have named types.
func isByteSlice(typ types.Type) bool {
	slice, isSlice := typ.Underlying().(*types.Slice)
	if !isSlice {
		return false
	}
	elem, isBasic := slice.Elem().Underlying().(*types.Basic)
	return isBasic && elem.Kind() == types.Byte
}

// Whether 'expr' is a call to the builtin panic.
func isPanicCall(expr ast.Expr, env *envT) bool {
	call, isCall := ast.Unparen(expr).(*ast.CallExpr)
	if !isCall {
		return false
	}
	ident, isIdent := ast.Unparen(call.Fun).(*ast.Ident)
	if !isIdent {
		return false
	}
	builtin, isBuiltin := env.frontEnd.TypesInfo.Uses[ident].(*types.Builtin)
	return isBuiltin && builtin.Name() == "panic"
}

// If this is a call to the builtin len or cap on an array or a pointer
// to an array, returns the array's length.
func arrayLength(callExpr *ast.CallExpr, env *envT) (int64, bool) {
	ident, isIdent := ast.Unparen(callExpr.Fun).(*ast.Ident)
	if !isIdent {
		return 0, false
	}
	builtin, isBuiltin := env.frontEnd.TypesInfo.Uses[ident].(*types.Builtin)
	if !isBuiltin || (builtin.Name() != "len" && builtin.Name() != "cap") {
		return 0, false
	}
	typ := env.frontEnd.TypesInfo.Types[callExpr.Args[0]].Type
	elem, isPointer := arrayPointerElem(typ)
	if isPointer {
		typ = elem
	}
	array, isArray := typ.Underlying().(*types.Array)
	if !isArray {
		return 0, false
	}
	return array.Len(), true
}

// Go lets a pointer to an array stand for the array when indexing,
// slicing, ranging, and in len and cap.  (Pointers to other types
// can't be used this way, as slices, maps, and strings already refer
// to their data.)  Returns the array type if 'typ' is a pointer to an
// array.
func arrayPointerElem(typ types.Type) (types.Type, bool) {
	pointer, isPointer := typ.Underlying().(*types.Pointer)
	if !isPointer {
		return nil, false
	}
	_, isArray := pointer.Elem().Underlying().(*types.Array)
	return pointer.Elem(), isArray
}

// If 'value', of type 'typ', is a pointer to an array, returns the
// array and its type.  Otherwise returns 'value' and 'typ'.
func derefArrayPointer(
	value NodeT,
	typ types.Type,
	calls *CallsT,
) (NodeT, types.Type) {
	elem, isPointer := arrayPointerElem(typ)
	if !isPointer {
		return value, typ
	}
	arrayVar := calls.BuildCall("pointerToAggregate", "v", elem, value)
	return MakeReferenceNode(arrayVar), elem
}

// The called procedure, and, for a method call, the receiver and how
// the call must adjust it (see methodReceiver).
func cpsCalledExpr(
	expr ast.Expr,
	env *envT,
	calls *CallsT,
) (NodeT, valueT, ReceiverAdjustmentT) {
	expr = cleanExpr(expr, env) // remove any parens or type parameters
	switch x := expr.(type) {
	case *ast.Ident:
		return cpsIdent(x, true, env, calls).single(), nil, ReceiverAsIs
	case *ast.SelectorExpr:
		selection := env.frontEnd.TypesInfo.Selections[x]
		if selection != nil {
			switch selection.Kind() {
			case types.FieldVal:
				// calling a function stored in a field
				return cpsExpr(expr, env, calls)[0].single(), nil, ReceiverAsIs
			case types.MethodVal:
				return cpsMethodCall(x, selection, true, env, calls)
			case types.MethodExpr:
				// T.m(x, ...), whose receiver, x, cpsCallExpr adjusts.
				return MakeReferenceNode(methodVar(x, selection, env)), nil,
					ReceiverAsIs
			}
		}
		// go/types records a selection for every selector expression
		// other than a qualified identifier, pkg.Name, so this is one,
		// naming a function or variable of another package.
		if !isQualifiedIdent(x, env) {
			panic(fmt.Sprintf("unrecognized called selector expression at %s",
				source(x.Pos())))
		}
		return cpsIdent(x.Sel, true, env, calls).single(), nil, ReceiverAsIs
	}
	return cpsExpr(expr, env, calls)[0].single(), nil, ReceiverAsIs
}

// If 'expr' is a method expression, T.m, it and its selection, and
// otherwise nil.
func methodExprSelection(
	expr ast.Expr,
	env *envT,
) (*ast.SelectorExpr, *types.Selection) {
	x, isSelector := cleanExpr(expr, env).(*ast.SelectorExpr)
	if !isSelector {
		return nil, nil
	}
	selection := env.frontEnd.TypesInfo.Selections[x]
	if selection == nil || selection.Kind() != types.MethodExpr {
		return nil, nil
	}
	return x, selection
}

// The variable of the method that 'selection', from 'x', selects.
func methodVar(
	x *ast.SelectorExpr,
	selection *types.Selection,
	env *envT,
) *VariableT {
	method := selection.Obj().(*types.Func)
	vart := env.lookupObj(method.Origin())
	if vart == nil {
		panic(fmt.Sprintf("no binding for method %s", x.Sel.Name))
	}
	env.notePackageRef(vart)
	return vart
}

// x.m(...), where 'm' is a method of x's type, or of the type of a field
// embedded in it.  The method is a procedure whose first argument is
// the receiver, which is returned along with the procedure and, if
// 'inCall' is true, how the call must adjust the receiver (see
// methodReceiver).
func cpsMethodCall(
	x *ast.SelectorExpr,
	selection *types.Selection,
	inCall bool,
	env *envT,
	calls *CallsT,
) (NodeT, valueT, ReceiverAdjustmentT) {
	if IsErrorType(env.frontEnd.TypesInfo.Types[x.X].Type) {
		fun, receiver := cpsErrorMethodCall(x, selection, env, calls)
		return fun, receiver, ReceiverAsIs
	}
	receiver := cpsArguments([]ast.Expr{x.X}, env, calls)[0]
	typ := env.frontEnd.TypesInfo.Types[x.X].Type
	receiver, adjustment := methodReceiver(env, receiver, typ, selection, inCall,
		x.Sel.Pos(), calls)
	return MakeReferenceNode(methodVar(x, selection, env)), receiver, adjustment
}

// How a methodCall changes its receiver to the method's receiver type.
// The back end provides methodCall, which is a procedure call whose
// inputs are the method, the adjustment, as a literal, the receiver, and
// the other arguments.
type ReceiverAdjustmentT int

const (
	ReceiverAsIs        ReceiverAdjustmentT = iota
	ReceiverAddress                         // &x, for an aggregate receiver x
	ReceiverDereference                     // *p, for a pointer receiver p
)

// The literal for a methodCall's adjustment input.
func MakeReceiverAdjustment(adjustment ReceiverAdjustmentT) *LiteralNodeT {
	return MakeLiteral(int64(adjustment), types.Typ[types.Int])
}

// The adjustment that 'call', a methodCall, makes to its receiver.
func ReceiverAdjustment(call *CallNodeT) ReceiverAdjustmentT {
	value, _ := constant.Int64Val(call.Inputs[1].(*LiteralNodeT).Constant())
	return ReceiverAdjustmentT(value)
}

// Returns the receiver for the method that 'selection' selects from
// 'receiver', of type 'typ'.  It is reached through the embedded fields
// on the selection's path, and then has its address taken, or a pointer
// followed, to match the method's receiver type.  If 'inCall' is true,
// taking the address or following the pointer is left to the call
// (see ReceiverAdjustmentT), and how is returned.  Otherwise, and when
// the pointer is to something other than an aggregate, which is not just
// a change of type, it is done here.
func methodReceiver(
	env *envT,
	receiver valueT,
	typ types.Type,
	selection *types.Selection,
	inCall bool,
	pos token.Pos,
	calls *CallsT,
) (valueT, ReceiverAdjustmentT) {
	path := selection.Index()
	if 1 < len(path) {
		lhs := cpsFieldPath(env, receiver.single(), typ, path[:len(path)-1],
			pos, calls)
		receiver, typ = lhs.read(calls), lhs.valueType()
	}
	adjustment := receiverAdjustment(typ, selection, pos)
	if inCall && adjustment == ReceiverDereference &&
		!isAggregateType(typ.Underlying().(*types.Pointer).Elem()) {
		inCall = false
	}
	if inCall {
		return receiver, adjustment
	}
	switch adjustment {
	case ReceiverAddress:
		// Make the implicit conversion to a pointer explict.
		recvType := selection.Obj().(*types.Func).Signature().Recv().Type()
		pointerVar := calls.BuildCall("aggregateToPointer", "v", recvType,
			receiver.single())
		calls.SetLastSource(pos)
		receiver = valueT{MakeReferenceNode(pointerVar)}
	case ReceiverDereference:
		pointer := typ.Underlying().(*types.Pointer)
		primop := "pointerRef"
		if isAggregateType(pointer.Elem()) {
			primop = "pointerToAggregate"
		}
		valueVars := env.makePartVars("v", pointer.Elem())
		calls.AddPrimopVarsCall(primop, valueVars, receiver.single())
		receiver = references(valueVars)
		calls.SetLastSource(pos)
	}
	return receiver, ReceiverAsIs
}

// How a receiver of type 'typ' is changed to the receiver type of the
// method that 'selection' selects.
func receiverAdjustment(
	typ types.Type,
	selection *types.Selection,
	pos token.Pos,
) ReceiverAdjustmentT {
	recvType := selection.Obj().(*types.Func).Signature().Recv().Type()
	_, wantPointer := recvType.(*types.Pointer)
	_, havePointer := typ.Underlying().(*types.Pointer)
	if havePointer == wantPointer {
		return ReceiverAsIs
	} else if wantPointer {
		// We (should) have an aggregate.
		if !isAggregateType(typ) {
			panic(fmt.Sprintf(
				"pointer methods of non-struct types are not supported at %s",
				source(pos)))
		}
		return ReceiverAddress
	}
	return ReceiverDereference
}

// x.m, not called, is methodValue(m, x), a procedure that calls the
// method with x's value at this point as its receiver.  An aggregate
// receiver is copied, as later changes to x do not change the
// receiver.  methodValue's simplifier turns calls to it into calls to
// the method.  A receiver with several parts, such as a string or a
// slice, is not supported.
func cpsMethodValue(
	x *ast.SelectorExpr,
	selection *types.Selection,
	env *envT,
	calls *CallsT,
) NodeT {
	fun, receiverValue, _ := cpsMethodCall(x, selection, false, env, calls)
	if len(receiverValue) != 1 {
		panic(fmt.Sprintf(
			"method values of strings and slices are not supported at %s",
			source(x.Pos())))
	}
	receiver := receiverValue.single()
	receiver = freshAggregateCopy(receiver,
		receiver.(*ReferenceNodeT).Variable.Type, calls)
	value := calls.BuildCall("methodValue", x.Sel.Name, selection.Type(), fun,
		receiver)
	calls.SetLastSource(x.Sel.Pos())
	return MakeReferenceNode(value)
}

// T.m, not called, is a procedure whose first parameter is the
// receiver.  It is a package procedure, made the first time it is
// needed, that gets the method's receiver from its first parameter and
// calls the method.  (A call T.m(x, ...) calls the method directly; see
// cpsCallExpr.)  This adjusts the receiver when the method is promoted
// from an embedded field, or T is a pointer type and the method's
// receiver is not.  A method itself is never a value, as it takes its
// receiver where a procedure value's closure goes (see
// simplify.SimplifyMethodValue).  The procedure's name is like the expression,
// such as '(T).m' or '(*T).m', which no declared procedure can have.
func cpsMethodExpr(
	x *ast.SelectorExpr,
	selection *types.Selection,
	env *envT,
) NodeT {
	method := selection.Obj().(*types.Func)
	recvName := types.TypeString(selection.Recv(),
		func(*types.Package) string { return "" })
	name := "(" + recvName + ")." + method.Name()
	forwarder := env.forwarders[name]
	if forwarder == nil {
		forwarder = MakeVariable(name, selection.Type())
		// Named for T's package, so that the forwarder's name is the same
		// in every package that uses it.
		forwarder.Flags[PackageFlag] = &PackageBindingT{
			Path: receiverPackagePath(selection.Recv()),
			Name: name,
			Kind: PackageFunction,
		}
		forwarder.Flags[ForwarderFlag] = &ForwarderT{
			Selection: selection,
			Method:    methodVar(x, selection, env),
		}
		env.forwarders[name] = forwarder
	}
	return MakeReferenceNode(forwarder)
}

// Flag on the variables of the forwarders for method expressions used
// as values.  The front end makes only the variables; the back end makes
// the forwarders' code.  The flag's value is a *ForwarderT.
const ForwarderFlag = "forwarder"

// What a back end needs to make a forwarder: the method expression's
// selection and the method's package variable.  The method is called
// only by the forwarder's code, which has no CPS, so the back end must
// keep the method if the forwarder is referred to.
type ForwarderT struct {
	Selection *types.Selection
	Method    *VariableT
}

// The import path of the package that declares 'recv', which is a named
// type or a pointer to one.
func receiverPackagePath(recv types.Type) string {
	pointer, isPointer := recv.(*types.Pointer)
	if isPointer {
		recv = pointer.Elem()
	}
	return recv.(*types.Named).Obj().Pkg().Path()
}

// Create a call to the primop and return a reference node bount to
// the output variable.

func makeExprCall(primop string,
	source token.Pos,
	expr ast.Expr,
	env *envT,
	calls *CallsT,
	inputs ...NodeT,
) []valueT {
	return makeExprTypeCall(primop, source, env.frontEnd.TypesInfo.Types[expr].Type,
		env, calls, inputs...)
}

// The inputs are the parts of the primop's argument values, and the
// result has a variable for each part of 'resultType'.
func makeExprTypeCall(primop string,
	pos token.Pos,
	resultType types.Type,
	env *envT,
	calls *CallsT,
	inputs ...NodeT,
) []valueT {
	results := env.makePartVars("v", resultType)
	calls.AddPrimopVarsCall(primop, results, inputs...)
	calls.SetLastSource(pos)
	return []valueT{references(results)}
}
