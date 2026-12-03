// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package front

import (
	"fmt"
	"go/ast"
	"go/types"

	. "github.com/s48/transform/cps"
)

// Go's built-in error type is the one interface that the front end
// accepts, in a restricted form.  There is no dynamic dispatch:
//
//   - err.Error() is a call to the errorMessage primop (see
//     cpsErrorMethodCall).
//   - A nil may have type error (see cpsNil).
//   - Only the errors package may have an Error method, so the only
//     errors are those that it makes (see checkErrorMethod).  As a type
//     can be used as an error only if it has an Error method, this
//     rules out every other conversion to error, explicit or implicit.
//
// The back end decides how errors are represented, consistently with
// its errors package and its errorMessage primop.

// Whether 'typ' is Go's built-in error type.
func IsErrorType(typ types.Type) bool {
	return types.Identical(typ, types.Universe.Lookup("error").Type())
}

// err.Error(), for an 'err' of Go's built-in error type, which is the
// errorMessage primop.  Like cpsMethodCall, it returns the procedure,
// here the primop, and the receiver.
func cpsErrorMethodCall(x *ast.SelectorExpr, selection *types.Selection, env *envT, calls *CallsT) (NodeT, valueT) {
	primop := LookupPrimop("errorMessage")
	if primop == nil {
		panic(fmt.Sprintf("the error method %s is not supported at %s", x.Sel.Name, source(x.Pos())))
	}
	vart := MakeVariable(x.Sel.Name, selection.Type(), x.Sel.Pos())
	vart.Flags["package"] = true
	vart.Flags["primop"] = primop
	receiver := cpsArguments([]ast.Expr{x.X}, env, calls)[0]
	return MakeReferenceNode(vart), receiver
}

// Refuses 'decl' if it is an Error method that would let its receiver
// type be used as an error, unless it is in the errors package.
func (frontEnd *FrontEndT) checkErrorMethod(decl *ast.FuncDecl) {
	errorMethod := types.Universe.Lookup("error").Type().Underlying().(*types.Interface).Method(0)
	if decl.Recv == nil || decl.Name.Name != errorMethod.Name() {
		return
	}
	method := frontEnd.TypesInfo.Defs[decl.Name].(*types.Func)
	if method.Pkg().Path() == "errors" {
		return
	}
	// types.Identical ignores the receivers.
	signature := method.Type().(*types.Signature)
	if types.Identical(signature, errorMethod.Type()) {
		panic(fmt.Sprintf("%s: the method %s.%s is not supported, as only the errors package may make errors",
			frontEnd.FileSet.Position(decl.Name.Pos()), signature.Recv().Type(), method.Name()))
	}
}
