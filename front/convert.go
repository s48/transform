// Copyright 2024 Richard Kelsey. All rights reserved.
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

// 'recv' is a method's receiver, which is its first parameter, and nil
// for other procedures.
func CpsFunc(
	name string,
	recv *ast.FieldList,
	funcType *ast.FuncType,
	body *ast.BlockStmt,
	typ types.Type,
	env *envT) *CallNodeT {

	contVar := MakeVariable("c", env.partsTuple(typ.(*types.Signature).Results()))
	env.returnVars.Push(contVar)
	calls := MakeCalls()
	env.currentBlock.Push(calls)
	params := funcType.Params.List
	if recv != nil {
		params = append(slices.Clone(recv.List), params...)
	}
	vars := makeParamVars(params, env, calls)
	vars = append([]*VariableT{contVar}, vars...)
	// Named results are local variables that start with their types'
	// zero values.  They are not parameters.
	var resultIdents []*ast.Ident
	if funcType.Results != nil {
		for _, field := range funcType.Results.List {
			for _, ident := range field.Names {
				env.bindZeroVar(ident, calls)
				resultIdents = append(resultIdents, ident)
			}
		}
	}
	env.namedResults.Push(resultIdents)
	lambda := MakeLambda(name, ProcLambda, vars)
	TopLambda = lambda
	cpsBlockStmt(body, env, calls)
	if !calls.HasFinal() {
		// Falling off the end is only possible without results, as Go
		// requires a terminating statement otherwise.
		calls.BuildFinalCall("return", 0, contVar)
	}
	env.namedResults.Pop()
	env.returnVars.Pop()
	env.currentBlock.Pop()
	calls.AddFirst(lambda)
	return lambda
}

// Make the variables for a procedure's parameters, one for each part of
// each parameter's type.  Aggregate arguments are copied, as the caller
// passes a reference to its value (see PointerLhsT).  An unnamed
// parameter gets variables that are not used.
func makeParamVars(fields []*ast.Field, env *envT, calls *CallsT) []*VariableT {
	vars := []*VariableT{}
	for _, field := range fields {
		if len(field.Names) == 0 {
			vars = append(vars, env.makePartVars("_", env.frontEnd.TypesInfo.Types[field.Type].Type)...)
		}
		for _, ident := range field.Names {
			paramVarType := env.frontEnd.TypesInfo.Defs[ident].Type() // .Underlying()
			paramVars := env.makePartVars(ident.Name, paramVarType)
			vars = append(vars, paramVars...)
			env.bindLocalVarToValue(ident, references(paramVars), true, calls)
		}
	}
	return vars
}

//----------------------------------------------------------------
// Statements

func cpsStmt(astNode ast.Stmt, env *envT, calls *CallsT) {
	cpsLabeledStmt(astNode, nil, env, calls)
}

func cpsLabeledStmt(astNode ast.Stmt, label *ast.Ident, env *envT, calls *CallsT) {
	switch x := astNode.(type) {
	case *ast.BlockStmt:
		cpsBlockStmt(x, env, calls)
	case *ast.DeclStmt:
		decl := x.Decl
		switch decl := decl.(type) {
		case *ast.GenDecl:
			switch decl.Tok {
			case token.VAR:
				for _, rawSpec := range decl.Specs {
					spec := rawSpec.(*ast.ValueSpec)
					values := []valueT{}
					if spec.Values != nil {
						values = cpsArguments(spec.Values, env, calls)
					}
					for i, ident := range spec.Names {
						if spec.Values != nil {
							env.bindLocalVarToValue(ident, values[i], true, calls)
						} else {
							env.bindZeroVar(ident, calls)
						}
					}
				}
			case token.CONST, token.TYPE:
				// Do nothing: we assume that the Go front end has taken care of it.
			default:
				panic(fmt.Sprintf("unrecognized declaration at %s", source(decl.TokPos)))
			}
		default:
			panic(fmt.Sprintf("unrecognized declaration at %s", source(decl.Pos())))
		}
	case *ast.AssignStmt:
		switch x.Tok {
		case token.DEFINE, token.ASSIGN:
			newOkay := x.Tok == token.DEFINE
			// RHS can either be a single expression returning values
			// or a sequence of values, one per LHS identifier.
			if len(x.Rhs) == 1 {
				values := cpsExpr(x.Rhs[0], env, calls)
				assignCells(x.Lhs, values, newOkay, env, calls)
			} else {
				values := cpsArguments(x.Rhs, env, calls)
				assignCells(x.Lhs, values, newOkay, env, calls)
			}
		case token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN,
			token.QUO_ASSIGN, token.REM_ASSIGN, token.AND_ASSIGN,
			token.OR_ASSIGN, token.XOR_ASSIGN, token.SHL_ASSIGN,
			token.SHR_ASSIGN, token.AND_NOT_ASSIGN:

			rhs := cpsExpr(x.Rhs[0], env, calls)[0]
			lhs := cpsLhs(x.Lhs[0], false, env, calls)
			before := lhs.read(calls)
			primop := binaryPrimop(opAssignPrimops[x.Tok], env.frontEnd.TypesInfo.Types[x.Lhs[0]].Type)
			after := makeExprCall(primop, x.TokPos, x.Lhs[0], env, calls, slices.Concat(before, rhs)...)[0]
			lhs.write(after, calls)
		default:
			panic(fmt.Sprintf("assignment op not handled %s", x.Tok.String()))
		}
	case *ast.ForStmt:
		if x.Init != nil {
			cpsStmt(x.Init, env, calls)
		}
		body := func(env *envT, calls *CallsT) {
			cpsStmt(x.Body, env, calls)
		}
		post := MakeCalls()
		if x.Post != nil {
			cpsStmt(x.Post, env, post)
		}
		condCalls := MakeCalls()
		copyBack, restore := iterationVars(x.Init, env, condCalls)
		var cond NodeT
		if x.Cond != nil {
			cond = cpsExpr(x.Cond, env, condCalls)[0].single()
		}
		makeForLoop(condCalls, cond, body, post, copyBack, label, x.For, env, calls)
		restore()
	case *ast.RangeStmt:
		cpsRangeLoop(x, label, env, calls)
	case *ast.IfStmt:
		cpsIfStatement(x, env, calls)
	case *ast.SwitchStmt:
		cpsSwitchStatement(x, label, env, calls)
	case *ast.IncDecStmt:
		lhs := cpsLhs(x.X, false, env, calls)
		delta := big.NewInt(1)
		if x.Tok == token.DEC {
			delta = big.NewInt(-1)
		}
		deltaNode := MakeLiteral(delta, env.frontEnd.TypesInfo.Types[x.X].Type)
		before := lhs.read(calls).single()
		after := makeExprCall("+", x.TokPos, x.X, env, calls, before, deltaNode)[0]
		lhs.write(after, calls)
	case *ast.ReturnStmt:
		var values []valueT
		if len(x.Results) == 0 && env.namedResults.Top() != nil {
			// A bare return of named results returns their values.
			for _, ident := range env.namedResults.Top() {
				Push(&values, cpsIdent(ident, false, env, calls))
			}
		} else if len(x.Results) != 1 {
			values = cpsArguments(x.Results, env, calls)
		} else {
			switch result := x.Results[0].(type) {
			case *ast.CallExpr:
				values = cpsCallExpr(result, env, calls)
			default:
				values = cpsArguments(x.Results, env, calls)
			}
		}
		anyValues := append([]any{env.returnVars.Top()}, anyNodes(flatten(values))...)
		calls.BuildFinalCall("return", 0, anyValues...)
		calls.SetLastSource(x.Return)
	case *ast.LabeledStmt:
		cpsLabeledStmt(x.Stmt, x.Label, env, calls)
	case *ast.ExprStmt:
		if isPanicCall(x.X, env) {
			// panic(v) does not return, so, like a return, it ends
			// the block.  A function may end with one instead of a
			// return.
			arg := cpsArguments(x.X.(*ast.CallExpr).Args, env, calls)[0]
			calls.BuildFinalCall("panic", 0, anyNodes(arg)...)
			calls.SetLastSource(x.X.Pos())
			return
		}
		results := cpsExpr(x.X, env, calls)
		EraseAll(flatten(results))
	case *ast.BranchStmt:
		var jumpVar *VariableT
		switch x.Tok {
		case token.GOTO:
			labelVars := env.lookupVars(x.Label)
			if labelVars != nil {
				jumpVar = labelVars[0]
			}
		case token.BREAK:
			jumpVar = env.lookupBreak(x.Label)
		case token.CONTINUE:
			jumpVar = env.lookupContinue(x.Label)
		case token.FALLTHROUGH:
			jumpVar = env.fallthroughVars.Top()
		}
		if jumpVar == nil {
			panic("unbound branch")
		}
		// Tok    token.Token // keyword token (BREAK, CONTINUE, GOTO, FALLTHROUGH)
		// Label  *Ident      // label name; or nil
		calls.BuildFinalCall("jump", 0, jumpVar)
		calls.SetLastSource(x.TokPos)
	default:
		panic(fmt.Sprintf("unrecognized statement %T", astNode))
	}
}

// The primop for the binary operator 'op' on operands of type
// 'operandType': that named by the operator, except for + on strings,
// which is concatStrings.  (The type checker folds + on constant
// strings.)
func binaryPrimop(op string, operandType types.Type) string {
	if op == "+" && isStringType(operandType) {
		return "concatStrings"
	}
	return op
}

var opAssignPrimops = map[token.Token]string{
	token.ADD_ASSIGN:     "+",
	token.SUB_ASSIGN:     "-",
	token.MUL_ASSIGN:     "*",
	token.QUO_ASSIGN:     "/",
	token.REM_ASSIGN:     "%",
	token.AND_ASSIGN:     "&",
	token.OR_ASSIGN:      "|",
	token.XOR_ASSIGN:     "^",
	token.SHL_ASSIGN:     "<<",
	token.SHR_ASSIGN:     ">>",
	token.AND_NOT_ASSIGN: "&^"}

// Blocks, which are entirely about labels and gotos.

func cpsBlockStmt(blockStmt *ast.BlockStmt, env *envT, calls *CallsT) {
	if len(blockStmt.List) == 0 {
		return
	}
	env.currentBlock.Push(calls)
	labels := []*ast.Ident{}
	block := []ast.Stmt{}
	blocks := [][]ast.Stmt{}
	for _, stmtNode := range blockStmt.List {
		switch stmt := stmtNode.(type) {
		case *ast.LabeledStmt:
			labels = append(labels, stmt.Label)
			blocks = append(blocks, block)
			block = []ast.Stmt{stmt}
		default:
			block = append(block, stmtNode)
		}
	}
	if 0 < len(block) {
		blocks = append(blocks, block)
	}

	if len(labels) == 0 {
		cpsBlock(blockStmt.List, env, calls)
	} else {
		cpsBlockLabels(labels, blocks, env, calls)
	}
	env.currentBlock.Pop()
}

func cpsBlock(statements []ast.Stmt, env *envT, calls *CallsT) {
	for _, next := range statements {
		cpsStmt(next, env, calls)
	}
}

func cpsBlockLabels(labels []*ast.Ident, blocks [][]ast.Stmt, env *envT, calls *CallsT) {
	vars := []*VariableT{}
	for _, label := range labels {
		obj := env.frontEnd.TypesInfo.ObjectOf(label)
		labelVar := MakeVariable(label.Name, obj.Type(), label.Pos())
		env.bindings[obj] = []*VariableT{labelVar}
		// A label's types.Object has no type (it is Typ[Invalid]).  The
		// variable is bound to a jump lambda, which, like those for
		// loops and switches, has no type.
		labelVar.Type = nil
		labelVar.Flags["label"] = true
		vars = append(vars, labelVar)
	}

	firstBlock := MakeCalls()
	cpsBlock(blocks[0], env, firstBlock)
	if !firstBlock.HasFinal() {
		firstBlock.BuildFinalCall("jump", 0, vars[0])
	}

	lambdas := []NodeT{}
	var lastBlockLast *CallNodeT
	for i, block := range blocks[1:] {
		calls := MakeCalls()
		cpsBlock(block, env, calls)
		lambda := MakeLambda(vars[i].Name, JumpLambda, nil)
		AttachNext(lambda, calls.First)
		lambdas = append(lambdas, lambda)
		if i == len(vars)-1 {
			lastBlockLast = calls.Last
		} else if !calls.HasFinal() {
			calls.BuildFinalCall("jump", 0, vars[i+1])
		}
	}
	calls.AddPrimopVarsCall("letrec", vars, lambdas...)
	calls.AppendCalls(firstBlock)
	calls.Last = lastBlockLast
}

func cpsIfStatement(x *ast.IfStmt, env *envT, calls *CallsT) {
	// Init Stmt      // initialization statement; or nil
	// Cond Expr      // condition
	// Body *BlockStmt
	// Else Stmt // else branch; or nil
	if x.Init != nil {
		cpsStmt(x.Init, env, calls)
	}
	joinVar := MakeVariable("join", nil)

	trueCalls := MakeCalls()
	cpsBlockStmt(x.Body, env, trueCalls)
	if !trueCalls.HasFinal() {
		trueCalls.BuildFinalCall("jump", 0, joinVar)
	}

	falseCalls := MakeCalls()
	if x.Else != nil {
		cpsStmt(x.Else, env, falseCalls)
	}
	if !falseCalls.HasFinal() {
		falseCalls.BuildFinalCall("jump", 0, joinVar)
	}

	cond := cpsExpr(x.Cond, env, calls)[0].single()
	if len(joinVar.Refs) == 0 {
		makeIf(cond, trueCalls, falseCalls, nil, x.If, calls)
	} else {
		joinLambda := MakeLambda("c", JumpLambda, nil)
		calls.BuildVarCall("let", joinVar, joinLambda)
		makeIf(cond, trueCalls, falseCalls, joinLambda, x.If, calls)
	}
}

// SwitchStmt:
//   Init   Stmt       // initialization statement; or nil
//   Tag    Expr       // tag expression; or nil
//   Body   *BlockStmt // CaseClauses only
// If Tag is nil the case expressions have boolean values.
//
// CaseClause:
//   List  []Expr    // list of expressions or types; nil means default case
//   Body  []Stmt    // statement list; or nil
//
// A switch turns into a LETREC where the values are the CaseClause
// Bodies as jump lambdas, plus one more that binds a 'break' variable
// to the continuation to the switch statement.  Each CaseClause jump
// lambda ends with a jump, either to the 'break' variable, or, if
// there is a 'fallthrough', to the variable bound to the next
// CaseClause's body.
//
// The body of the LETREC is a set of nested IF's that check the value
// of the tag against the CaseClause Exprs, jumping to the proper
// clause body when it finds a match.

func cpsSwitchStatement(x *ast.SwitchStmt, label *ast.Ident, env *envT, calls *CallsT) {
	if x.Init != nil {
		cpsStmt(x.Init, env, calls)
	}
	var tag valueT
	if x.Tag != nil {
		tag = cpsExpr(x.Tag, env, calls)[0]
	}
	breakVar := MakeVariable("break", nil)
	env.addLabels(breakVar, nil, label)

	bodyVars := make([]*VariableT, len(x.Body.List))
	var defaultVar *VariableT
	for i, rawCase := range x.Body.List {
		caseClause := rawCase.(*ast.CaseClause)
		bodyVars[i] = MakeVariable("case", nil, caseClause.Case)
		if caseClause.List == nil {
			defaultVar = bodyVars[i]
		}
	}
	if defaultVar == nil {
		defaultVar = breakVar
	}

	bodyLambdas := make([]NodeT, len(x.Body.List))
	for i, rawCase := range x.Body.List {
		caseClause := rawCase.(*ast.CaseClause)
		var fallthroughVar *VariableT
		if i < len(bodyVars)-1 {
			fallthroughVar = bodyVars[i+1]
		}
		bodyLambdas[i] =
			cpsSwitchCaseBody(caseClause, fallthroughVar, breakVar, env)
	}

	breakLambda := MakeLambda("c", JumpLambda, nil)
	env.breakVars.Pop()
	calls.AddPrimopVarsCall(
		"letrec",
		append(bodyVars, breakVar),
		append(bodyLambdas, breakLambda)...)
	for i, rawCase := range x.Body.List {
		caseClause := rawCase.(*ast.CaseClause)
		cpsSwitchCaseCond(caseClause, tag, bodyVars[i], env, calls)
	}
	EraseAll(tag) // it was never used
	calls.BuildFinalCall("jump", 0, defaultVar)
	calls.SetLast(breakLambda)
}

// CaseClause:
//   List  []Expr    // list of expressions or types; nil means default case
//   Body  []Stmt    // statement list; or nil

func cpsSwitchCaseBody(
	caseClause *ast.CaseClause,
	fallthroughVar *VariableT,
	breakVar *VariableT,
	env *envT) *CallNodeT {

	calls := MakeCalls()
	env.fallthroughVars.Push(fallthroughVar)
	cpsBlock(caseClause.Body, env, calls)
	env.fallthroughVars.Pop()
	if !calls.HasFinal() {
		calls.BuildFinalCall("jump", 0, breakVar)
	}
	body := MakeLambda("case", JumpLambda, nil)
	AttachNext(body, calls.First)
	return body
}

// 'tag' is the switch's tag, with its parts, or nil if it has none.
func cpsSwitchCaseCond(
	caseClause *ast.CaseClause,
	tag valueT,
	bodyVar *VariableT,
	env *envT,
	calls *CallsT,
) {
	for _, expr := range caseClause.List {
		caseValue := cpsExpr(expr, env, calls)[0]
		var value NodeT
		if tag == nil {
			value = caseValue.single()
		} else {
			inputs := slices.Concat(Map(CopyNodeTree, tag), caseValue)
			value = MakeReferenceNode(calls.BuildCall("==", "v", types.Typ[types.Bool], anyNodes(inputs)...))
		}
		trueCall := MakeCall(LookupPrimop("jump"), nil, MakeReferenceNode(bodyVar))
		trueCall.Next = nil
		call := MakeCall(LookupPrimop("if"), nil, value)
		call.Next = []*CallNodeT{nil, nil}
		AttachNext(call, trueCall)
		calls.AppendCall(call)
	}
}

// for ( ...; i < 10; i++) { body }
//  ->
// condCalls: { t0 := i < 10; }
// cond:      t0
// post:      { i++ }

// The body's conversion needs to be delayed until after the 'continue'
// and 'break' labels have been added to the environment.
//
// From the Go spec:
//   Each iteration has its own separate declared variable (or
//   variables) [Go 1.22]. The variable used by the first iteration is
//   declared by the init statement. The variable used by each
//   subsequent iteration is declared implicitly before executing the
//   post statement and initialized to the value of the previous
//   iteration's variable at that moment.
// This is detectable if a function closes over an interation variable.
//
// Each variable that the init statement declares has a cell, made where
// the loop is, which init and post use, and another made at the start
// of each iteration, which cond and the body use (see iterationVars).
// Each iteration's cell starts with the value of the loop's, and its
// value is copied back to the loop's at the end of the iteration, before
// post.  This differs from the spec only if post closes over a loop
// variable or takes its address, as it then gets the loop's variable,
// not the next iteration's.  Variables that are not closed over become
// SSA values, copies and all (see SimplifyCells).  An array or struct,
// which is not in a cell, is copied in the same way, from the loop's
// aggregate to a new one made at the start of each iteration, and back.
// Those copies are always done.

// Gives each part of each variable declared by 'init', if it is a short
// variable declaration, a new cell, or, for an aggregate, a new
// aggregate, that is made in 'condCalls', at the start of each
// iteration, and that starts with the value of the current one, and
// binds the variable to the new parts.  Returns the calls that copy the
// new parts' values back to the old ones, nil if there are none, and a
// function that restores the bindings.
func iterationVars(init ast.Stmt, env *envT, condCalls *CallsT) (*CallsT, func()) {
	assign, isAssign := init.(*ast.AssignStmt)
	if !isAssign || assign.Tok != token.DEFINE {
		return nil, func() {}
	}
	// After the loop we rebind these objects to these variables.
	restoreObjs := []types.Object{}
	restoreVars := [][]*VariableT{}

	copyBack := MakeCalls()
	for _, lhs := range assign.Lhs {
		obj := env.frontEnd.TypesInfo.Defs[lhs.(*ast.Ident)]
		if obj == nil {
			continue
		}
		loopVars := env.bindings[obj]
		iterationVars := slices.Clone(loopVars)
		for i, loopVar := range loopVars {
			iterationVar := MakeVariable(loopVar.Name, loopVar.Type, loopVar.Source)
			iterationVars[i] = iterationVar
			if IsCellVariable(loopVar) {
				condCalls.AppendCall(MakeCall(LookupPrimop("makeCell"), []*VariableT{iterationVar}))
				copyCell(loopVar, iterationVar, env, condCalls)
				copyCell(iterationVar, loopVar, env, copyBack)
			} else {
				// An aggregate, whose value is the address of its data.
				condCalls.BuildVarCall("new", iterationVar)
				condCalls.BuildNoOutputCall("copyAggregate", iterationVar, loopVar)
				copyBack.BuildNoOutputCall("copyAggregate", loopVar, iterationVar)
			}
		}
		env.bindings[obj] = iterationVars
		Push(&restoreObjs, obj)
		Push(&restoreVars, loopVars)
	}
	if copyBack.First == nil {
		copyBack = nil
	}
	restore := func() {
		for i, obj := range restoreObjs {
			env.bindings[obj] = restoreVars[i]
		}
	}
	return copyBack, restore
}

// Copies the contents of the cell 'from' into the cell 'to'.
func copyCell(from *VariableT, to *VariableT, env *envT, calls *CallsT) {
	contents := env.makePartVars(from.Name, CellContentsType(from))
	calls.AddPrimopVarsCall("cellRef", contents, MakeReferenceNode(from))
	calls.BuildNoOutputCall("cellSet", append([]any{to}, anyNodes(references(contents))...)...)
}

func makeForLoop(
	condCalls *CallsT, // any calls for evaluating 'cond', or nil
	cond NodeT, // the loop ending expression, or nil if there is none
	body func(env *envT, calls *CallsT), // adds the body to 'calls'
	post *CallsT, // executed after the body
	copyBack *CallsT, // executed at the end of each iteration, before post, or nil
	label *ast.Ident,
	position token.Pos,
	env *envT,
	calls *CallsT) {

	// (let ((break (lambda () ... after ...))) )
	breakVar := MakeVariable("break", nil)
	breakLambda := MakeLambda("break", JumpLambda, nil)
	calls.BuildVarCall("let", breakVar, breakLambda)

	//   (letrec ((top (lambda () ...))
	//            (continue (lambda () ...)))
	//     (top))
	topVar := MakeVariable("for", nil)
	topLambda := MakeLambda("for", JumpLambda, nil)
	continueVar := MakeVariable("continue", nil)
	continueLambda := MakeLambda("continue", JumpLambda, nil)
	calls.AddPrimopVarsCall("letrec",
		[]*VariableT{topVar, continueVar},
		topLambda,
		continueLambda)
	calls.BuildFinalCall("jump", 0, topVar)
	calls.SetLastSource(position)
	calls.SetLast(breakLambda)

	// continue = (lambda () ... post... (top))
	post.BuildFinalCall("jump", 0, topVar)
	calls.SetLastSource(position)
	AttachNext(continueLambda, post.First)

	// The body continues by jumping to 'next', which, if there are calls
	// to copy back, is bound in 'top' and does them before jumping to
	// 'continue'.
	//  next = (lambda () ... copyBack ... (continue))
	if condCalls == nil {
		condCalls = MakeCalls()
	}
	nextVar := continueVar
	if copyBack != nil {
		nextVar = MakeVariable("next", nil)
		nextLambda := MakeLambda("next", JumpLambda, nil)
		copyBack.BuildFinalCall("jump", 0, continueVar)
		copyBack.SetLastSource(position)
		AttachNext(nextLambda, copyBack.First)
		condCalls.BuildVarCall("let", nextVar, nextLambda)
	}

	//  top = (lambda () (if cond (block ... body ... (next)) (break)))
	env.addLabels(breakVar, nextVar, label)
	bodyCalls := MakeCalls()
	body(env, bodyCalls)
	env.breakVars.Pop()
	env.continueVars.Pop()
	// The body may already end with a jump of its own, as it does if
	// its last statement is a break, continue, return or panic.
	if !bodyCalls.HasFinal() {
		bodyCalls.BuildFinalCall("jump", 0, nextVar)
		calls.SetLastSource(position)
	}
	if cond == nil {
		condCalls.AppendCalls(bodyCalls)
	} else {
		breakCalls := MakeCalls()
		breakCalls.BuildFinalCall("jump", 0, breakVar)
		makeIf(cond, bodyCalls, breakCalls, nil, position, condCalls)
	}
	AttachNext(topLambda, condCalls.First)
}

// RangeStmt has:
//  Tok   token.Token  // Says whether the Key is assigned or defined.
//                     // One of ILLEGAL (Key is nil), ASSIGN, DEFINE
//  Key   Expr         // Can be nil.  An Ident if DEFINE, otherwise an
//                     // an assignable expression.
//  Value Expr         // Same as rules as Key.
//  X     Expr         // The thing to range over.
//  Body  *BlockStmt
// Basically, X gives the loop count and, if present, Key and/or Value get
// set to the iteration value, which is an integer except for tables, and
// the corresponding element of X.
//
// The loop counts with a hidden counter, and the key and value are
// bound, for :=, or assigned, for =, at the start of each iteration.
// Each iteration therefore has its own variables, as the spec says
// below, and assigning to the key in the body does not change which
// iterations are done.
//
// From the Go spec:
//   The iteration variables may be declared by the "range" clause
//   using a form of short variable declaration (:=). In this case
//   their scope is the block of the "for" statement and each
//   iteration has its own new variables

func cpsRangeLoop(rangeStmt *ast.RangeStmt, label *ast.Ident, env *envT, calls *CallsT) {
	// The parts of the value ranged over.
	rangeVal := cpsExpr(rangeStmt.X, env, calls)[0]
	counterType := types.Type(types.Typ[types.Int])
	if rangeStmt.Key != nil {
		keyType := env.frontEnd.TypesInfo.TypeOf(rangeStmt.Key)
		if keyType != nil {
			counterType = keyType
		}
	}
	counterVar := MakeVariable("index", types.NewPointer(counterType), rangeStmt.For)
	env.addMakeCell(counterVar)
	counter := &PointerLhsT{env, "cellRef", "cellSet", counterVar, rangeStmt.For, true}
	hasKey := rangeStmt.Key != nil && !isBlank(rangeStmt.Key)
	hasValue := rangeStmt.Value != nil && !isBlank(rangeStmt.Value)
	// The loop runs from 0 to rangeLimit, and the values are from
	// indexPrimop(rangeVal..., index).  Ranging over an integer has no
	// values.
	var rangeLimit NodeT
	indexPrimop := ""
	rangeType := env.frontEnd.TypesInfo.Types[rangeStmt.X].Type
	_, isArrayPointer := arrayPointerElem(rangeType)
	if len(rangeVal) == 1 {
		rangeVal[0], rangeType = derefArrayPointer(rangeVal[0], rangeType, calls)
		rangeLimit = rangeVal[0]
	}
	switch rangeType := rangeType.Underlying().(type) {
	case *types.Slice:
		// The range expression is evaluated once, so a value variable
		// gets the elements of the slice as it was then, which
		// assigning to the slice in the loop does not change, as it
		// replaces the slice's parts.  The length is only read once.
		rangeLimit = MakeReferenceNode(calls.BuildCall("len", "len", types.Typ[types.Int], anyNodes(rangeVal)...))
		indexPrimop = "sliceIndex"
	case *types.Array:
		// The range expression is evaluated once, so a value variable
		// gets the elements of a copy of the array.  An array pointed
		// to is not copied.
		if hasValue && !isArrayPointer {
			rangeVal = valueT{freshAggregateCopy(rangeVal.single(), rangeType, calls)}
		}
		rangeLimit = MakeLiteral(big.NewInt(rangeType.Len()), types.Typ[types.Int])
		indexPrimop = "arrayIndex"
	}
	if hasValue && indexPrimop == "" {
		panic(fmt.Sprintf("range value over an unsupported type at %s", source(rangeStmt.X.Pos())))
	}
	counter.write(valueT{MakeLiteral(big.NewInt(0), types.Typ[types.Int])}, calls)
	body := func(env *envT, calls *CallsT) {
		// The cells of the variables that := declares are made here, at
		// the start of each iteration.
		env.currentBlock.Push(calls)
		index := counter.read(calls).single()
		newOkay := rangeStmt.Tok == token.DEFINE
		if hasKey {
			keyLhs := cpsLhs(rangeStmt.Key, newOkay, env, calls)
			keyLhs.write(valueT{CopyNodeTree(index)}, calls)
		}
		if hasValue {
			valueLhs := cpsLhs(rangeStmt.Value, newOkay, env, calls)
			// An aggregate element's address is its value; see PointerLhsT.
			valueType := valueLhs.valueType()
			inputs := append(Map(CopyNodeTree, rangeVal), CopyNodeTree(index))
			if isAggregateType(valueType) {
				valueVar := MakeVariable("v", valueType)
				calls.AddPrimopVarsCall(indexPrimop, []*VariableT{valueVar}, inputs...)
				valueLhs.write(valueT{MakeReferenceNode(valueVar)}, calls)
			} else {
				pointerVar := MakeVariable("v", types.NewPointer(valueType))
				calls.AddPrimopVarsCall(indexPrimop, []*VariableT{pointerVar}, inputs...)
				valueVars := env.makePartVars("v", valueType)
				calls.AddPrimopVarsCall("pointerRef", valueVars, MakeReferenceNode(pointerVar))
				valueLhs.write(references(valueVars), calls)
			}
		}
		Erase(index) // no more copies are needed
		cpsStmt(rangeStmt.Body, env, calls)
		env.currentBlock.Pop()
	}
	post := MakeCalls()
	index := counter.read(post).single()
	index = MakeReferenceNode(post.BuildCall("+", "index", counterType, index, 1))
	post.SetLastSource(rangeStmt.Range)
	counter.write(valueT{index}, post)
	post.SetLastSource(rangeStmt.Range)
	condCalls := MakeCalls()
	index = counter.read(condCalls).single()
	condVar := condCalls.BuildCall("<", "cond", types.Typ[types.Bool], index, rangeLimit)
	condCalls.SetLastSource(rangeStmt.Range)
	makeForLoop(condCalls, MakeReferenceNode(condVar), body, post, nil, label, rangeStmt.For, env, calls)
	if indexPrimop == "arrayIndex" {
		// The limit is a literal, so the loop has only used copies.
		EraseAll(rangeVal)
	}
}

// Whether 'expr' is the blank identifier, '_'.
func isBlank(expr ast.Expr) bool {
	ident, isIdent := expr.(*ast.Ident)
	return isIdent && ident.Name == "_"
}

// We don't do maps or anything compilicated, so we assume keys are
// ints.
func rangeStmtKeyType(rangeExp ast.Expr, env *envT) types.Type {
	return types.Typ[types.UntypedInt]
}

func makeIf(
	cond NodeT,
	trueCalls *CallsT,
	falseCalls *CallsT,
	joinLambda *CallNodeT,
	source token.Pos,
	calls *CallsT) {

	calls.BuildFinalCall("if", 2, trueCalls.First, falseCalls.First, cond)
	calls.SetLastSource(source)
	if joinLambda != nil {
		calls.SetLast(joinLambda)
	}
}

func makeBoolJump(joinVar *VariableT, value bool) *CallsT {
	calls := MakeCalls()
	calls.BuildFinalCall("jump", 0, joinVar, value)
	return calls
}

//----------------------------------------------------------------
// Expressions

// What Go says about the order of evaluation:
//
//   ..., when evaluating the operands of an expression, assignment, or
//   return statement, all function calls, method calls, and (channel)
//   communication operations are evaluated in lexical left-to-right order.
// Value conversions are not function calls, nor are references to variables.
// Given f(a, g(), h(b)) all we know is that:
//   g is evaluated before the call to g
//   h is evaluated before the call to h
//   b is evaluated before the call to h
//   the call to the value of g happens before the call to the value of h
// Other than that, f, a, g, h, and b can be evaluated in any order.

func cpsArguments(args []ast.Expr, env *envT, calls *CallsT) []valueT {
	values := make([]valueT, len(args))
	for i, arg := range args {
		value := cpsExpr(arg, env, calls)
		if len(value) != 1 {
			panic(fmt.Sprintf("argument didn't return one value %v", arg))
		}
		values[i] = value[0]
	}
	return values
}

func cleanExpr(astNode ast.Expr, env *envT) ast.Expr {
	astNode = ast.Unparen(astNode) // remove any parens
	switch x := astNode.(type) {
	case *ast.IndexExpr:
		// If this is a generic being applied to a type we ignore the
		// index.  The type checker has already taken it into account.
		if env.frontEnd.TypesInfo.Types[x.Index].IsType() {
			return cleanExpr(x.X, env)
		}
	}
	return astNode
}

// The values of 'astNode', usually one but more for a call with several
// results, each with its parts.
func cpsExpr(astNode ast.Expr, env *envT, calls *CallsT) []valueT {
	astNode = cleanExpr(astNode, env) // remove any parens or type parameters
	switch x := astNode.(type) {
	case *ast.Ident:
		return []valueT{cpsIdent(x, false, env, calls)}
	case *ast.BasicLit:
		// Integers, characters, and strings.  go/types has the value.
		typeAndValue := env.frontEnd.TypesInfo.Types[x]
		if typeAndValue.Value == nil {
			panic(fmt.Sprintf("unrecognized BasicLit type %v '%s' at %s",
				x.Kind, x.Value, source(x.Pos())))
		}
		return []valueT{env.constantValue(typeAndValue.Value, typeAndValue.Type, x.Pos(), calls)}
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
			// &X is the location that cpsLhs(X) reads and writes.  An
			// aggregate's location is its data, which is also its
			// value (see PointerLhsT), so only the type changes.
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
					calls.BuildNoOutputCall("cellSet", append([]any{cell}, anyNodes(value)...)...)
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
		default:
			panic(fmt.Sprintf("unrecognized unary operator '%s' at %s", op, source(x.Pos())))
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
			primop := binaryPrimop(x.Op.String(), env.frontEnd.TypesInfo.Types[x.X].Type)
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
			length = func() NodeT { return MakeLiteral(big.NewInt(valueType.Len()), intType) }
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
				panic(fmt.Sprintf("slicing a %s is not supported at %s", valueType, source(x.Pos())))
			}
			length = func() NodeT {
				return makeExprTypeCall("len", x.Rbrack, intType, env, calls, copies()...)[0].single()
			}
			capacity = length
		default:
			panic(fmt.Sprintf("slicing a %s is not supported at %s", valueType, source(x.Pos())))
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
		return makeExprCall("slice", x.Lbrack, x, env, calls, append(value, low, high, max)...)
	case *ast.FuncLit: // .Type *FuncType   .Body *BlockStmt
		return []valueT{{CpsFunc("@", nil, x.Type, x.Body, env.frontEnd.TypesInfo.Types[x].Type, env)}}
	case *ast.SelectorExpr:
		// 'const' from another package
		typeAndValue := env.frontEnd.TypesInfo.Types[x]
		if typeAndValue.IsValue() && typeAndValue.Value != nil {
			return []valueT{env.constantValue(typeAndValue.Value, typeAndValue.Type, x.Pos(), calls)}
		}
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
		panic(fmt.Sprintf("unrecognized expression %T %s", astNode, source(astNode.Pos())))
	}
	return nil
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
func cpsLiteralElements(x *ast.CompositeLit, path []int64, inputs *[]NodeT, env *envT, calls *CallsT) {
	intType := types.Typ[types.Int]
	structType, isStruct := env.frontEnd.TypesInfo.Types[x].Type.Underlying().(*types.Struct)
	index := int64(0)
	for _, elt := range x.Elts {
		keyValue, isKeyed := elt.(*ast.KeyValueExpr)
		if isKeyed {
			elt = keyValue.Value
			if isStruct {
				index = structFieldIndex(structType, keyValue.Key.(*ast.Ident).Name)
			} else {
				key := env.frontEnd.TypesInfo.Types[keyValue.Key].Value
				index, _ = constant.Int64Val(constant.ToInt(key))
			}
		}
		eltPath := append(slices.Clone(path), index)
		nested, isNested := ast.Unparen(elt).(*ast.CompositeLit)
		if isNested && isStoredInPlace(env.frontEnd.TypesInfo.Types[nested].Type) {
			cpsLiteralElements(nested, eltPath, inputs, env, calls)
		} else {
			value := cpsArguments([]ast.Expr{elt}, env, calls)[0]
			for part, node := range value {
				partPath := eltPath
				if len(value) != 1 {
					partPath = append(slices.Clone(eltPath), int64(part))
				}
				Push(inputs, NodeT(MakeLiteral(big.NewInt(int64(len(partPath))), intType)))
				for _, i := range partPath {
					Push(inputs, NodeT(MakeLiteral(big.NewInt(i), intType)))
				}
				Push(inputs, node)
			}
		}
		index += 1
	}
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

func cpsIdent(ident *ast.Ident, isCalled bool, env *envT, calls *CallsT) valueT {
	typeAndValue := env.frontEnd.TypesInfo.Types[ident]
	if typeAndValue.IsValue() && typeAndValue.Value != nil {
		return env.constantValue(typeAndValue.Value, typeAndValue.Type, ident.Pos(), calls)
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
			panic(fmt.Sprintf("primop referenced in non-call position %s", ident.Name))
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

// A call has a value for each of its results, each with its parts.  Its
// arguments are the parts of its argument values, in order.
func cpsCallExpr(callExpr *ast.CallExpr, env *envT, calls *CallsT) []valueT {
	// A call with a constant value, such as len(a) for an array 'a',
	// does not evaluate its arguments.
	typeAndValue := env.frontEnd.TypesInfo.Types[callExpr]
	if typeAndValue.Value != nil {
		return []valueT{env.constantValue(typeAndValue.Value, typeAndValue.Type, callExpr.Pos(), calls)}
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
				methodReceiver(env, args[0], selection.Recv(), selection, true, x.Sel.Pos(), calls)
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

// T(x), converting x to type T.  Conversions between integer types use
// the primop named for the target's underlying type, such as "int8", so
// a named type, or an alias such as byte, is converted like its
// underlying type, and the result has the target type.  string(b) and []byte(s), for a []byte b and a string
// s, copy the bytes, with bytesToString and stringToBytes.  Converting a
// string to another string type changes only its type.  T(nil) is the
// nil of type T, which findNilTypes gives the 'nil'.  [N]T(s), for a
// slice s, copies s's first N elements into a new array with
// sliceToArray.  Other conversions are not supported.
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
		return makeExprCall("sliceToArray", callExpr.Lparen, callExpr, env, calls, value...)
	}
	if isStringType(target) || isStringType(valueType) {
		value := cpsArguments(callExpr.Args, env, calls)[0]
		if isStringType(target) && isStringType(valueType) {
			return retype(value)
		} else if isStringType(target) && isByteSlice(valueType) {
			return makeExprCall("bytesToString", callExpr.Lparen, callExpr, env, calls, value...)
		} else if isByteSlice(target) && isStringType(valueType) {
			return makeExprCall("stringToBytes", callExpr.Lparen, callExpr, env, calls, value...)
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
func derefArrayPointer(value NodeT, typ types.Type, calls *CallsT) (NodeT, types.Type) {
	elem, isPointer := arrayPointerElem(typ)
	if !isPointer {
		return value, typ
	}
	arrayVar := calls.BuildCall("pointerToAggregate", "v", elem, value)
	return MakeReferenceNode(arrayVar), elem
}

// The called procedure, and, for a method call, the receiver and how
// the call must adjust it (see methodReceiver).
func cpsCalledExpr(expr ast.Expr, env *envT, calls *CallsT) (NodeT, valueT, ReceiverAdjustmentT) {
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
				return MakeReferenceNode(methodVar(x, selection, env)), nil, ReceiverAsIs
			}
		}
		// go/types records a selection for every selector expression
		// other than a qualified identifier, pkg.Name, so this is one,
		// naming a function or variable of another package.
		if !isQualifiedIdent(x, env) {
			panic(fmt.Sprintf("unrecognized called selector expression at %s", source(x.Pos())))
		}
		return cpsIdent(x.Sel, true, env, calls).single(), nil, ReceiverAsIs
	}
	return cpsExpr(expr, env, calls)[0].single(), nil, ReceiverAsIs
}

// If 'expr' is a method expression, T.m, it and its selection, and
// otherwise nil.
func methodExprSelection(expr ast.Expr, env *envT) (*ast.SelectorExpr, *types.Selection) {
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
func methodVar(x *ast.SelectorExpr, selection *types.Selection, env *envT) *VariableT {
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
	receiver, adjustment := methodReceiver(env, receiver, typ, selection, inCall, x.Sel.Pos(), calls)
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
		lhs := cpsFieldPath(env, receiver.single(), typ, path[:len(path)-1], pos, calls)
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
		pointerVar := calls.BuildCall("aggregateToPointer", "v", recvType, receiver.single())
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
func receiverAdjustment(typ types.Type, selection *types.Selection, pos token.Pos) ReceiverAdjustmentT {
	recvType := selection.Obj().(*types.Func).Signature().Recv().Type()
	_, wantPointer := recvType.(*types.Pointer)
	_, havePointer := typ.Underlying().(*types.Pointer)
	if havePointer == wantPointer {
		return ReceiverAsIs
	} else if wantPointer {
		// We (should) have an aggregate.
		if !isAggregateType(typ) {
			panic(fmt.Sprintf("pointer methods of non-struct types are not supported at %s",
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
func cpsMethodValue(x *ast.SelectorExpr, selection *types.Selection, env *envT, calls *CallsT) NodeT {
	fun, receiverValue, _ := cpsMethodCall(x, selection, false, env, calls)
	if len(receiverValue) != 1 {
		panic(fmt.Sprintf("method values of strings and slices are not supported at %s", source(x.Pos())))
	}
	receiver := receiverValue.single()
	receiver = freshAggregateCopy(receiver, receiver.(*ReferenceNodeT).Variable.Type, calls)
	value := calls.BuildCall("methodValue", x.Sel.Name, selection.Type(), fun, receiver)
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
// cps/base_primop.go).  The procedure's name is like the expression,
// such as '(T).m' or '(*T).m', which no declared procedure can have.
func cpsMethodExpr(x *ast.SelectorExpr, selection *types.Selection, env *envT) NodeT {
	method := selection.Obj().(*types.Func)
	recvName := types.TypeString(selection.Recv(), func(*types.Package) string { return "" })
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
	return makeExprTypeCall(primop, source, env.frontEnd.TypesInfo.Types[expr].Type, env, calls, inputs...)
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
