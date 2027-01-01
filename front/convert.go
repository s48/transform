// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Converting Go ASTs into CPS.  This is far from complete.

package front

import (
	"fmt"
	"go/ast"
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
			vars = append(vars, env.makePartVars("_",
				env.frontEnd.TypesInfo.Types[field.Type].Type)...)
		}
		for _, ident := range field.Names {
			// .Underlying()
			paramVarType := env.frontEnd.TypesInfo.Defs[ident].Type()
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
				panic(fmt.Sprintf("unrecognized declaration at %s",
					source(decl.TokPos)))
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
			primop := binaryPrimop(opAssignPrimops[x.Tok],
				env.frontEnd.TypesInfo.Types[x.Lhs[0]].Type)
			after := makeExprCall(primop, x.TokPos, x.Lhs[0], env, calls, slices.Concat(before, rhs)...)[0]
			lhs.write(after, calls)
		default:
			panic(fmt.Sprintf("assignment op not handled %s", x.Tok.String()))
		}
	case *ast.ForStmt:
		cpsForLoop(x, label, env, calls)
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
		anyValues := append([]any{env.returnVars.Top()},
			anyNodes(flatten(values))...)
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

func cpsBlockLabels(
	labels []*ast.Ident,
	blocks [][]ast.Stmt,
	env *envT,
	calls *CallsT,
) {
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

func cpsSwitchStatement(
	x *ast.SwitchStmt,
	label *ast.Ident,
	env *envT,
	calls *CallsT,
) {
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
			value = MakeReferenceNode(calls.BuildCall("==", "v",
				types.Typ[types.Bool], anyNodes(inputs)...))
		}
		trueCall := MakeCall(LookupPrimop("jump"), nil, MakeReferenceNode(bodyVar))
		trueCall.Next = nil
		call := MakeCall(LookupPrimop("if"), nil, value)
		call.Next = []*CallNodeT{nil, nil}
		AttachNext(call, trueCall)
		calls.AppendCall(call)
	}
}

//----------------------------------------------------------------
// 'for' loops

// for ( ...; i < 10; i++) { body }
//  ->
// condCalls: { t0 := i < 10; }
// cond:      t0
// post:      { i++ }

// The body's conversion needs to be delayed until after the 'continue'
// and 'break' labels have been added to the environment.

func cpsForLoop(forStmt *ast.ForStmt, label *ast.Ident, env *envT, calls *CallsT) {
	if forStmt.Init != nil {
		cpsStmt(forStmt.Init, env, calls)
	}
	body := func(env *envT, calls *CallsT) {
		cpsStmt(forStmt.Body, env, calls)
	}
	post := MakeCalls()
	if forStmt.Post != nil {
		cpsStmt(forStmt.Post, env, post)
	}

	condCalls := MakeCalls()
	copyBack := MakeCalls()
	assign, isAssign := forStmt.Init.(*ast.AssignStmt)
	if isAssign && assign.Tok == token.DEFINE {
		for _, lhs := range assign.Lhs {
			copyIterationVars(lhs, env, condCalls, copyBack)
		}
	}

	var cond NodeT
	if forStmt.Cond != nil {
		cond = cpsExpr(forStmt.Cond, env, condCalls)[0].single()
	}

	makeForLoop(condCalls, cond, body, post, copyBack, label, forStmt.For,
		env, calls)
}

// Gives each part of each variable declared by 'init', if it is a short
// variable declaration, a new cell, or, for an aggregate, a new
// aggregate, that is made in 'condCalls', at the start of each
// iteration, and that starts with the value of the current one, and
// binds the variable to the new parts.  Returns the calls that copy the
// new parts' values back to the old ones, nil if there are none

func copyIterationVars(lhs ast.Expr, env *envT, condCalls, copyBack *CallsT) {
	obj := env.frontEnd.TypesInfo.Defs[lhs.(*ast.Ident)]
	if obj == nil {
		return
	}
	loopVars := env.bindings[obj]
	iterationVars := slices.Clone(loopVars)
	for i, loopVar := range loopVars {
		iterationVar := MakeVariable(loopVar.Name, loopVar.Type, loopVar.Source)
		iterationVars[i] = iterationVar
		if IsCellVariable(loopVar) {
			condCalls.BuildVarCall("makeCell", iterationVar)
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
}

// Copies the contents of the cell 'from' into the cell 'to'.
func copyCell(from *VariableT, to *VariableT, env *envT, calls *CallsT) {
	contents := env.makePartVars(from.Name, CellContentsType(from))
	calls.AddPrimopVarsCall("cellRef", contents, MakeReferenceNode(from))
	calls.BuildNoOutputCall("cellSet",
		append([]any{to}, anyNodes(references(contents))...)...)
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

func cpsRangeLoop(
	rangeStmt *ast.RangeStmt,
	label *ast.Ident,
	env *envT,
	calls *CallsT,
) {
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
	counter := &PointerLhsT{env, "cellRef", "cellSet", counterVar,
		rangeStmt.For, true}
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
		rangeLimit = MakeReferenceNode(calls.BuildCall("len", "len",
			types.Typ[types.Int], anyNodes(rangeVal)...))
		indexPrimop = "sliceIndex"
	case *types.Array:
		// The range expression is evaluated once, so a value variable
		// gets the elements of a copy of the array.  An array pointed
		// to is not copied.
		if hasValue && !isArrayPointer {
			rangeVal = valueT{freshAggregateCopy(rangeVal.single(),
				rangeType, calls)}
		}
		rangeLimit = MakeLiteral(big.NewInt(rangeType.Len()), types.Typ[types.Int])
		indexPrimop = "arrayIndex"
	}
	if hasValue && indexPrimop == "" {
		panic(fmt.Sprintf("range value over an unsupported type at %s",
			source(rangeStmt.X.Pos())))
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
				calls.AddPrimopVarsCall(indexPrimop, []*VariableT{valueVar},
					inputs...)
				valueLhs.write(valueT{MakeReferenceNode(valueVar)}, calls)
			} else {
				pointerVar := MakeVariable("v", types.NewPointer(valueType))
				calls.AddPrimopVarsCall(indexPrimop, []*VariableT{pointerVar},
					inputs...)
				valueVars := env.makePartVars("v", valueType)
				calls.AddPrimopVarsCall("pointerRef", valueVars,
					MakeReferenceNode(pointerVar))
				valueLhs.write(references(valueVars), calls)
			}
		}
		Erase(index) // no more copies are needed
		cpsStmt(rangeStmt.Body, env, calls)
		env.currentBlock.Pop()
	}

	// index += 1
	post := MakeCalls()
	index := counter.read(post).single()
	index = MakeReferenceNode(post.BuildCall("+", "index", counterType, index, 1))
	post.SetLastSource(rangeStmt.Range)
	counter.write(valueT{index}, post)
	post.SetLastSource(rangeStmt.Range)

	// index < rangeLimit
	condCalls := MakeCalls()
	index = counter.read(condCalls).single()
	condVar := condCalls.BuildCall("<", "cond", types.Typ[types.Bool], index,
		rangeLimit)
	condCalls.SetLastSource(rangeStmt.Range)

	makeForLoop(condCalls, MakeReferenceNode(condVar), body, post, nil, label,
		rangeStmt.For, env, calls)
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

// We don't do maps or anything complicated, so we assume keys are
// ints.
func rangeStmtKeyType(rangeExp ast.Expr, env *envT) types.Type {
	return types.Typ[types.UntypedInt]
}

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
//
// This is a Scheme version of what the CPS loop looks like.
// The point to all this is:
//   1. Each iteration of the loop gets a fresh iLoop binding.
//   2. The post code does not see the iLoop binding.  This means
//      that &i or a closure capturing i will get the binding
//      and value of that loop iteration and not see it change
//      for the next iteration.
//   3. The post code sees the outer binding of i, not the
//      the iloop binding.  It really should be getting the
//      iLoop binding from the next iteration.  Doing so
//      makes the expansion hard to compile to efficient code.
//      This only affects code that captures i's binding during
//      post, which is very uncommon.
//
// for i := init; cond(i); i := post { ... body ... }
// ... after ...
//
// (let ((i init))                          ; the loop's variable, used by post
//   (let ((break (lambda () ... after ...)))
//     (letrec ((top (lambda ()
//                     (let* ((iLoop i)         ; this iteration's variable
//                            (condVar cond(iLoop)))
//                       (let ((next (lambda ()
//                                     (set! i iLoop)     ; copyBack
//                                     (continue))))
//                         (if condVar
//                             (block ... body uses iLoop ... (next))
//                             (break))))))
//              (continue (lambda () ... post updates i ... (top))))
//       (top))))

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
	if copyBack != nil && copyBack.First != nil {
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
