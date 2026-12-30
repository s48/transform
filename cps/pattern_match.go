// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

// Matching and applying the rewrite rules in pattern.go.
//
// Simplifiers can only look downward in the code (see SimplifierT).
// The calls nested in an input pattern produce the outer call's inputs,
// and so are above it.
//  Pattern: (+ (* a b) c)
//  CPS:   ((t0) (* a b))
//         ((t1) (+ t0 c))
// A rule is therefore matched from the highest of its calls, (* a b)
// above, which is always one with no calls nested in it, a 'leaf'.
// From the leaf the match goes down through the uses of the leaf's
// output to the outer call, which is the call that is rewritten.  Any
// other nested call in the pattern must also be below the leaf call;
// if one is not, the match will be found from a leaf above it.  Rules
// with no nested calls are matched at the call itself.
//
// Only the outer (lower) call is rewritten.  A nested (upper) call
// goes away once its output is no longer used.  A rule is applied
// only if every nested call goes away, as its output is used only by
// calls that go away or by the rewritten call, and if the rule does
// not increase the number of calls.  The exception is the call the
// match starts from, whose output can have other uses, provided that
// all of them are rewritten.  A match is found for each use, and then
// the matches are applied:
//
//   x := y + 3     ->  ... y + 7 ...
//   ... x + 4 ...      ... y + 8 ...
//   ... x + 5 ...
//
// If only some of x's uses were rewritten, both x and y would be live
// where only x was before.

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"

	"github.com/s48/transform/util"
)

//----------------------------------------------------------------
// Matching

type patternMatchT struct {
	rule   *patternRuleT
	root   *CallNodeT               // the call the match starts from
	inputs map[string]NodeT         // the inputs matched by pattern variables
	types  map[string]types.Type    // the types matched by type variables
	calls  map[*patternT]*CallNodeT // the calls matched by call patterns
	// The values of the computed literals in the output, set once the
	// match is complete.
	literals map[*patternT]expressionValueT
}

func makePatternMatch(rule *patternRuleT, root *CallNodeT) *patternMatchT {
	return &patternMatchT{
		rule:   rule,
		root:   root,
		inputs: map[string]NodeT{},
		types:  map[string]types.Type{},
		calls:  map[*patternT]*CallNodeT{}}
}

// A nested call may have multiple uses, each of which has to be
// checked for a match.  This requires copying the patternMatch so
// that earlier failed matches do not affect the result.  See
// climbPatternVia.
func (match *patternMatchT) copy() *patternMatchT {
	return &patternMatchT{
		rule:   match.rule,
		root:   match.root,
		inputs: maps.Clone(match.inputs),
		calls:  maps.Clone(match.calls),
		types:  maps.Clone(match.types)}
}

// Applies the first rule with no nested calls that matches 'call'.
// Returns true if a rule was applied.
func applyFlatPatterns(call *CallNodeT) bool {
	for _, rule := range flatPatternRules[patternPrimopName(call)] {
		match := makePatternMatch(rule, call)
		if matchPatternCall(rule.input, call, -1, match) && match.finishMatch() {
			match.apply()
			return true
		}
	}
	return false
}

// Applies rules with nested calls that match with 'call' as their
// highest call.  If call's output has several uses, rules are applied
// only if each use has a match, possibly of a different rule.  Returns
// true if a rule was applied.
func applyNestedPatterns(call *CallNodeT) bool {
	if len(call.Outputs) != 1 {
		return false
	}
	refs := call.Outputs[0].Refs
	if len(refs) == 0 {
		return false
	}
	// Found before any are applied, as applying one changes the uses.
	matches := make([]*patternMatchT, len(refs))
	for i, ref := range refs {
		matches[i] = matchNestedPatterns(call, ref)
		if matches[i] == nil {
			return false
		}
	}
	// Two uses can be in the same match, as in (+ x x), and so the
	// matches found for them share calls.  Only the first of those is
	// applied.  The uses that remain are matched again when 'call' is
	// resimplified, as applying a match marks call as changed.
	rewritten := map[*CallNodeT]bool{} // the calls in the applied matches
	for _, match := range matches {
		if !match.sharesCalls(rewritten) {
			for _, matched := range match.calls {
				rewritten[matched] = true
			}
			match.apply()
		}
	}
	return true
}

// Returns a match of the first rule with nested calls that matches with
// 'call' as its highest call and 'ref', a use of call's output, in the
// match, or nil if there is none.
func matchNestedPatterns(call *CallNodeT, ref *ReferenceNodeT) *patternMatchT {
	for _, leaf := range patternLeaves[patternPrimopName(call)] {
		match := makePatternMatch(leaf.rule, call)
		if matchPatternCall(leaf.pattern, call, -1, match) {
			found := climbPatternVia(leaf.pattern, ref, match)
			if found != nil {
				return found
			}
		}
	}
	return nil
}

// True if a call in 'match', other than the one the match starts from,
// is in 'calls'.
func (match *patternMatchT) sharesCalls(calls map[*CallNodeT]bool) bool {
	for _, call := range match.calls {
		if call != match.root && calls[call] {
			return true
		}
	}
	return false
}

// The call whose output 'ref' refers to has matched 'pattern'.  Match
// the call pattern that it is an argument of against the call that
// 'ref' is an input to, and so on up to the rule's input.  Returns the
// completed match (see finishMatch), or nil if there is none.
func climbPatternVia(pattern *patternT, ref *ReferenceNodeT, match *patternMatchT) *patternMatchT {
	parent := pattern.parent
	user := ref.Parent()
	if user.CallType != CallExit ||
		ref.Index() != pattern.index ||
		!matchPatternCall(parent, user, pattern.index, match) {

		return nil
	}
	if parent.parent == nil {
		if match.finishMatch() {
			return match
		}
		return nil
	}
	if len(user.Outputs) != 1 {
		return nil
	}
	// All but the last use is tried with its own copy, as a failed
	// attempt may have added to the match.
	refs := user.Outputs[0].Refs
	last := len(refs) - 1
	for _, ref := range refs[:last] {
		found := climbPatternVia(parent, ref, match.copy())
		if found != nil {
			return found
		}
	}
	return climbPatternVia(parent, refs[last], match)
}

// Matches 'call' against 'pattern', a call pattern, adding to 'match'.
// If 'skip' is not -1, the argument pattern at that index has already
// been matched.  'match' is left partly filled in if there is no match.
func matchPatternCall(pattern *patternT, call *CallNodeT, skip int, match *patternMatchT) bool {
	if patternPrimopName(call) != pattern.name {
		return false
	}
	if len(call.Inputs) != len(pattern.args) {
		panic(match.rule.failure("%s has %d inputs, not %d",
			CallString(call), len(call.Inputs), len(pattern.args)))
	}
	if pattern.typeName != "" && len(call.Outputs) != 1 {
		panic(match.rule.failure("%s has %d outputs, so it can't be given the type %s",
			CallString(call), len(call.Outputs), pattern.typeName))
	}
	if pattern.typeName != "" && !match.matchType(pattern.typeName, call.Outputs[0].Type) {
		return false
	}
	match.calls[pattern] = call
	for i, arg := range pattern.args {
		if i == skip {
			continue
		}
		input := call.Inputs[i]
		if arg.kind == callPattern {
			binder := getInputBinder(input)
			if binder == nil || !matchPatternCall(arg, binder, -1, match) {
				return false
			}
		} else if !matchPatternValue(arg, input, match) {
			return false
		}
	}
	return true
}

// Matches 'input' against 'pattern', which is not a call pattern,
// adding any binding to 'match'.
func matchPatternValue(pattern *patternT, input NodeT, match *patternMatchT) bool {
	switch pattern.kind {
	case variablePattern:
		if IsCallNode(input) {
			return false
		}
	case literalPattern, valuePattern:
		if !IsLiteralNode(input) {
			return false
		}
	}
	if !match.matchType(pattern.typeName, nodeType(input)) {
		return false
	}
	if pattern.kind == valuePattern {
		value, isConstant := literalConstant(input)
		return isConstant &&
			value.Kind() == constant.Int &&
			constant.Compare(value, token.EQL, pattern.value)
	}
	previous, found := match.inputs[pattern.name]
	if found {
		return sameValue(previous, input)
	}
	match.inputs[pattern.name] = input
	return true
}

// True if 'typ' matches the type 'name', which is "" for any type.  A
// type variable not yet matched is bound to 'typ'.
func (match *patternMatchT) matchType(name string, typ types.Type) bool {
	if name == "" {
		return true
	}
	if !isTypeVariable(name) {
		return typ == patternTypes[name]
	}
	previous, found := match.types[name]
	if found {
		return previous == typ
	}
	match.types[name] = typ
	return true
}

// The type that the type name or type variable 'name' refers to.
func (match *patternMatchT) resolveType(name string) types.Type {
	if isTypeVariable(name) {
		return match.types[name]
	}
	return patternTypes[name]
}

// The value of 'node', if it is a literal with a constant.Value value.
func literalConstant(node NodeT) (constant.Value, bool) {
	if !IsLiteralNode(node) {
		return nil, false
	}
	value, isConstant := node.(*LiteralNodeT).Value.(constant.Value)
	return value, isConstant
}

// This returns the call that produces 'input' if that call has a
// single output and is either 'root' or of a call that comes after
// 'root'.
func getInputBinder(input NodeT) *CallNodeT {
	if !IsReferenceNode(input) {
		return nil
	}
	binder := input.(*ReferenceNodeT).Variable.Binder
	if binder != nil &&
		binder.CallType == CallExit &&
		len(binder.Outputs) == 1 &&
		// This is false for all calls above the root
		// call being simplified and true for the root
		// and all calls below it.
		binder.simplified {

		return binder
	}
	return nil
}

// Finishes matching the rule once its input has matched.  The rule's
// condition must hold, its nested calls must go away, it must not
// increase the number of calls, and the computed literals in its output
// must have values, which are put in match.literals.
func (match *patternMatchT) finishMatch() bool {
	rule := match.rule
	if rule.condition != nil {
		value, okay := match.evaluateExpression(rule.condition, false)
		if !okay ||
			value.value == nil ||
			value.value.Kind() != constant.Bool ||
			!constant.BoolVal(value.value) {
			return false
		}
	}
	vanishing, okay := match.vanishingCalls()
	if !okay || 1+vanishing < rule.outputCalls {
		return false
	}
	match.literals = map[*patternT]expressionValueT{}
	return match.computeTemplateLiterals(rule.output)
}

// The number of calls matched by nested call patterns that go away once
// the outer call is rewritten: those whose outputs are used only by the
// outer call and by other calls that go away.  Returns false if one of
// them would not go away, other than the call the match started from.
// That one's other uses are checked by applyNestedPatterns.
func (match *patternMatchT) vanishingCalls() (int, bool) {
	// The outer call and the calls that go away.
	gone := util.NewSet[*CallNodeT](match.calls[match.rule.input])
	changed := true
	for changed {
		changed = false
		for _, call := range match.calls {
			if !gone.Contains(call) && usedOnlyBy(call, gone) {
				gone.Add(call)
				changed = true
			}
		}
	}
	for _, call := range match.calls {
		if !gone.Contains(call) && call != match.root {
			return 0, false
		}
	}
	return len(gone) - 1, true
}

// True if every use of call's output is an input to one of 'calls'.
func usedOnlyBy(call *CallNodeT, calls util.SetT[*CallNodeT]) bool {
	for _, ref := range call.Outputs[0].Refs {
		if !calls.Contains(ref.Parent()) {
			return false
		}
	}
	return true
}

// Computes the values of the computed literals in 'template', putting
// them in 'literals'.  Returns false if one can't be computed.
func (match *patternMatchT) computeTemplateLiterals(template *patternT) bool {
	switch template.kind {
	case expressionPattern, conversionPattern:
		value, okay := match.evaluateExpression(template, true)
		if !okay || value.value == nil {
			return false
		}
		match.literals[template] = value
	case callPattern:
		for _, arg := range template.args {
			if !match.computeTemplateLiterals(arg) {
				return false
			}
		}
	}
	return true
}

//----------------------------------------------------------------
// Rewriting

// The number of times each rule has been applied, by the rule's index,
// since the last ResetPatternUses.
var patternUses = map[int]int{}

func ResetPatternUses() {
	patternUses = map[int]int{}
}

// The number of times each rule has been applied, by the rule's index
// (see PatternRuleTexts), since the last ResetPatternUses.  Rules that
// have not been applied are missing.
func PatternUses() map[int]int {
	return patternUses
}

// Applies the matched rule by rewriting the outer call.
// Replaces 'call' with the rule's output.  New calls are added just
// above 'call', below all of the matched calls, so that every variable
// they use is in scope.
func (match *patternMatchT) apply() {
	patternUses[match.rule.index]++
	rule := match.rule
	call := match.calls[rule.input]
	var callType types.Type // the type of call's output, if it has one
	if len(call.Outputs) == 1 {
		callType = call.Outputs[0].Type
	}
	output := rule.output
	// Marked first, as the new calls are not simplified.
	MarkChanged(call)
	builder := &templateBuilderT{match, call.Source(), MakeCalls()}
	if output.kind != callPattern {
		if len(call.Outputs) != 1 || len(call.Next) != 1 {
			panic(rule.failure("%s has %d outputs and %d exits, so it can't be replaced by a value",
				CallString(call), len(call.Outputs), len(call.Next)))
		}
		value := builder.value(output)
		setCallInputs(call, []NodeT{value})
		call.Primop = LookupPrimop("let")
		return
	}
	inputs := builder.args(output)
	calls := builder.newCalls
	if calls.First != nil {
		parent := call.Parent()
		index := call.Index()
		DetachNext(call)
		AttachNext(parent, calls.First, index)
		AttachNext(calls.Last, call)
	}
	if output.typeName != "" && match.resolveType(output.typeName) != callType {
		panic(rule.failure("the output's type is not %s's", CallString(call)))
	}
	setCallInputs(call, inputs)
	call.Primop = builder.primop(output)
}

// Replaces call's inputs with 'inputs'.
func setCallInputs(call *CallNodeT, inputs []NodeT) {
	for _, input := range call.Inputs {
		Erase(DetachInput(input))
	}
	call.Inputs = make([]NodeT, len(inputs))
	for i, input := range inputs {
		AttachInput(call, i, input)
	}
}

type templateBuilderT struct {
	*patternMatchT
	source   token.Pos
	newCalls *CallsT
}

// The type of the value or call output made from 'template': its own
// type, if it has one, or, for the whole output, the type of the
// rewritten call's output, or else nil.  apply checks that the
// rewritten call has one output before replacing it with a value.
func (builder *templateBuilderT) templateType(template *patternT) types.Type {
	switch {
	case template.typeName != "":
		return builder.resolveType(template.typeName)
	case template == builder.rule.output:
		return builder.calls[builder.rule.input].Outputs[0].Type
	default:
		return nil
	}
}

// The inputs for a call made from 'template'.
func (builder *templateBuilderT) args(template *patternT) []NodeT {
	inputs := make([]NodeT, len(template.args))
	for i, arg := range template.args {
		if arg.kind == callPattern {
			inputs[i] = builder.call(arg)
		} else {
			inputs[i] = builder.value(arg)
		}
	}
	return inputs
}

// Adds a call made from 'template' to the new calls, returning a
// reference to its output, whose type is given by templateType.
func (builder *templateBuilderT) call(template *patternT) NodeT {
	inputs := builder.args(template)
	output := MakeVariable("v", builder.templateType(template))
	call := MakeCall(builder.primop(template), []*VariableT{output}, inputs...)
	call.SetSource(builder.source)
	builder.newCalls.AppendCall(call)
	return MakeReferenceNode(output)
}

// The primop for a call made from 'template'.  A conversion uses the
// conversion primop of its type.
func (builder *templateBuilderT) primop(template *patternT) PrimopT {
	if template.name != conversionName {
		return LookupPrimop(template.name)
	}
	typ := builder.resolveType(template.typeName)
	patternType, isPatternType := typ.(PatternTypeT)
	if !isPatternType || patternType.ConversionPrimop() == nil {
		panic(builder.rule.failure("%s has no conversion primop", typ))
	}
	return patternType.ConversionPrimop()
}

// The value made from 'template', which is not a call.  A computed
// literal with no type of its own has its computed type, if it has one,
// and otherwise the type given by templateType.
func (builder *templateBuilderT) value(template *patternT) NodeT {
	typ := builder.templateType(template)
	switch template.kind {
	case variablePattern:
		switch input := builder.inputs[template.name].(type) {
		case *ReferenceNodeT:
			return MakeReferenceNode(input.Variable)
		case *LiteralNodeT:
			return CopyLiteralNode(input)
		}
	case valuePattern:
		return builder.literal(template.value, typ)
	case expressionPattern, conversionPattern:
		value := builder.literals[template]
		if template.typeName == "" && value.typ != nil {
			typ = value.typ
		}
		return builder.literal(value.value, typ)
	}
	panic(fmt.Sprintf("pattern rule %s: odd template", builder.rule.text))
}

func (builder *templateBuilderT) literal(value constant.Value, typ types.Type) NodeT {
	if typ == nil {
		panic(builder.rule.failure("no type for the literal %s", value.ExactString()))
	}
	literal := MakeLiteral(value, typ)
	WrapIntLiteral(literal)
	return literal
}

func nodeType(node NodeT) types.Type {
	switch node := node.(type) {
	case *LiteralNodeT:
		return node.Type
	case *ReferenceNodeT:
		return node.Variable.Type
	}
	panic(fmt.Sprintf("no type for %v", node))
}

//----------------------------------------------------------------
// Expressions

// The value of an expression: a constant, a type, or both.  A literal
// has both, a number in a rule has no type, and a variable reference
// has no constant.
type expressionValueT struct {
	value constant.Value
	typ   types.Type
}

// Evaluates 'expression', wrapping each function's result
// to its type if 'wrap' is true.
func (match *patternMatchT) evaluateExpression(
	expression *patternT,
	wrap bool,
) (expressionValueT, bool) {
	switch expression.kind {
	case valuePattern:
		return expressionValueT{value: expression.value}, true
	case variablePattern:
		input := match.inputs[expression.name]
		value, _ := literalConstant(input)
		return expressionValueT{value: value, typ: nodeType(input)}, true
	case typePattern:
		return expressionValueT{typ: match.resolveType(expression.typeName)}, true
	case conversionPattern:
		arg, okay := match.evaluateExpression(expression.args[0], wrap)
		if !okay || arg.value == nil || arg.value.Kind() != constant.Int {
			return arg, false
		}
		typ := match.resolveType(expression.typeName)
		_, isInteger := typ.(IntegerTypeT)
		if !isInteger {
			return arg, false
		}
		return expressionValueT{wrapInt(arg.value, typ), typ}, true
	case expressionPattern:
		args := make([]expressionValueT, len(expression.args))
		for i, arg := range expression.args {
			value, okay := match.evaluateExpression(arg, wrap)
			if !okay {
				return value, false
			}
			args[i] = value
		}
		result, okay := expressionFunctions[expression.name](args)
		if okay && wrap && result.value != nil && result.typ != nil {
			result.value = wrapInt(result.value, result.typ)
		}
		return result, okay
	}
	panic(fmt.Sprintf("pattern rule %s: odd expression", match.rule.text))
}

// Returns n, and whether there is one, such that 'value', an integer, is
// 2^n.
func PowerOfTwo(value constant.Value) (int, bool) {
	if constant.Sign(value) <= 0 {
		return 0, false
	}
	log := constant.BitLen(value) - 1
	power := constant.Shift(constant.MakeInt64(1), token.SHL, uint(log))
	return log, constant.Compare(value, token.EQL, power)
}

// The functions return false if they don't apply to their arguments.
type expressionFunctionT func(args []expressionValueT) (expressionValueT, bool)

var expressionFunctions = map[string]expressionFunctionT{}

var goOpToken = map[string]token.Token{"+": token.ADD,
	"-":  token.SUB,
	"*":  token.MUL,
	"/":  token.QUO_ASSIGN, // constant.BinaryOp(QUO) gives a rational; QUO_ASSIGN truncates to an integer
	"%":  token.REM,
	"&":  token.AND,
	"|":  token.OR,
	"^":  token.XOR,
	"&^": token.AND_NOT,
}

func init() {
	for name, op := range goOpToken {
		expressionFunctions[name] = binaryExpressionFunction(op)
	}
	expressionFunctions["<<"] = shiftExpressionFunction(token.SHL)
	expressionFunctions[">>"] = shiftExpressionFunction(token.SHR)
	expressionFunctions["negate"] = func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 1) {
			return expressionValueT{}, false
		}
		return expressionValueT{constant.UnaryOp(token.SUB, args[0].value, 0), args[0].typ}, true
	}
	expressionFunctions["bitwiseNot"] = func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 1) {
			return expressionValueT{}, false
		}
		// A nonzero precision gives the unsigned complement, and zero
		// gives -x-1.
		precision := uint(0)
		typ, isInteger := args[0].typ.(IntegerTypeT)
		if isInteger {
			numBytes, signed := typ.IntegerSize()
			if !signed {
				precision = uint(numBytes * 8)
			}
		}
		return expressionValueT{constant.UnaryOp(token.XOR, args[0].value, precision), args[0].typ}, true
	}
	expressionFunctions["<"] = comparisonExpressionFunction(token.LSS)
	expressionFunctions["<="] = comparisonExpressionFunction(token.LEQ)
	expressionFunctions["=="] = comparisonExpressionFunction(token.EQL)
	expressionFunctions["!="] = comparisonExpressionFunction(token.NEQ)
	expressionFunctions["size"] = func(args []expressionValueT) (expressionValueT, bool) {
		if len(args) != 1 {
			return expressionValueT{}, false
		}
		typ, isInteger := args[0].typ.(IntegerTypeT)
		if !isInteger {
			return expressionValueT{}, false
		}
		numBytes, _ := typ.IntegerSize()
		return expressionValueT{value: constant.MakeInt64(int64(numBytes))}, true
	}
	expressionFunctions["signed"] = func(args []expressionValueT) (expressionValueT, bool) {
		if len(args) != 1 {
			return expressionValueT{}, false
		}
		typ, isInteger := args[0].typ.(IntegerTypeT)
		if !isInteger {
			return expressionValueT{}, false
		}
		_, signed := typ.IntegerSize()
		return expressionValueT{value: constant.MakeBool(signed)}, true
	}
	expressionFunctions["powerOfTwo"] = func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 1) {
			return expressionValueT{}, false
		}
		_, isPower := PowerOfTwo(args[0].value)
		return expressionValueT{value: constant.MakeBool(isPower)}, true
	}
	expressionFunctions["log2"] = func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 1) {
			return expressionValueT{}, false
		}
		log, isPower := PowerOfTwo(args[0].value)
		return expressionValueT{constant.MakeInt64(int64(log)), args[0].typ}, isPower
	}
	expressionFunctions["and"] = logicalExpressionFunction(true)
	expressionFunctions["or"] = logicalExpressionFunction(false)
	expressionFunctions["not"] = func(args []expressionValueT) (expressionValueT, bool) {
		if !booleanArgs(args, 1) {
			return expressionValueT{}, false
		}
		return expressionValueT{value: constant.MakeBool(!constant.BoolVal(args[0].value))}, true
	}
}

func binaryExpressionFunction(op token.Token) expressionFunctionT {
	return func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 2) {
			return expressionValueT{}, false
		}
		if (op == token.QUO_ASSIGN || op == token.REM) && constant.Sign(args[1].value) == 0 {
			return expressionValueT{}, false
		}
		return expressionValueT{constant.BinaryOp(args[0].value, op, args[1].value), firstType(args)}, true
	}
}

// Shift counts above this are not folded, to keep the constants from
// getting huge.  Any count of 64 or more gives the same result once
// it is wrapped.
const maxExpressionShift = 4096

// The result has the type of the value shifted.
func shiftExpressionFunction(op token.Token) expressionFunctionT {
	return func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 2) {
			return expressionValueT{}, false
		}
		count, exact := constant.Uint64Val(args[1].value)
		if !exact || maxExpressionShift < count {
			return expressionValueT{}, false
		}
		return expressionValueT{constant.Shift(args[0].value, op, uint(count)), args[0].typ}, true
	}
}

func comparisonExpressionFunction(op token.Token) expressionFunctionT {
	return func(args []expressionValueT) (expressionValueT, bool) {
		if !integerArgs(args, 2) {
			return expressionValueT{}, false
		}
		return expressionValueT{value: constant.MakeBool(constant.Compare(args[0].value, op, args[1].value))}, true
	}
}

// 'and' if 'isAnd' is true, otherwise 'or'.
func logicalExpressionFunction(isAnd bool) expressionFunctionT {
	return func(args []expressionValueT) (expressionValueT, bool) {
		if !booleanArgs(args, len(args)) {
			return expressionValueT{}, false
		}
		for _, arg := range args {
			if constant.BoolVal(arg.value) != isAnd {
				return expressionValueT{value: constant.MakeBool(!isAnd)}, true
			}
		}
		return expressionValueT{value: constant.MakeBool(isAnd)}, true
	}
}

// True if there are 'count' args and they are all integer constants.
func integerArgs(args []expressionValueT, count int) bool {
	return kindArgs(args, count, constant.Int)
}

func booleanArgs(args []expressionValueT, count int) bool {
	return kindArgs(args, count, constant.Bool)
}

func kindArgs(args []expressionValueT, count int, kind constant.Kind) bool {
	if len(args) != count {
		return false
	}
	for _, arg := range args {
		if arg.value == nil || arg.value.Kind() != kind {
			return false
		}
	}
	return true
}

// The type of the first of 'args' that has one, or nil.
func firstType(args []expressionValueT) types.Type {
	for _, arg := range args {
		if arg.typ != nil {
			return arg.typ
		}
	}
	return nil
}
