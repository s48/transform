// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package simplify

// Simplification using rewrite rules.
//
// The rules are written as s-expressions, as in the Scheme compiler's
// pattern-simplifier, and are interpreted.  A rule is
//
//   (input output)  or  (input output condition)
//
// The input is a pattern, which is matched against the code, the output
// is a template, from which the replacement code is made, and the
// optional condition is an expression, which is evaluated, as are the
// computed literals in templates.  The rule applies only if the
// condition is true.  All three are trees of patternT.
//
// Inputs are written from the outside in, the outer call first:
//
//   x           matches any value, a variable reference or a literal
//   'x          matches any literal
//   5           matches the literal 5
//   (op p ...)  matches a call to the primop 'op' whose inputs match
//               the p's
//
// A name that appears more than once must match the same value each
// time: references to the same variable, or equal literals of the same
// type.  It must be quoted every time or none of the times.
//
// Outputs are made from
//
//   x           the value that x matched
//   'x          the literal that x matched
//   5           the literal 5
//   '(f e ...)  a literal computed from the matched literals
//   (op o ...)  a call to the primop 'op'
//
// The condition and the computed literals are expressions: names bound
// to literals, numbers, and applications (f e ...) of the functions in
// expressionFunctions.  In a computed literal each function's result is
// wrapped to its type, as the arithmetic does at run time; in a
// condition the arithmetic is exact.
//
// The rules are tried in the order they were added.  The inputs of a
// call are matched only in the order written, so a rule for a
// commutative primop that should match either order is written twice.
//
// The output as a whole replaces the rewritten call, so it has the type
// of that call's output.  A computed literal has the type of its first
// operand that has one, as there are no mixed-type computations.  Other
// new calls and numbers in the output must be given types, as in
//
//   ((+ (T x) (+ y 'a)) (+ (T (+ x y)) 'a))
//
// Matching and rewriting are in pattern_match.go.

import (
	"fmt"
	"go/constant"

	. "github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

//----------------------------------------------------------------
// Rules

type patternKindT int

const (
	// x, a pattern variable.  In a pattern it matches any value and binds
	// x to it.  In a template or expression it is the value x was bound
	// to, and in a template 'x is the same, with x bound to a literal.
	variablePattern   patternKindT = iota
	literalPattern                 // 'x
	valuePattern                   // 5
	callPattern                    // (op p ...)
	expressionPattern              // '(f e ...), or (f e ...) within an expression
	typePattern                    // T within an expression
	conversionPattern              // (T e) within an expression
)

type patternT struct {
	kind  patternKindT
	name  string         // the name bound, or the primop or function
	value constant.Value // for valuePattern
	// The type that the value, or the call's output, must have or is
	// given: a type name or variable, or "" for none.  The type for
	// typePattern and conversionPattern.
	typeName string
	args     []*patternT
	// For the arguments of input call patterns, the call pattern and
	// the argument's index in it.
	parent *patternT
	index  int
}

type patternRuleT struct {
	text        string
	index       int // the rule's position in patternRules
	input       *patternT
	condition   *patternT // nil if there is none
	output      *patternT
	outputCalls int // the number of calls in the output
}

type patternRuleParserT struct {
	rule          *patternRuleT
	typeVariables util.SetT[string] // the type variables in the input
	// The names in the input, and whether each is bound to a literal.
	bound map[string]bool
}

//----------------------------------------------------------------
// Types
//
// (T x) requires that x, or the call x's output, have the type T.  T is
// either the name of a type registered with AddPatternType or a type
// variable, a single capital letter, which matches any type but must
// match the same type each time it appears.  In expressions (T e) is e
// converted to T, wrapped to T's range, and (size T) and (signed T) are
// T's size in bytes and whether it is signed.  (powerOfTwo e) is whether e
// is 2^n for some n, and (log2 e) is that n.
//
// 'convert' matches a call to any conversion primop.  A 'convert' in an
// output must be given a type, as in (T (convert x)), and is a call to
// that type's conversion primop.

// A type that can be named in rules.
type PatternTypeT interface {
	IntegerTypeT
	// The primop that converts integers to this type, or nil if there
	// is none.
	ConversionPrimop() PrimopT
}

var patternTypes = map[string]PatternTypeT{}

// Makes 'typ' the type called 'name' in rules.  Types must be added
// before the rules that use them.
func AddPatternType(name string, typ PatternTypeT) {
	patternTypes[name] = typ
}

const conversionName = "convert"

// True if 'name' is a type variable, a single capital letter.
func isTypeVariable(name string) bool {
	return len(name) == 1 && 'A' <= name[0] && name[0] <= 'Z'
}

func isTypeName(name string) bool {
	_, found := patternTypes[name]
	return found || isTypeVariable(name)
}

// A primop that converts integers from one type to another.
type ConversionPrimopT interface {
	// The type that 'call', a call to the primop, converts to.
	ConvertsTo(call *CallNodeT) PatternTypeT
}

// The type that 'call' converts to, if it is a conversion, or nil.
func conversionType(call *CallNodeT) PatternTypeT {
	primop, isConversion := call.Primop.(ConversionPrimopT)
	if isConversion {
		return primop.ConvertsTo(call)
	}
	return nil
}

// The name under which rules for calls like 'call' are filed.
func patternPrimopName(call *CallNodeT) string {
	if conversionType(call) != nil {
		return conversionName
	}
	return call.Primop.Name()
}

// If 'sexp' is (T x) for a type T, returns T and x.
func typeAnnotation(sexp *util.SExpT) (string, *util.SExpT, bool) {
	if sexp.Kind == util.SExpList &&
		len(sexp.List) == 2 &&
		sexp.List[0].Kind == util.SExpSymbol &&
		isTypeName(sexp.List[0].Symbol) {

		return sexp.List[0].Symbol, sexp.List[1], true
	} else {
		return "", nil, false
	}
}

// A call pattern in a rule's input that has no call patterns as
// arguments.
type patternLeafT struct {
	rule    *patternRuleT
	pattern *patternT
}

// Rules whose inputs have no nested calls, by the primop of their
// input.
var flatPatternRules = map[string][]*patternRuleT{}

// The leaves of the other rules, by their primops.
var patternLeaves = map[string][]patternLeafT{}

// All of the rules, in the order in which they were added.
var patternRules []*patternRuleT

// Parses the rules in 'text' and adds them to those used by the
// simplifier.
func AddPatternRules(text string) {
	for _, sexp := range util.ParseSExps(text) {
		addPatternRule(parsePatternRule(sexp))
	}
}

// The text of each rule, in the order in which they were added.  A
// rule's index is its position here.
func PatternRuleTexts() []string {
	texts := make([]string, len(patternRules))
	for i, rule := range patternRules {
		texts[i] = rule.text
	}
	return texts
}

func addPatternRule(rule *patternRuleT) {
	rule.index = len(patternRules)
	patternRules = append(patternRules, rule)
	leaves := []*patternT{}
	findPatternLeaves(rule.input, &leaves)
	if leaves[0] == rule.input {
		name := rule.input.name
		flatPatternRules[name] = append(flatPatternRules[name], rule)
	} else {
		for _, leaf := range leaves {
			patternLeaves[leaf.name] = append(patternLeaves[leaf.name],
				patternLeafT{rule, leaf})
		}
	}
}

// Adds the call patterns within 'pattern', a call pattern, that have no
// call patterns as arguments.
func findPatternLeaves(pattern *patternT, leaves *[]*patternT) {
	isLeaf := true
	for _, arg := range pattern.args {
		if arg.kind == callPattern {
			isLeaf = false
			findPatternLeaves(arg, leaves)
		}
	}
	if isLeaf {
		*leaves = append(*leaves, pattern)
	}
}

// The message for an error in 'rule'.
func (rule *patternRuleT) failure(format string, args ...any) string {
	return fmt.Sprintf("pattern rule %s: %s", rule.text,
		fmt.Sprintf(format, args...))
}

func parsePatternRule(sexp *util.SExpT) *patternRuleT {
	rule := &patternRuleT{text: sexp.String()}
	parser := &patternRuleParserT{
		rule:          rule,
		typeVariables: util.NewSet[string](),
		bound:         map[string]bool{}}
	if sexp.Kind != util.SExpList || len(sexp.List) < 2 || 3 < len(sexp.List) {
		panic(rule.failure("not (input output) or (input output condition)"))
	}
	rule.input = parser.parseInput(sexp.List[0], "")
	if rule.input.kind != callPattern {
		panic(rule.failure("the input is not a call"))
	}
	rule.output = parser.parseOutput(sexp.List[1], "")
	if len(sexp.List) == 3 {
		rule.condition = parser.parseExpression(sexp.List[2])
	}
	rule.outputCalls = countTemplateCalls(rule.output)
	return rule
}

// Parses 'sexp', part of the input.  'typeName' is the type given to it
// by an enclosing annotation, or "" if there is none.
func (parser *patternRuleParserT) parseInput(
	sexp *util.SExpT,
	typeName string,
) *patternT {
	annotation, typed, isTyped := typeAnnotation(sexp)
	if isTyped {
		parser.checkOneType(typeName, annotation)
		if isTypeVariable(annotation) {
			parser.typeVariables.Add(annotation)
		}
		return parser.parseInput(typed, annotation)
	}
	switch {
	case sexp.Kind == util.SExpInt:
		return &patternT{kind: valuePattern, value: sexpValue(sexp),
			typeName: typeName}
	case sexp.Kind == util.SExpSymbol:
		parser.checkValueName(sexp.Symbol)
		parser.bindName(sexp.Symbol, false) // bound, but not to a literal
		return &patternT{kind: variablePattern, name: sexp.Symbol,
			typeName: typeName}
	case sexp.IsQuote():
		quoted := sexp.List[1]
		switch quoted.Kind {
		case util.SExpInt:
			panic(parser.rule.failure("%s: integers aren't quoted", sexp))
		case util.SExpSymbol:
			parser.checkValueName(quoted.Symbol)
			parser.bindName(quoted.Symbol, true) // bound to a literal
			return &patternT{kind: literalPattern, name: quoted.Symbol,
				typeName: typeName}
		}
		panic(parser.rule.failure("%s: a computed literal can't be in the input",
			sexp))
	default: // necessarily a list, but Go prefers defaults
		pattern := parser.makeCallPattern(sexp, typeName)
		for i, arg := range sexp.List[1:] {
			argPattern := parser.parseInput(arg, "")
			argPattern.parent = pattern
			argPattern.index = i
			pattern.args = append(pattern.args, argPattern)
		}
		return pattern
	}
}

// Parses 'sexp', part of the output.  'typeName' is the type given to
// it by an enclosing annotation, or "" if there is none.
func (parser *patternRuleParserT) parseOutput(
	sexp *util.SExpT,
	typeName string,
) *patternT {
	annotation, typed, isTyped := typeAnnotation(sexp)
	if isTyped {
		parser.checkOneType(typeName, annotation)
		parser.checkType(annotation)
		return parser.parseOutput(typed, annotation)
	}
	switch {
	case sexp.Kind == util.SExpInt:
		return &patternT{kind: valuePattern, value: sexpValue(sexp),
			typeName: typeName}
	case sexp.Kind == util.SExpSymbol:
		parser.checkBound(sexp.Symbol)
		parser.checkUntyped(typeName, sexp)
		return &patternT{kind: variablePattern, name: sexp.Symbol}
	case sexp.IsQuote():
		quoted := sexp.List[1]
		switch quoted.Kind {
		case util.SExpInt:
			panic(parser.rule.failure("%s: integers aren't quoted", sexp))
		case util.SExpSymbol:
			parser.checkBound(quoted.Symbol)
			if !parser.bound[quoted.Symbol] {
				panic(parser.rule.failure("%s, but %s does not match a literal",
					sexp, quoted))
			}
			parser.checkUntyped(typeName, sexp)
			return &patternT{kind: variablePattern, name: quoted.Symbol}
		}
		expression := parser.parseExpression(quoted)
		if typeName != "" {
			parser.checkOneType(typeName, expression.typeName)
			expression.typeName = typeName
		}
		return expression
	default: // necessarily a list, but Go prefers defaults
		template := parser.makeCallPattern(sexp, typeName)
		// The type gives a conversion's primop.
		if template.name == conversionName && typeName == "" {
			panic(parser.rule.failure("a %s in an output needs a type",
				conversionName))
		}
		for _, arg := range sexp.List[1:] {
			argTemplate := parser.parseOutput(arg, "")
			parser.checkHasType(arg, argTemplate)
			template.args = append(template.args, argTemplate)
		}
		return template
	}
}

func (parser *patternRuleParserT) parseExpression(sexp *util.SExpT) *patternT {
	switch {
	case sexp.Kind == util.SExpInt:
		return &patternT{kind: valuePattern, value: sexpValue(sexp)}
	case sexp.Kind == util.SExpSymbol:
		if isTypeName(sexp.Symbol) {
			parser.checkType(sexp.Symbol)
			return &patternT{kind: typePattern, typeName: sexp.Symbol}
		}
		parser.checkBound(sexp.Symbol)
		return &patternT{kind: variablePattern, name: sexp.Symbol}
	case sexp.IsQuote():
		panic(parser.rule.failure("%s: expressions don't use quotes", sexp))
	default: // necessarily a list, but Go prefers defaults
		if len(sexp.List) == 0 || sexp.List[0].Kind != util.SExpSymbol {
			panic(parser.rule.failure("%s is not a function application", sexp))
		}
		name := sexp.List[0].Symbol
		var expression *patternT
		if isTypeName(name) {
			parser.checkType(name)
			if len(sexp.List) != 2 {
				panic(parser.rule.failure("%s: a conversion has one argument", sexp))
			}
			expression = &patternT{kind: conversionPattern, typeName: name}
		} else {
			_, found := expressionFunctions[name]
			if !found {
				panic(parser.rule.failure("there is no function %s", name))
			}
			expression = &patternT{kind: expressionPattern, name: name}
		}
		for _, arg := range sexp.List[1:] {
			expression.args = append(expression.args, parser.parseExpression(arg))
		}
		return expression
	}
}

func (parser *patternRuleParserT) makeCallPattern(
	sexp *util.SExpT,
	typeName string,
) *patternT {
	if len(sexp.List) == 0 || sexp.List[0].Kind != util.SExpSymbol {
		panic(parser.rule.failure("%s is not a call", sexp))
	}
	return &patternT{kind: callPattern, name: sexp.List[0].Symbol,
		typeName: typeName}
}

// Something can't have two types, 'typeName' from an enclosing
// annotation and 'other'.
func (parser *patternRuleParserT) checkOneType(typeName string, other string) {
	if typeName != "" && other != "" {
		panic(parser.rule.failure("two types, %s and %s", typeName, other))
	}
}

// A matched value, 'sexp' in the output, can't be given a type.
func (parser *patternRuleParserT) checkUntyped(typeName string, sexp *util.SExpT) {
	if typeName != "" {
		panic(parser.rule.failure("(%s %s): matched values can't be given types",
			typeName, sexp))
	}
}

// 'template', parsed from 'sexp', is an input of a call in the output.
// If it is a call or a number it must have a type.
func (parser *patternRuleParserT) checkHasType(
	sexp *util.SExpT,
	template *patternT,
) {
	if (template.kind == callPattern || template.kind == valuePattern) &&
		template.typeName == "" {

		panic(parser.rule.failure("%s needs a type", sexp))
	}
}

// Records that 'name' is in the input, quoted if 'isLiteral' is true.
// A name that appears more than once must be quoted every time or none
// of the times, as x and 'x together would match only a literal.
func (parser *patternRuleParserT) bindName(name string, isLiteral bool) {
	previous, found := parser.bound[name]
	if found && previous != isLiteral {
		panic(parser.rule.failure("%s appears both quoted and unquoted", name))
	}
	parser.bound[name] = isLiteral
}

// Type names can't be used as the names of values.
func (parser *patternRuleParserT) checkValueName(name string) {
	if isTypeName(name) {
		panic(parser.rule.failure("%s is a type", name))
	}
}

// A type variable in an output or expression must be in the input.
func (parser *patternRuleParserT) checkType(name string) {
	if isTypeVariable(name) && !parser.typeVariables.Contains(name) {
		panic(parser.rule.failure("the type %s is not in the input", name))
	}
}

func (parser *patternRuleParserT) checkBound(name string) {
	_, found := parser.bound[name]
	if !found {
		panic(parser.rule.failure("%s is not in the input", name))
	}
}

func sexpValue(sexp *util.SExpT) constant.Value {
	return constant.MakeInt64(int64(sexp.Integer))
}

func countTemplateCalls(template *patternT) int {
	if template.kind != callPattern {
		return 0
	}
	count := 1
	for _, arg := range template.args {
		count += countTemplateCalls(arg)
	}
	return count
}
