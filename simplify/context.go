// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Context-dependent simplification.
//
// This is a separate pass from the regular simplifier, which resimplifies
// bottom-up after a change and so cannot let code above a call affect
// what is done to it.  The pass walks the whole tree once, carrying a
// context of the facts known at each call.  The facts are the results
// of the conditionals the call is inside of.  A conditional whose test
// is decided by the context is replaced by the next call it selects.
// The calls changed are marked, and the regular simplifier is then run
// again to clean up.  This repeats until the pass changes nothing.
//
// The context is purely lexical.  The facts are about variables, which
// are bound only once, so a fact holds wherever its variables are in
// scope.  Lambdas, procedure lambdas included, therefore get the
// context of the call they are an input to.
//
// As with the regular simplifier, each primop controls its own descent.
// Primops with nothing to do in a context use the default, which walks
// the call's lambda inputs and next calls in the same context.

package simplify

import (
	"go/constant"
	"go/token"

	. "github.com/s48/transform/cps"
)

// Primops that make use of, or add to, the context implement this.
// The method must walk the tree below 'call', either itself or by
// calling DefaultSimplifyInContext(call, context).
type ContextSimplifierT interface {
	SimplifyInContext(call *CallNodeT, context *ContextT)
}

// Runs the context-dependent pass on 'top' and then the regular
// simplifier, until the pass changes nothing.  This terminates because
// each pass that changes anything removes a conditional.
func SimplifyWithContext(top *CallNodeT) {
	for {
		simplifyCallInContext(top, makeContext())
		if top.Next[0].IsSimplified() {
			break
		}
		SimplifyNext(top)
	}
}

func simplifyCallInContext(call *CallNodeT, context *ContextT) {
	primop, okay := call.Primop.(ContextSimplifierT)
	if okay {
		primop.SimplifyInContext(call, context)
	} else {
		DefaultSimplifyInContext(call, context)
	}
}

// Walks the lambdas in call's inputs and then its next calls.  A lambda
// gets the context of the call that it is an input of, as that call is
// where its closure is made or, for a jump lambda, where it is bound.
func DefaultSimplifyInContext(call *CallNodeT, context *ContextT) {
	for _, input := range call.Inputs {
		if IsCallNode(input) {
			simplifyCallInContext(input.(*CallNodeT), context)
		}
	}
	for _, next := range call.Next {
		simplifyCallInContext(next, context)
	}
}

// For an 'if' of a bool value.
func SimplifyIfInContext(call *CallNodeT, context *ContextT) {
	simplifyTestInContext(call, token.IF, call.Inputs[0], nil, context)
}

// For a conditional, such as if< or if=, that compares its two inputs;
// 'tok' is the comparison.  A comparison of values with several parts,
// such as strings, has an input for each part, and adds no facts.
func SimplifyCondInContext(call *CallNodeT, tok token.Token, context *ContextT) {
	if len(call.Inputs) != 2 {
		DefaultSimplifyInContext(call, context)
		return
	}
	simplifyTestInContext(call, tok, call.Inputs[0], call.Inputs[1], context)
}

// If the context decides the test the conditional is replaced by the
// next call it selects.  Otherwise each next call is walked knowing the
// test's result: next call 0 is taken if the test is true.
func simplifyTestInContext(
	call *CallNodeT,
	tok token.Token,
	x NodeT,
	y NodeT,
	context *ContextT,
) {
	holds, known := context.lookup(tok, x, y)
	if known {
		next := call.Next[1]
		if holds {
			next = call.Next[0]
		}
		ReplaceNext(call, DetachNext(next))
		simplifyCallInContext(next, context)
		return
	}
	for i, next := range call.Next {
		mark := len(context.added)
		context.add(factT{tok, x, y, i == 0})
		simplifyCallInContext(next, context)
		context.undo(mark)
	}
}

//----------------------------------------------------------------
// The context

// The result of a test: x 'tok' y is 'holds'.  'tok' is token.LSS or
// token.EQL, or token.IF for the 'if' of a bool x, in which case y is
// nil.
type factT struct {
	tok   token.Token
	x     NodeT
	y     NodeT
	holds bool
}

// Facts are listed under each of the variables they refer to.  Adding
// them is undone by removing them in reverse order.
type ContextT struct {
	facts map[*VariableT][]factT
	added []*VariableT // the variables that facts were added to, in order
}

func makeContext() *ContextT {
	return &ContextT{facts: map[*VariableT][]factT{}}
}

func (context *ContextT) add(fact factT) {
	for _, node := range []NodeT{fact.x, fact.y} {
		if IsReferenceNode(node) {
			vart := node.(*ReferenceNodeT).Variable
			context.facts[vart] = append(context.facts[vart], fact)
			context.added = append(context.added, vart)
		}
	}
}

// Removes the facts added since len(context.added) was 'mark'.
func (context *ContextT) undo(mark int) {
	for mark < len(context.added) {
		last := len(context.added) - 1
		vart := context.added[last]
		context.facts[vart] = context.facts[vart][:len(context.facts[vart])-1]
		context.added = context.added[:last]
	}
}

// Returns the result of x 'tok' y if a fact decides it.  A fact decides
// a test with the same comparison and inputs.  The inputs of == can be
// in either order, and y < x being true makes x < y false.  A test of
// two values that are literals, or variables known to equal literals,
// is decided by comparing the literals.
func (context *ContextT) lookup(
	tok token.Token,
	x NodeT,
	y NodeT,
) (holds bool, known bool) {
	if tok != token.IF {
		xValue, xKnown := context.literalValue(x)
		yValue, yKnown := context.literalValue(y)
		if xKnown && yKnown {
			return constant.Compare(xValue, tok, yValue), true
		}
	}
	var vart *VariableT
	if IsReferenceNode(x) {
		vart = x.(*ReferenceNodeT).Variable
	} else if IsReferenceNode(y) {
		vart = y.(*ReferenceNodeT).Variable
	} else {
		return false, false
	}
	for _, fact := range context.facts[vart] {
		if fact.tok != tok {
			continue
		}
		if sameInput(fact.x, x) && sameInput(fact.y, y) {
			return fact.holds, true
		}
		if sameInput(fact.x, y) && sameInput(fact.y, x) {
			if tok == token.EQL {
				return fact.holds, true
			}
			if tok == token.LSS && fact.holds {
				return false, true
			}
		}
	}
	return false, false
}

// The value of 'node' if it is a literal, or a variable with a fact
// that it equals a literal.
func (context *ContextT) literalValue(node NodeT) (constant.Value, bool) {
	if !IsReferenceNode(node) {
		return LiteralConstant(node)
	}
	vart := node.(*ReferenceNodeT).Variable
	for _, fact := range context.facts[vart] {
		if fact.tok == token.EQL && fact.holds {
			other := fact.y
			if SameValue(fact.y, node) {
				other = fact.x
			}
			value, isLiteral := LiteralConstant(other)
			if isLiteral {
				return value, true
			}
		}
	}
	return nil, false
}

// SameValue, with nil matching nil for the missing y of an 'if'.
func sameInput(x NodeT, y NodeT) bool {
	if x == nil || y == nil {
		return x == y
	}
	return SameValue(x, y)
}
