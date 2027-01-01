// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// The types and values of value nodes, and wrapping integer literals to
// their types.

package cps

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
)

// A fixed-size integer type.  Any integer type that a back end
// converts types to must be one, so that constant folding can wrap
// results to the type's range.
type IntegerTypeT interface {
	types.Type
	IntegerSize() (numBytes int, signed bool)
}

// Wraps an integer literal's value to its type's range, as the
// arithmetic does at run time.  Literals whose type is not an
// IntegerTypeT are left as they are.
func WrapIntLiteral(lit *LiteralNodeT) {
	_, okay := lit.Type.(IntegerTypeT)
	if okay {
		lit.Value = WrapInt(lit.Constant(), lit.Type)
	}
}

// 'value' wrapped to the range of 'typ', if 'value' is an integer and
// 'typ' is an IntegerTypeT.
func WrapInt(value constant.Value, typ types.Type) constant.Value {
	integerType, okay := typ.(IntegerTypeT)
	if !okay || value.Kind() != constant.Int {
		return value
	}
	numBytes, signed := integerType.IntegerSize()
	one := constant.MakeInt64(1)
	modulus := constant.Shift(one, token.SHL, uint(numBytes*8))
	mask := constant.BinaryOp(modulus, token.SUB, one)
	// AND treats negative values as two's complement.
	value = constant.BinaryOp(value, token.AND, mask)
	if signed {
		half := constant.Shift(one, token.SHL, uint(numBytes*8-1))
		if constant.Compare(half, token.LEQ, value) {
			value = constant.BinaryOp(value, token.SUB, modulus)
		}
	}
	return value
}

// The value of 'node', if it is a literal with a constant.Value value.
func LiteralConstant(node NodeT) (constant.Value, bool) {
	if !IsLiteralNode(node) {
		return nil, false
	}
	value, isConstant := node.(*LiteralNodeT).Value.(constant.Value)
	return value, isConstant
}

// The value of 'node' if it is an integer literal that fits in an int64.
func LiteralInt(node NodeT) (int64, bool) {
	value, isConstant := LiteralConstant(node)
	if !isConstant || value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(value)
}

// The value of 'node' as 64 bits, if it is an integer literal.  Subtracting
// from an unsigned value is done by adding a literal that is too large for
// an int64, which this makes negative.
func LiteralWord(node NodeT) (int64, bool) {
	value, isConstant := LiteralConstant(node)
	if !isConstant || value.Kind() != constant.Int {
		return 0, false
	}
	signed, isInt64 := constant.Int64Val(value)
	if isInt64 {
		return signed, true
	}
	unsigned, isUint64 := constant.Uint64Val(value)
	return int64(unsigned), isUint64
}

// The type of the value of 'node', a literal or a variable reference.
func ValueType(node NodeT) types.Type {
	switch node := node.(type) {
	case *LiteralNodeT:
		return node.Type
	case *ReferenceNodeT:
		return node.Variable.Type
	}
	panic(fmt.Sprintf("no type for %v", node))
}
