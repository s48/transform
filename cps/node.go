// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
)

// The CPS intermediate language has three types of nodes: call
// nodes, reference nodes, and literal nodes.
//
// Call nodes represent a call to some primitive operation.  A call
// node has five main elements:
//   - type: one of CallExit, JumpLambda, ProcLambda
//   - primop: the primitive operator being called
//   - inputs: a slice of nodes that are the arguments to the primop
//   - outputs: variables that will be bound to the results of the call
//   - next: zero or more call nodes that represent the following
//     call to execute
// The three types of calls are:
//   - CallExit: a call that is a 'next' value of another call.
//   - JumpLambda: a label that takes arguments.
//   - ProcLambda: a procedure.
// Lambdas (JumpLambdas and ProcLambdas) have no inputs and one next
// call.  Their outputs are their parameters.
//
// Most calls have one next call.  Calls with no next call transfer
// control elsewhere: they are jumps and returns.  A call with two
// (or more, but so far it is only two) next calls is a conditional.
//
// There are three types of input nodes:
//  - Literal nodes: constants such as integers.  Every literal has a
//    type.
//  - Reference nodes: references to variables.
//  - Lambda nodes: JumpLambda and ProcLambda call nodes.
// Thus all of the interior nodes in the node tree are calls, and all
// of the leaves are literals and references.
//
// Nodes and variables are connected in the following ways:
//  - Every node except a root ProcLambda has a parent call node, to
//  which it is either an input or a next, and its index within the
//  parent's inputs or next calls.  Nodes are never shared; using a
//  subtree in two places requires copying it.
//  - Each variable is an output of exactly one call node, its binder.
//  - Variables have a slice containing the reference nodes that refer
//  to them.
//  - Variables are always in scope, in the following sense: going up
//  parent pointers from a reference node will eventually lead to the
//  referred-to variable's binder.
//  - Package-level variables are the exception to the last two: they
//  have no binder and can be referenced from anywhere.  Each
//  package-level procedure is a separate tree whose root is its
//  ProcLambda, and the trees refer to one another only through
//  package-level variables.
//
// There are several distinguished primops that are used for control
// flow:
//
//  - Let and Letrec bind variables to values.  Each has the same
//  number of inputs as outputs and binds the inputs to the outputs.
//  For Let the inputs cannot contain references to the outputs.  For
//  Letrec the inputs are always lambda nodes and can refer to
//  Letrec's outputs.  This allows for recursive calls.
//
//  - Each transfer of control (ProcCall, Jump, and Return) has an
//  additional first input, which is the place to transfer control
//  to.  The remaining inputs are bound to that place's parameters.
//
//  - ProcLambdas are first-class values and can be passed as
//  arguments, stored in memory, etc.  A ProcLambda is called using
//  the ProcCall primop, whose first input is the procedure.  It is
//  not always possible to identify which ProcLambda will be invoked
//  by a particular ProcCall.  A ProcCall always has one next call,
//  to which the procedure returns; there are no tail calls.  Other
//  primops that call procedures (see ProcCallPrimopT) can have
//  compile-time inputs between the procedure and its arguments.
//
//  - The first output of a ProcLambda is its continuation variable
//  and will be bound to the return point of the call, meaning the
//  next call of the ProcCall that called the ProcLambda.  Its other
//  outputs are bound to the ProcCall's arguments.  Returning is done
//  by a call to the Return primop, whose first input is the
//  continuation variable.  Any additional inputs to the Return are
//  bound to the outputs of the ProcCall.  The continuation variable
//  can only be referenced within its ProcLambda, and then only as the
//  first input to a Return.
//
//  - JumpLambdas are labels that take arguments.  Each is local to
//  one ProcLambda: it is bound by a Let or Letrec within that
//  ProcLambda, and its variable can only be referenced within that
//  ProcLambda, and then only as the first input to a Jump.  A Jump
//  has no next calls and instead transfers control to the JumpLambda.
//  The other inputs to the Jump are bound to the outputs of the
//  JumpLambda; this is the equivalent of Static Single Assignment's
//  phi functions.
//
//  - Conditionals are primops that have two next calls.  For example,
//  the IfLt primop has two inputs, no outputs, and two next calls.
//  If the first input is less than the second then control transfers
//  to the first next call, otherwise to the second.
//
// All of the above holds for the general form of the node tree.  The
// simplifier produces trees that have these additional properties:
//  - The inputs to Let are all lambda nodes.
//  - No lambda is called directly: the first input to every ProcCall,
//  Jump, and Return is a reference to a variable.
// Lambdas are thus bound by Let and Letrec, except for ProcLambdas
// that are used as values in other ways, such as being passed as
// arguments.  Passes generally start with simplified code, do some
// analysis followed by transformations, and then resimplify.
//
// A basic block begins with a JumpLambda, a ProcLambda, or a next
// call of a conditional.  The basic block then contains a series of
// calls with one next call each and ends with a call with no next
// calls (Jump or Return) or a conditional.  The control flow graph of
// a ProcLambda can then be constructed by adding edges from Jump
// calls to the JumpLambdas that they transfer control to.  In
// simplified code these are always known, because the first input to
// a Jump is a variable bound to a JumpLambda in the same ProcLambda.

//----------------------------------------------------------------

// Wart: We need an interface to replace Go's tokens for source data.
// token.FileSet is not an interface so we can't create our own.
var TheFileSet *token.FileSet

//----------------------------------------------------------------

type NodeTypeT int

const (
	LiteralNode = iota
	ReferenceNode
	CallNode
)

type NodeT interface {
	NodeType() NodeTypeT
	Parent() *CallNodeT
	SetParent(parent *CallNodeT)
	Index() int // index in parent's inputs
	SetIndex(index int)

	IsNil() bool
	// Is this a literal, variable references, or non-continuation
	// lambda.
	IsValue() bool

	// The simplifier applies a set of optimizing code tranformations.
	// Nodes that have been simplified are flagged and any change to a
	// node clears that flag.  There is an invariant that if a node
	// has been simplified then all of its descendents have also been
	// simplified.
	IsSimplified() bool
	SetIsSimplified(isSimplified bool)

	// Temporary marker used in analysing the node tree.  Must be set
	// back to zero upon completion.
	Flag() int
	SetFlag(flag int)

	String() string // So they're easy to print.
}

type NodeBaseT struct {
	parent     *CallNodeT
	index      int
	simplified bool
	flag       int
	source     token.Pos
}

func (node *NodeBaseT) IsSimplified() bool { return node.simplified }
func (node *NodeBaseT) SetIsSimplified(isSimplified bool) {
	node.simplified = isSimplified
}
func (node *NodeBaseT) Flag() int                   { return node.flag }
func (node *NodeBaseT) SetFlag(flag int)            { node.flag = flag }
func (node *NodeBaseT) Parent() *CallNodeT          { return node.parent }
func (node *NodeBaseT) SetParent(parent *CallNodeT) { node.parent = parent }
func (node *NodeBaseT) Index() int                  { return node.index }
func (node *NodeBaseT) SetIndex(index int)          { node.index = index }
func (node *NodeBaseT) Source() token.Pos           { return node.source }
func (node *NodeBaseT) SetSource(source token.Pos)  { node.source = source }

func IsLiteralNode(node NodeT) bool {
	return node != nil && node.NodeType() == LiteralNode
}
func IsReferenceNode(node NodeT) bool {
	return node != nil && node.NodeType() == ReferenceNode
}
func IsCallNode(node NodeT) bool {
	return node != nil && node.NodeType() == CallNode
}
func IsLambdaNode(node NodeT) bool {
	return IsCallNode(node) && node.(*CallNodeT).IsLambda()
}
func IsJumpLambdaNode(node NodeT) bool {
	return node != nil && node.NodeType() == CallNode &&
		node.(*CallNodeT).CallType == JumpLambda
}
func IsProcLambdaNode(node NodeT) bool {
	return node != nil && node.NodeType() == CallNode &&
		node.(*CallNodeT).CallType == ProcLambda
}

func IsNil(node NodeT) bool {
	return node == nil || node.IsNil()
}

//----------------------------------------------------------------

type LiteralNodeT struct {
	NodeBaseT
	Value ConstantT
	// types.Type is an easy-to-implement interface, so it's not Go specific.
	Type types.Type
}

// The constant.Value interface is closed.  In order to allow other
// kinds of constants we use our own interface, which is the same
// as constant.Value minus the Kind() method.
//
// Any two equal constants must return the same ExactStrings and any
// two unequal constants must return different ExactStrings.
type ConstantT interface {
	String() string
	ExactString() string
}

func (node *LiteralNodeT) NodeType() NodeTypeT { return LiteralNode }
func (node *LiteralNodeT) IsNil() bool         { return node == nil }
func (node *LiteralNodeT) IsValue() bool       { return true }
func (node *LiteralNodeT) String() string {
	return node.Value.ExactString()
}

func (node *LiteralNodeT) Constant() constant.Value {
	value, okay := node.Value.(constant.Value)
	if !okay {
		panic(fmt.Sprintf("Literal has non-constant.Value value: %s",
			value.ExactString()))
	}
	return value
}

// The front end gets constant.Value objects for constants so for those
// we have to use `value` as is.  In all other cases we make a new
// constant.Value.

func MakeLiteral(value any, typ types.Type) *LiteralNodeT {
	if typ == nil {
		panic("MakeLiteral got nil type\n")
	}
	v, okay := value.(constant.Value)
	if !okay {
		v = constant.Make(value)
	}
	// A nil value means that this a literal Go type, such as the type
	// argument to 'make'.  Non-nil values must have a recognized type
	// (there doesn't seem to be a way to recover an 'unknown' value
	// from a constant.Value).
	if value != nil && v.ExactString() == "unknown" {
		panic(fmt.Sprintf("MakeLiteral got unknown value with type '%s' '%T'",
			typ, value))
	}
	if typ == nil {
		panic(fmt.Sprintf("MakeLiteral got nil type '%T'", value))
	}
	return &LiteralNodeT{Value: v, Type: typ}
}

func CopyLiteralNode(node *LiteralNodeT) *LiteralNodeT {
	return &LiteralNodeT{
		Value:     node.Value,
		Type:      node.Type,
		NodeBaseT: NodeBaseT{source: node.source}}
}

//----------------------------------------------------------------

type ReferenceNodeT struct {
	NodeBaseT
	Variable *VariableT
}

func (node *ReferenceNodeT) NodeType() NodeTypeT { return ReferenceNode }
func (node *ReferenceNodeT) IsNil() bool         { return node == nil }
func (node *ReferenceNodeT) IsValue() bool       { return true }
func (node *ReferenceNodeT) String() string {
	return fmt.Sprintf("{reference %s_%d}", node.Variable.Name, node.Variable.Id)
}

func MakeReferenceNode(variable *VariableT) *ReferenceNodeT {
	node := &ReferenceNodeT{Variable: variable}
	variable.Refs = append(variable.Refs, node)
	return node
}

func IsVarReferenceNode(node NodeT, vart *VariableT) bool {
	return IsReferenceNode(node) && node.(*ReferenceNodeT).Variable == vart
}

//----------------------------------------------------------------

type CallTypeT int

const (
	CallExit   = iota // directly follows some other call
	ProcLambda        // full procedure that is passed a continuation
	JumpLambda        // only called tail-recursively and has no
	// continuation argument
)

type CallNodeT struct {
	NodeBaseT

	CallType CallTypeT
	Primop   PrimopT // the primitive operator being called
	Inputs   []NodeT
	Outputs  []*VariableT
	Next     []*CallNodeT // calls that immediately follow this one

	// the block the call is in, from the last analysis to find them (see
	// FindBasicBlocks)
	Block BasicBlockT

	Lambda *LambdaT // where a proc or jump lambda is, nil for a call exit

	Name string // for debugging
	Id   int    // ditto, and the order of lambdas in a LambdaT's sets
}

// Most calls have one Next call.  Conditionals have two or more,
// jumps and returns have none.

func (node *CallNodeT) NodeType() NodeTypeT { return CallNode }
func (node *CallNodeT) IsNil() bool         { return node == nil }
func (node *CallNodeT) IsExit() bool        { return node.CallType == CallExit }
func (node *CallNodeT) IsValue() bool       { return node.CallType != CallExit }
func (node *CallNodeT) IsLambda() bool      { return node.CallType != CallExit }

func (node *CallNodeT) InputVariable(i int) *VariableT {
	switch input := node.Inputs[i].(type) {
	case *ReferenceNodeT:
		return input.Variable
	}
	return nil
}

func (node *CallNodeT) String() string {
	return fmt.Sprintf("{call %s_%d %s}", node.Name, node.Id, CallString(node))
}

func MakeCall(primop PrimopT, outputs []*VariableT, inputs ...NodeT) *CallNodeT {
	id := NextVariableId
	NextVariableId += 1
	call := &CallNodeT{CallType: CallExit,
		Primop:  primop,
		Id:      id,
		Name:    "c",
		Inputs:  make([]NodeT, len(inputs)),
		Outputs: outputs,
		Next:    make([]*CallNodeT, 1)}
	for i, arg := range inputs {
		AttachInput(call, i, arg)
	}
	for _, output := range outputs {
		output.Binder = call
	}
	return call
}

func MakeLambda(name string, callType CallTypeT, outputs []*VariableT) *CallNodeT {
	primopName := ""
	switch callType {
	case ProcLambda:
		primopName = "procLambda"
	case JumpLambda:
		primopName = "jumpLambda"
	}
	call := MakeCall(LookupPrimop(primopName), outputs)
	call.CallType = callType
	call.Lambda = makeLambda(callType)
	call.Name = name
	return call
}

// For debugging.  This is the topmost node and has no parent.
var TopLambda *CallNodeT

//----------------------------------------------------------------
// variables
//
// types.Type is an easy-to-implement interface, so it's not Go specific.

type VariableT struct {
	Name     string
	Id       int
	Binder   *CallNodeT
	Refs     []*ReferenceNodeT
	Flags    map[string]any
	Copy     *VariableT // used when copying node trees
	Type     types.Type
	Source   token.Pos
	RegAlloc any // the register allocator's state
}

// The register assigned to a variable, for printing code after
// register allocation.  The register allocator replaces this.
var VariableRegister = func(*VariableT) RegisterT { return nil }

func (vart *VariableT) String() string {
	return fmt.Sprintf("%s_%d", vart.Name, vart.Id)
}

func (vart *VariableT) IsUsed() bool {
	return vart != nil && 0 < len(vart.Refs)
}

func (vart *VariableT) IsUnused() bool {
	return vart == nil || len(vart.Refs) == 0
}

// The flag on package-level variables, which have no binders.  The
// front end gives it a value that names the variable in a way that is
// the same in every package (see PackageNameT).
const PackageFlag = "package"

// The value of a package-level variable's PackageFlag: the import path of
// its package and its name there, which are the same in every package
// that refers to it.
type PackageNameT interface {
	PackagePath() string
	ObjectName() string
}

// A package-level procedure: its variable, which has PackageFlag, and
// the lambda that is the variable's value.
type PackageProcT struct {
	Var *VariableT
	Val *CallNodeT
}

func (vart *VariableT) HasFlag(flag string) bool {
	_, found := vart.Flags[flag]
	return found
}

var NextVariableId = 0

func MakeVariable(name string, typ types.Type, source ...token.Pos) *VariableT {
	id := NextVariableId
	NextVariableId += 1
	var src token.Pos
	if 0 < len(source) {
		src = source[0]
	}
	return &VariableT{Name: name, Id: id, Type: typ, Source: src,
		Flags: map[string]any{}}
}

// A 'cell' variable is one that holds the value of a variable in
// the source, allowing that variable to be set.  Its type is a pointer
// to the type of the contents, which is what a cell is, and it is
// bound by a 'makeCell' call.

func IsCellVariable(vart *VariableT) bool {
	return vart.Binder != nil && vart.Binder.Primop.Name() == "makeCell"
}

// A pointer type.  *types.Pointer is one, and so must be any pointer
// type that a back end converts types to.
type PointerTypeT interface {
	types.Type
	Elem() types.Type
}

// The type of the value held in a cell.
func CellContentsType(cellVar *VariableT) types.Type {
	if !IsCellVariable(cellVar) {
		panic(fmt.Sprintf("%s is not a cell variable", cellVar))
	}
	return cellVar.Type.(PointerTypeT).Elem()
}

func CopyVariable(vart *VariableT) *VariableT {
	id := NextVariableId
	NextVariableId += 1
	return &VariableT{Name: vart.Name, Id: id, Type: vart.Type, Source: vart.Source,
		Flags: maps.Clone(vart.Flags)}
}

// Safety checking.

func EraseVariable(vart *VariableT) {
	if vart.Name == "<erased>" {
		panic("variable erased twice")
	}
	if 0 < len(vart.Refs) {
		panic("erasing variable with references")
	}
	vart.Name = "<erased>"
}

//----------------------------------------------------------------------------
// This walks the tree rooted at `node` and removes all pointers that
// point into this tree from outside.
//
// Reference nodes are removed from the refs list of the variable they reference.
//
// Would be good to check for double erasures
//    (set-node-index! node '<erased>))))

func EraseAll(nodes []NodeT) {
	for _, node := range nodes {
		Erase(node)
	}
}

func Erase(rawNode NodeT) {
	if IsNil(rawNode) {
		return
	}
	switch node := rawNode.(type) {
	case *CallNodeT:
		for _, input := range node.Inputs {
			Erase(input)
		}
		for _, next := range node.Next {
			Erase(next)
		}
		for _, vart := range node.Outputs {
			EraseVariable(vart)
		}
		removeFromProc(node)
	case *LiteralNodeT:
		// nothing to do
	case *ReferenceNodeT:
		vart := node.Variable
		refs := vart.Refs
		for i, ref := range refs {
			if ref == node {
				last := len(refs) - 1
				refs[i] = refs[last] // this may be a no-op
				vart.Refs = refs[:last]
				break
			}
		}
	}
}

func ProclaimEmpty(node NodeT) {
	if !IsNil(node) {
		panic("node not empty")
	}
}

//----------------------------------------------------------------
// Disconnecting and reconnecting nodes.

func DetachInput(node NodeT) NodeT {
	parent := node.Parent()
	parent.Inputs[node.Index()] = nil
	node.SetIndex(-1)
	node.SetParent(nil)
	return node
}

func DetachNext(node *CallNodeT) *CallNodeT {
	if node.IsValue() {
		panic("detaching value call")
	}
	parent := node.Parent()
	parent.Next[node.Index()] = nil
	node.SetIndex(-1)
	node.SetParent(nil)
	return node
}

func AttachInput(parent *CallNodeT, index int, child NodeT) {
	ProclaimEmpty(child.Parent())
	ProclaimEmpty(parent.Inputs[index])
	parent.Inputs[index] = child
	child.SetParent(parent)
	child.SetIndex(index)
}

func AttachNext(parent *CallNodeT, next *CallNodeT, optionalIndex ...int) {
	index := 0
	if 0 < len(optionalIndex) {
		index = optionalIndex[0]
	}
	if next.IsLambda() {
		panic("attaching lambda as next")
	}
	if len(parent.Next) <= index {
		panic("AttachNext index too large")
	}
	ProclaimEmpty(next.parent)
	ProclaimEmpty(parent.Next[index])
	parent.Next[index] = next
	next.index = index
	next.parent = parent
}

//----------------------------------------------------------------

func CheckNode(topCall *CallNodeT) {
	refs := map[*VariableT]int{}
	var check func(rawNode NodeT, parent *CallNodeT)
	check = func(rawNode NodeT, parent *CallNodeT) {
		if rawNode.IsNil() {
			panic(fmt.Sprintf("nil node"))
		}
		if rawNode.Flag() != 0 {
			panic(fmt.Sprintf("node has flag set %+v", rawNode))
		}
		if parent != nil && rawNode.IsValue() && rawNode.Parent() != parent {
			PpCps(parent)
			panic(fmt.Sprintf("bad parent pointer %+v", rawNode))
		}
		switch node := rawNode.(type) {
		case *CallNodeT:
			if !(parent == nil || node.IsValue() ||
				(node.index < len(parent.Next) && parent.Next[node.index] == node)) {
				PpCps(parent)
				panic(fmt.Sprintf("bad parent pointer %+v", node))
			}
			if node.Primop.Name() == "letrec" {
				for _, output := range node.Outputs {
					refs[output] = 0
				}
			}
			for i, input := range node.Inputs {
				if input == nil {
					fmt.Printf("Input %d is nil ", i)
					PpCps(node)
					panic("input is nil")
				}
				if input.Parent() != node || input.Index() != i {
					PpCps(node)
					panic(fmt.Sprintf("bad parent pointer %+v", input))
				}
				check(input, node)
			}
			if node.Primop.Name() != "letrec" {
				for _, output := range node.Outputs {
					refs[output] = 0
				}
			}
			for i, next := range node.Next {
				if next == nil {
					fmt.Printf("call %s:%d next is nil: %+v\n", node.Name,
						node.Id, node)
					PpCps(node)
					panic("nil Next call")
				}
				if next.Parent() != node || next.Index() != i {
					PpCps(node)
					panic(fmt.Sprintf("bad parent pointer %+v %+v", node, next))
				}
				check(next, node)
			}
			for _, output := range node.Outputs {
				if output.Binder != node {
					fmt.Printf("%s_%d has bad binder %+v\n",
						output.Name, output.Id, output.Binder)
				}
				if len(output.Refs) != refs[output] {
					panic(fmt.Sprintf("%s_%d has %d refs but %d reference nodes",
						output.Name, output.Id, len(output.Refs), refs[output]))
				}
				delete(refs, output)
			}
		case *LiteralNodeT:
			if node.Type == nil {
				panic(fmt.Sprintf("CheckNode: literal has nil type: '%s'\n",
					node.Value.ExactString()))
			}
		case *ReferenceNodeT:
			vart := node.Variable
			// Global variables don't have binders.
			if vart.HasFlag(PackageFlag) {
				break
			}
			if vart.Binder == nil {
				panic(fmt.Sprintf("%s_%d has no binder", vart.Name, vart.Id))
			}
			count, found := refs[vart]
			if !found {
				panic(fmt.Sprintf("%s_%d referenced out of scope", vart.Name,
					vart.Id))
			}
			refs[vart] = count + 1
		}
	}
	check(topCall, nil)
	checkLambdas(topCall)
}
