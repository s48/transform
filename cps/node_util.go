// Copyright 2024 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Various CPS manipulation and analysis procedures.

package cps

import (
	"fmt"

	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"github.com/s48/transform/util"
)

var _ = fmt.Sprintf // suppress '"fmt" imported and not used' error

// Replace old-node with new-node, noting that a change has been made at this
// point in the tree.

func ReplaceInput(oldNode NodeT, newNode NodeT) {
	index := oldNode.Index()
	parent := oldNode.Parent()
	Erase(DetachInput(oldNode))
	lambda, isLambda := newNode.(*CallNodeT)
	if isLambda {
		AttachLambda(parent, index, lambda)
	} else {
		AttachInput(parent, index, newNode)
	}
	MarkChanged(parent)
}

// Inserts 'node' as call's i'th input, moving the inputs from i on up
// by one.
func InsertInput(call *CallNodeT, i int, node NodeT) {
	call.Inputs = slices.Insert(call.Inputs, i, nil)
	for j := i + 1; j < len(call.Inputs); j++ {
		call.Inputs[j].SetIndex(j)
	}
	call.Inputs[i] = node
	node.SetParent(call)
	node.SetIndex(i)
}

func ReplaceNext(oldNode *CallNodeT, newNode *CallNodeT) {
	index := oldNode.Index()
	parent := oldNode.Parent()
	Erase(DetachNext(oldNode))
	AttachNext(parent, newNode, index)
	MarkChanged(parent)
	MarkChanged(newNode)
}

func InsertCallParent(child *CallNodeT, newParent *CallNodeT) {
	index := child.Index()
	parent := child.Parent()
	DetachNext(child)
	AttachNext(parent, newParent, index)
	MarkChanged(parent)
	AttachNext(newParent, child, 0)
	MarkChanged(child)
}

// Starting with the parent of NODE, set the SIMPLIFIED? flags of the
// ancestors of NODE to be #F.

func MarkChanged(node NodeT) {
	start := node
	for !node.IsNil() && node.IsSimplified() {
		node.SetIsSimplified(false)
		node = node.Parent()
	}
	for !node.IsNil() {
		if node.IsSimplified() {
			for !start.IsNil() {
				if IsCallNode(start) {
					fmt.Printf("Simplified %v %s\n", start.IsSimplified(),
						CallString(start.(*CallNodeT)))
				} else {
					fmt.Printf("Simplified %v ", start.IsSimplified())
					PpCps(start)
				}
				start = start.Parent()
			}
			PpCps(TopLambda)
			panic("IsSimplified bubble\n")
		}
		node = node.Parent()
	}
}

//----------------------------------------------------------------
// This is a utility for building up a sequence of calls.  The calls
// in a CallsT are not necessarily a single basic block, just that
// control flows from First to Last.

type CallsT struct {
	First    *CallNodeT // The first
	Last     *CallNodeT // and last calls in a block.
	recent   *CallNodeT // start of most recently added calls, for adding source
	contents string     // A debug string that lists the IDs of the calls
}

func MakeCalls() *CallsT {
	return &CallsT{}
}

// A 'final' call is one that has either no continuations or
// more than one.  New calls cannot be added to a block that
// ends with final call, other than a conditional that was added
// by BuildTest, which leaves one arm open.

func (calls *CallsT) HasFinal() bool {
	return calls.Last != nil && len(calls.Last.Next) != 1
}

func (calls *CallsT) AppendCalls(more *CallsT) {
	calls.contents = fmt.Sprintf("%s [%s]", calls.contents, more.contents)
	// fmt.Printf("AppendCalls %s\n", calls.contents)
	if more == nil {
		return // nothing to do
	}
	calls.AppendCall(more.First)
	calls.Last = more.Last
}

func (calls *CallsT) AddFirst(call *CallNodeT) {
	calls.contents = fmt.Sprintf("first.%d %s", call.Id, calls.contents)
	// fmt.Printf("AddFirst %s\n  %s\n", calls.contents, CallString(call))
	if calls.First == nil {
		calls.Last = call
	} else {
		AttachNext(call, calls.First)
	}
	calls.First = call
}

func (calls *CallsT) AppendCall(call *CallNodeT) {
	calls.contents = fmt.Sprintf("%s %d", calls.contents, call.Id)
	// fmt.Printf("AppendCall %s\n  %s\n", calls.contents, CallString(call))
	if calls.First == nil {
		calls.First = call
	} else {
		AttachNext(calls.Last, call, calls.Last.openNext())
	}
	calls.Last = call
}

// The index of the last empty element of call.Next, which is where a call
// that is added after 'call' goes.  If 'call' is a conditional its other arms
// have to have been filled in already.
func (call *CallNodeT) openNext() int {
	for i := len(call.Next) - 1; 0 <= i; i-- {
		if call.Next[i] == nil {
			return i
		}
	}
	panic("no place to add a call after " + CallString(call))
}

// Puts the calls just before 'before', which is already in a tree.  Any of
// them that have no source get that of 'before'.
func (calls *CallsT) InsertBefore(before *CallNodeT) {
	if calls.First == nil {
		return
	}
	parent := before.Parent()
	index := before.Index()
	DetachNext(before)
	MarkChanged(parent)
	AttachNext(parent, calls.First, index)
	AttachNext(calls.Last, before, calls.Last.openNext())
	MarkChanged(before)

	proc := EnclosingProc(parent)
	for call := before.Parent(); call != parent; call = call.Parent() {
		if call.Source() == token.NoPos {
			call.SetSource(before.Source())
		}
		for _, input := range call.Inputs {
			if IsLambdaNode(input) {
				lambda := input.(*CallNodeT)
				removeFromProc(lambda)
				addToProc(lambda, proc)
			}
		}
	}
}

// Set a new last call in a block.

func (calls *CallsT) SetLast(call *CallNodeT) {
	calls.contents = fmt.Sprintf("%s last.%d", calls.contents, call.Id)
	// fmt.Printf("SetLast %s\n  %s\n", calls.contents, CallString(call))
	if calls.First == nil {
		calls.First = call
	}
	calls.Last = call
	calls.recent = call
}

func (calls *CallsT) SetLastSource(source token.Pos) {
	call := calls.recent
	for {
		call.source = source
		for _, vart := range call.Outputs {
			if vart != nil && vart.Source == 0 {
				vart.Source = source
			}
		}
		if call == calls.Last || len(call.Next) != 1 {
			break
		}
		call = call.Next[0]
	}
}

// Various utilities calls for making nodes.

func (calls *CallsT) AddCall(primop PrimopT, outputs []*VariableT, inputs []NodeT) {
	oldLast := calls.Last
	oldNext := 0
	if oldLast != nil {
		oldNext = oldLast.openNext()
	}
	switch primop := primop.(type) {
	case CompilatorT:
		primop.ToCps(inputs, outputs, calls)
	default:
		calls.AppendCall(MakeCall(primop, outputs, inputs...))
	}
	if oldLast == nil {
		calls.recent = calls.First
	} else {
		calls.recent = oldLast.Next[oldNext]
	}
}

func (calls *CallsT) AddPrimopVarsCall(
	primopName string,
	outputs []*VariableT,
	inputs ...NodeT,
) {
	calls.AddCall(LookupPrimop(primopName), outputs, inputs)
}

func (calls *CallsT) BuildCall(
	primopName string,
	outputName string,
	outputType types.Type,
	inputs ...any,
) *VariableT {
	output := MakeVariable(outputName, outputType)
	calls.AddCall(LookupPrimop(primopName), []*VariableT{output},
		Map(Nodeify, inputs))
	return output
}

func (calls *CallsT) BuildVarCall(
	primopName string,
	output *VariableT,
	inputs ...any,
) {
	calls.AddCall(LookupPrimop(primopName), []*VariableT{output},
		Map(Nodeify, inputs))
}

func (calls *CallsT) BuildNoOutputCall(primopName string, inputs ...any) {
	nodeInputs := Map(Nodeify, inputs)
	if primopName == "cellSet" && nodeInputs[1].NodeType() == CallNode {
		nodeInputs[1].(*CallNodeT).Name = nodeInputs[0].(*ReferenceNodeT).Variable.Name
	}
	calls.AddCall(LookupPrimop(primopName), nil, nodeInputs)
}

func (calls *CallsT) BuildFinalCall(
	primopName string,
	exits int,
	args ...any,
) *CallNodeT {
	argNodes := Map(Nodeify, args)
	call := MakeCall(LookupPrimop(primopName), nil, argNodes[exits:]...)
	call.Next = make([]*CallNodeT, exits)
	for i, next := range argNodes[0:exits] {
		AttachNext(call, next.(*CallNodeT), i)
	}
	calls.AppendCall(call)
	calls.recent = call
	return call
}

// Adds a call like 'call', which has one output, but with 'inputs'.  Returns
// its output, a new variable.
func (calls *CallsT) BuildCallLike(call *CallNodeT, inputs ...any) *VariableT {
	output := MakeVariableLike(call.Outputs[0])
	calls.AddCall(call.Primop, []*VariableT{output}, Map(Nodeify, inputs))
	calls.recent.SetSource(call.Source())
	return output
}

// Adds a conditional with two arms.  Arm 'index' is whatever is added next and
// the other one is 'other'.
func (calls *CallsT) BuildTest(
	primop PrimopT,
	index int,
	other *CallNodeT,
	inputs ...any,
) {
	test := MakeCall(primop, nil, Map(Nodeify, inputs)...)
	test.Next = make([]*CallNodeT, 2)
	AttachNext(test, other, 1-index)
	calls.AppendCall(test)
	calls.recent = test
}

func Nodeify(rawSpec any) NodeT {
	switch spec := rawSpec.(type) {
	case NodeT:
		return spec
	case *VariableT:
		return MakeReferenceNode(spec)
	case int:
		return MakeLiteral(constant.MakeInt64(int64(spec)), types.Typ[types.Int])
	case bool:
		return MakeLiteral(constant.MakeBool(spec), types.Typ[types.Bool])
	case constant.Value:
		var typ types.Type
		switch spec.Kind() {
		case constant.Int:
			typ = types.Typ[types.Int]
		case constant.Bool:
			typ = types.Typ[types.Bool]
		default:
			panic("unknown type of constant: " + spec.ExactString())
		}
		return MakeLiteral(spec, typ)
	default:
		panic(fmt.Sprintf("can't coerce to a node: %v", spec))
	}
}

//----------------------------------------------------------------
// Substituting Values For Variables
//
// Substitute VAL for VAR.  If DETACH? is true then VAL should be detached
// and so can be used instead of a copy for the first substitution.
//
// If VAL is a reference to a variable named V, it was probably introduced by
// the CPS conversion code.  In that case, the variable is renamed with the
// name of VAR.  This helps considerably when debugging the compiler.

func Substitute(vart *VariableT, val NodeT, detachVal bool) {
	if val.NodeType() == ReferenceNode {
		newVar := val.(*ReferenceNodeT).Variable
		if newVar.Name == "v" {
			newVar.Name = vart.Name
		}
	}
	refs := vart.Refs
	vart.Refs = []*ReferenceNodeT{}
	if 0 < len(refs) {
		for i, ref := range refs {
			if i == 0 && detachVal {
				ReplaceInput(ref, DetachInput(val))
			} else {
				ReplaceInput(ref, CopyNodeTree(val))
			}
		}
	} else if detachVal {
		Erase(DetachInput(val))
	}
}

//----------------------------------------------------------------
// Copying Node Trees

// Copy the node-tree `node`.  This dispatches on the type of the node.
// Variables which have been copied have the copy in their `copy` field.

func CopyNodeTree(rawNode NodeT) NodeT {
	return copyNodeTree(rawNode, nil)
}

// 'proc' is the copy of the proc lambda that 'rawNode' is in, if that is
// being copied too.
func copyNodeTree(rawNode NodeT, proc *CallNodeT) NodeT {
	switch node := rawNode.(type) {
	case *CallNodeT:
		return copyCall(node, proc)
	case *LiteralNodeT:
		return CopyLiteralNode(node)
	case *ReferenceNodeT:
		vart := node.Variable
		if vart.Copy != nil {
			vart = vart.Copy
		}
		result := MakeReferenceNode(vart)
		result.source = node.source
		return result
	default:
		panic("unknown node type")
	}
}

// The outputs' copies are put in their VARIABLE-FLAG while call is being copied.
// A copy of a lambda is put in 'proc', the copy of the proc lambda that
// 'node' is in, if that is being copied too, and otherwise in the proc
// lambda that 'node' is in.

func copyCall(node *CallNodeT, proc *CallNodeT) *CallNodeT {
	outputs := make([]*VariableT, len(node.Outputs))
	for i, oldVar := range node.Outputs {
		if oldVar != nil {
			newVar := MakeVariableLike(oldVar)
			oldVar.Copy = newVar
			outputs[i] = newVar
		}
	}
	inputs := make([]NodeT, len(node.Inputs))
	for i, input := range node.Inputs {
		inputs[i] = copyNodeTree(input, proc)
	}
	newNode := MakeCall(node.Primop, outputs, inputs...)
	newNode.CallType = node.CallType
	newNode.source = node.source
	if node.IsLambda() {
		newNode.Lambda = makeLambda(node.CallType)
		if proc != nil {
			addToProc(newNode, proc)
		} else {
			addToProc(newNode, node.Lambda.Proc)
		}
	}
	if node.CallType == ProcLambda {
		proc = newNode
	}
	newNode.Next = make([]*CallNodeT, len(node.Next))
	for i, next := range node.Next {
		AttachNext(newNode, copyNodeTree(next, proc).(*CallNodeT), i)
	}
	for _, oldVar := range node.Outputs {
		if oldVar != nil {
			oldVar.Copy = nil
		}
	}
	return newNode
}

func MakeVariableLike(oldVar *VariableT) *VariableT {
	newVar := MakeVariable(oldVar.Name, oldVar.Type)
	// Could use golang.org/x/exp.maps.Copy(newVar.Flags, oldVar.Flags)
	for k, v := range oldVar.Flags {
		newVar.Flags[k] = v
	}
	return newVar
}

// The Copy fields of 'vars', with nil for a nil variable.
func VariableCopies(vars []*VariableT) []*VariableT {
	result := make([]*VariableT, len(vars))
	for i, vart := range vars {
		if vart != nil {
			result[i] = vart.Copy
		}
	}
	return result
}

// A copy of 'call', which is not a lambda and has no lambdas as inputs,
// without its next calls.  References to variables with a Copy are to
// the copy, and the outputs' copies are in their Copy fields.
func CopyOneCall(call *CallNodeT) *CallNodeT {
	inputs := make([]NodeT, len(call.Inputs))
	for i, input := range call.Inputs {
		inputs[i] = CopyNodeTree(input)
	}
	outputs := VariableCopies(call.Outputs)
	copied := MakeCall(call.Primop, outputs, inputs...)
	copied.source = call.source
	copied.Next = make([]*CallNodeT, len(call.Next))
	return copied
}

// The variables in 'vars' that are referenced in 'node', which may be in
// lambdas in it, in the order that they are in 'vars'.
func ReferencedIn(node *CallNodeT, vars []*VariableT) []*VariableT {
	used := []*VariableT{}
	for _, vart := range vars {
		if slices.ContainsFunc(vart.Refs,
			func(ref *ReferenceNodeT) bool { return IsAncestor(ref, node) }) {

			used = append(used, vart)
		}
	}
	return used
}

// The variables that are used in 'calls', including in the calls after them
// and in lambdas, and are bound outside of them, in the order that they are
// first used.  Variables that aren't bound by a call, such as those of
// packages, are left out.
func FreeVariables(calls ...*CallNodeT) []*VariableT {
	free := []*VariableT{}
	// the variables in 'free' and those bound in 'calls'
	seen := util.NewSet[*VariableT]()
	var walk func(call *CallNodeT)
	walk = func(call *CallNodeT) {
		for _, output := range call.Outputs {
			seen.Add(output)
		}
		for _, input := range call.Inputs {
			switch input := input.(type) {
			case *CallNodeT:
				walk(input)
			case *ReferenceNodeT:
				vart := input.Variable
				if vart.Binder != nil && !seen.Contains(vart) {
					seen.Add(vart)
					free = append(free, vart)
				}
			}
		}
		for _, next := range call.Next {
			walk(next)
		}
	}
	for _, call := range calls {
		walk(call)
	}
	return free
}

// Replaces the references to each of 'vars' in 'node' with references to
// a new copy of it, and returns the copies.
func ReplaceReferences(node *CallNodeT, vars []*VariableT) []*VariableT {
	params := make([]*VariableT, len(vars))
	for i, vart := range vars {
		params[i] = MakeVariableLike(vart)
		for _, ref := range slices.Clone(vart.Refs) {
			if IsAncestor(ref, node) {
				ReplaceInput(ref, MakeReferenceNode(params[i]))
			}
		}
	}
	return params
}

//----------------------------------------------------------------
// Comparing Node Trees
//
// Whether 'x' and 'y', and the calls that follow them, do the same thing:
// they have the same primops, and the same inputs except that where 'x'
// uses a variable that it binds 'y' uses its own.  'counterparts' has the
// variables bound so far by the calls above 'x', back to where the
// comparison started, each with the variable that is in the same place
// above 'y'.
//
// Inputs that are lambdas are assumed to be different same, so this
// gives up when it finds a let or letrec that binds one.  This means
// that it won't find identical joint points.

func IdenticalCalls(
	x *CallNodeT,
	y *CallNodeT,
	counterparts map[*VariableT]*VariableT,
) bool {
	if !(x.Primop == y.Primop &&
		len(x.Inputs) == len(y.Inputs) &&
		len(x.Outputs) == len(y.Outputs) &&
		len(x.Next) == len(y.Next)) {

		return false
	}
	for i, input := range x.Inputs {
		counterpart, found := counterparts[x.InputVariable(i)]
		if !((found && y.InputVariable(i) == counterpart) ||
			SameValue(input, y.Inputs[i])) {

			return false
		}
	}
	for i, output := range x.Outputs {
		counterpart := y.Outputs[i]
		if output == nil || counterpart == nil {
			if output != counterpart {
				return false
			}
		} else if output.Type != counterpart.Type {
			// What some primops do depends on the types of their outputs.
			return false
		} else {
			counterparts[output] = counterpart
		}
	}
	for i, next := range x.Next {
		if !IdenticalCalls(next, y.Next[i], counterparts) {
			return false
		}
	}
	return true
}

// True if 'x' and 'y' are references to the same variable, or literals
// with the same value and type.
func SameValue(x NodeT, y NodeT) bool {
	if IsReferenceNode(x) && IsReferenceNode(y) {
		return x.(*ReferenceNodeT).Variable == y.(*ReferenceNodeT).Variable
	}
	if IsLiteralNode(x) && IsLiteralNode(y) {
		xLit := x.(*LiteralNodeT)
		yLit := y.(*LiteralNodeT)
		return xLit.Type == yLit.Type &&
			xLit.Value.ExactString() == yLit.Value.ExactString()
	}
	return false
}

//----------------------------------------------------------------
// Finding the lambda node called by CALL, JUMP, or RETURN

func IsCalledNode(node NodeT) bool {
	return !node.Parent().IsNil() && node == CalledNode(node.Parent())
}

func IsCalledRef(node *ReferenceNodeT) bool {
	return !node.Parent().IsNil() && node == CalledNode(node.Parent())
}

func CalledNode(node *CallNodeT) NodeT {
	if node.Primop.Name() == "jump" {
		return node.Inputs[0]
	}
	return nil
}

// Returns the lambda that 'call' calls, or nil if it is not known, as
// for a procCall of a procedure value.
func CalledLambda(call *CallNodeT) *CallNodeT {
	rawCalledNode := call.Inputs[0]
	switch calledNode := rawCalledNode.(type) {
	case *CallNodeT:
		return calledNode
	case *ReferenceNodeT:
		vart := calledNode.Variable
		binder := vart.Binder
		if binder == nil {
			return nil
		}
		switch binder.Primop.Name() {
		case "let", "letrec":
			lambda, isLambda := binder.Inputs[slices.Index(binder.Outputs, vart)].(*CallNodeT)
			if isLambda {
				return lambda
			}
		}
		if !call.IsProcCall() {
			panic("unknown called-variable binding call " + CallString(binder))
		}
		return nil
	default:
		panic("unknown called node type")
	}
}

// The variable that the lambda 'call' is bound to by a let or letrec, or
// nil if it isn't bound by one.

func LambdaBinding(call *CallNodeT) *VariableT {
	bindingCall := call.parent
	if bindingCall == nil {
		return nil
	}
	switch bindingCall.Primop.Name() {
	case "let", "letrec":
		return bindingCall.Outputs[call.index]
	default:
		return nil
	}
}

// Disconnect 'call' and return the variable it was bound to.

func UnbindLambda(call *CallNodeT) *VariableT {
	binder := call.parent
	index := call.Index()
	vars := binder.Outputs
	vart := vars[index]
	vart.Binder = nil // safety
	binder.Outputs = append(vars[0:index], vars[index+1:]...)
	DetachInput(call)
	RemoveNullInputs(binder, len(binder.Inputs)-1)
	return vart
}

//----------------------------------------------------------------
// Replace `node` with the body of its continuation.

func RemoveCall(node *CallNodeT) {
	if len(node.Next) == 1 {
		ReplaceNext(node, DetachNext(node.Next[0]))
	} else {
		panic("removing a call with other then one next call")
	}
}

// Remove all of `lambda`s unused variables.

func RemoveUnusedOutputs(node *CallNodeT) {
	pred := func(vart *VariableT) bool {
		if vart.IsUsed() {
			return true
		} else {
			EraseVariable(vart)
			return false
		}
	}
	node.Outputs = Filter(pred, node.Outputs)
}

// Remove all inputs to `node` that are empty.  `inputCount` is the number of
// non-empty inputs.

func RemoveNullInputs(node *CallNodeT, inputCount int) {
	newInputs := make([]NodeT, inputCount)
	newIndex := 0
	for _, input := range node.Inputs {
		if !IsNil(input) {
			newInputs[newIndex] = input
			input.SetIndex(newIndex)
			newIndex += 1
			if newIndex == inputCount {
				break
			}
		}
	}
	node.Inputs = newInputs
	MarkChanged(node)
}

//----------------------------------------------------------------
// Checking the scoping of identifers

// Mark all ancestors of N with FLAG

func markAncestors(node NodeT, flag int) {
	for ; !IsNil(node); node = node.Parent() {
		node.SetFlag(flag)
	}
}

// Does N have an ancestor with a set flag?

func HasMarkedAncestor(node NodeT) bool {
	for ; !IsNil(node); node = node.Parent() {
		if node.Flag() != 0 {
			return true
		}
	}
	return false
}

// Does N have an ancestor with an unset flag?

func hasUnmarkedAncestor(node NodeT) bool {
	for ; !IsNil(node); node = node.Parent() {
		if node.Flag() == 0 {
			return true
		}
	}
	return false
}

// Is ancestor an ancestor of node?

func IsAncestor(node NodeT, ancestor NodeT) bool {
	ancestor.SetFlag(1)
	result := HasMarkedAncestor(node)
	ancestor.SetFlag(0)
	return result
}

// The number of ancestors that 'node' has.

func TreeDepth(node NodeT) int {
	depth := 0
	for parent := node.Parent(); !IsNil(parent); parent = parent.Parent() {
		depth += 1
	}
	return depth
}

// Find the lowest ancestor of N that has a set flag

func MarkedAncestor(node NodeT) NodeT {
	for ; !IsNil(node); node = node.Parent() {
		if node.Flag() != 0 {
			return node
		}
	}
	return nil
}

// Unmark the ancestors of 'start', stopping when 'end' is reached

func unmarkAncestorsTo(start NodeT, end NodeT) {
	for node := start; node != end; node = node.Parent() {
		node.SetFlag(0)
	}
}

// Return the lowest node that is above all NODES

func LeastCommonAncestor(nodes []NodeT) NodeT {
	top := nodes[0]
	markAncestors(top, 1)
	for i := 0; i < len(nodes); i++ {
		newTop := MarkedAncestor(nodes[i])
		unmarkAncestorsTo(top, newTop)
		top = newTop
	}
	markAncestors(top, 0)
	return top
}

//----------------------------------------------------------------
// Generic code for finding the basic blocks in a procedure.
//
// A basic block starts with a ProcLambda or JumpLambda or with a
// CallExit whose parent has two or more next calls.  It ends
// with the first following call that has other than one next call.

type BasicBlockT interface {
	Initialize(start *CallNodeT, end *CallNodeT)
	AddNext(next BasicBlockT)
	GetEnd() *CallNodeT
}

// A BasicBlockT that is not a basic block, so that an analysis can keep
// its own data for a call in the call's Block field, by embedding this
// in a struct of that data.  Its methods are never called, as the call
// is not in a list of basic blocks.
type DummyBlockT struct{}

func (DummyBlockT) Initialize(start *CallNodeT, end *CallNodeT) {
	panic("DummyBlockT is not a basic block")
}

func (DummyBlockT) AddNext(next BasicBlockT) {
	panic("DummyBlockT is not a basic block")
}

func (DummyBlockT) GetEnd() *CallNodeT {
	panic("DummyBlockT is not a basic block")
}

// Finds the basic blocks in 'top', a procedure, using 'makeBlock' to make
// them, and sets the Block field of each call to the block that it is in.
// The blocks don't include the procedures nested in 'top', whose calls'
// Block fields are not changed.
//
// The Block fields are not cleared afterwards.  They are out of date once
// the calls have been changed, and other analyses set them too, so an
// analysis that uses them has to find the blocks itself.
func FindBasicBlocks[BB BasicBlockT](top *CallNodeT, makeBlock func() BB) []BB {
	blocks := []BB{}
	var findBlock func(start *CallNodeT) BB
	findBlock = func(start *CallNodeT) BB {
		block := makeBlock()
		blocks = append(blocks, block)
		end := start
		end.Block = block
		for len(end.Next) == 1 {
			for _, rawInput := range end.Inputs {
				if IsCallNode(rawInput) {
					input := rawInput.(*CallNodeT)
					if input.CallType == JumpLambda {
						findBlock(input)
					}
				}
			}
			end = end.Next[0]
			end.Block = block
		}
		for _, next := range end.Next {
			block.AddNext(findBlock(next))
		}
		block.Initialize(start, end)
		return block
	}
	findBlock(top)
	for _, block := range blocks {
		end := block.GetEnd()
		if end.Primop.Name() == "jump" {
			block.AddNext(CalledLambda(end).Block)
		}
	}
	return blocks
}

// A basic block struct for when only the block structure is needed.

type BlockT struct {
	Start    *CallNodeT
	End      *CallNodeT
	Next     []*BlockT
	Previous []*BlockT
}

func MakeBlock() *BlockT {
	return &BlockT{}
}

func (block *BlockT) Initialize(start *CallNodeT, end *CallNodeT) {
	block.Start = start
	block.End = end
}

func (block *BlockT) AddNext(rawNext BasicBlockT) {
	next := rawNext.(*BlockT)
	block.Next = append(block.Next, next)
	next.Previous = append(next.Previous, block)
}

func (block *BlockT) GetEnd() *CallNodeT {
	return block.End
}

//----------------------------------------------------------------
// Simple queues

type QueueT[T any] struct {
	value T
	next  *QueueT[T]
}

func (queue *QueueT[T]) Empty() bool {
	return queue.next == nil
}

func (queue *QueueT[T]) Enqueue(value T) {
	tail := queue.next
	newTail := &QueueT[T]{value: value}
	if tail == nil {
		newTail.next = newTail
	} else {
		newTail.next = tail.next
		tail.next = newTail
	}
	queue.next = newTail
}

func (queue *QueueT[T]) Dequeue() T {
	if queue.next == nil {
		panic("dequeue on empty queue")
	}
	tail := queue.next
	head := tail.next
	if head == tail {
		queue.next = nil
	} else {
		tail.next = head.next
	}
	return head.value
}

//----------------------------------------------------------------

func SortVariables(vars []*VariableT) {
	slices.SortFunc(vars, func(x, y *VariableT) int { return x.Id - y.Id })
}

//----------------------------------------------------------------
// Array comprehension routines borrowed from Scheme.

func Every[T any](predicate func(T) bool, slice []T) bool {
	for _, x := range slice {
		if !predicate(x) {
			return false
		}
	}
	return true
}

func Any[T any](predicate func(T) bool, slice []T) bool {
	for _, x := range slice {
		if predicate(x) {
			return true
		}
	}
	return false
}

func Filter[T any](predicate func(T) bool, slice []T) []T {
	result := []T{}
	for _, x := range slice {
		if predicate(x) {
			result = append(result, x)
		}
	}
	return result
}

func Map[S any, T any](function func(S) T, slice []S) []T {
	result := make([]T, len(slice))
	for i, x := range slice {
		result[i] = function(x)
	}
	return result
}

func Push[T any](slice *[]T, thing T) {
	*slice = append(*slice, thing)
}

func PushSlice[T any](slice *[]T, things []T) {
	*slice = append(*slice, things...)
}

func Last[T any](slice []T) T {
	return slice[len(slice)-1]
}
