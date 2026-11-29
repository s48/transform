// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package cps

import (
	"fmt"
	"go/types"
	"maps"
	"math/big"
	"slices"
)

// Closure conversion, done after simplification and before register
// allocation, as the register allocator requires that procedures have
// no free variables.
//
// A procedure with free variables, other than the top one, gets a
// closure: a struct with a field for each free variable, made where the
// procedure is bound.  The procedure gets the struct as a parameter
// after its continuation, and each reference to a free variable becomes
// a read of the struct's field.  Each call to the procedure passes the
// struct.  An aggregate's field holds a pointer to it, as a procedure
// refers to the variables it shares, not to copies of them.
//
// All calls are to known procedures, so a procedure's variable is only
// used as the procedure called in a procCall.  Procedures without free
// variables are not changed.  Closures are only bound by 'let', as Go
// has no recursive local procedures without first-class ones.
//
// Closures are converted innermost first, so that the free variables
// of a procedure include those of the closures made inside it.  A
// closure bound by an earlier 'let' is converted before those in the
// let's body, as calls to it in them pass its struct, which then may be
// a free variable of theirs.
//
// When there are first-class procedures the struct's first field will
// hold the procedure's code pointer.

// The types closures need, which come from the back end, as variables'
// types are native types by the time closures are converted.
type ClosureTypesT interface {
	StructType(fieldTypes []types.Type) types.Type
	PointerType(contents types.Type) types.Type
	IsAggregate(typ types.Type) bool
	IntType() types.Type
	SizeBytes(typ types.Type) int
}

func ConvertClosures(top *CallNodeT, closureTypes ClosureTypesT) {
	// The closures' structs, by the variables of their procedures.
	structs := map[*VariableT]*VariableT{}
	for _, proc := range removeNonClosures(findFreeVars(top)) {
		procVar, structVar := makeClosure(proc, structs, closureTypes)
		structs[procVar] = structVar
	}
}

// A procedure and its free variables.  The references to a free
// variable are only those directly in the procedure, not those in
// procedures inside it.  A procedure inside it that refers to the
// variable has the variable as a free variable as well, so it is a
// closure, and is converted first.  The references are then replaced
// by ones where its closure is made, which are added here.
//
// The references to a closure's variable are the procCalls that call
// it.  Each passes the closure's struct as its first argument, once
// the closure is converted, and that is the free reference.
type procFreeVarsT struct {
	proc   *CallNodeT
	parent *procFreeVarsT // the enclosing procedure
	free   map[*VariableT][]*ReferenceNodeT
}

// Returns all of the procedures in 'top', other than 'top' itself,
// with their free variables, if any, innermost first and otherwise in
// order.  This is the order closures are converted in.  Package variables are not free
// variables, but local procedures are.
//
// Each call's flag is set to its procedure nesting depth while it is
// being walked, which for a variable's binder is the depth the variable
// is bound at.  A variable referenced at a greater depth is a free
// variable of the procedures between the two.
func findFreeVars(top *CallNodeT) []*procFreeVarsT {
	procs := []*procFreeVarsT{}
	// 'enclosing' has the enclosing procedures, outermost first, so the
	// one at depth d is enclosing[d-1].
	var find func(call *CallNodeT, depth int, enclosing []*procFreeVarsT)
	find = func(call *CallNodeT, depth int, enclosing []*procFreeVarsT) {
		var mine *procFreeVarsT
		if call.CallType == ProcLambda {
			mine = &procFreeVarsT{proc: call, free: map[*VariableT][]*ReferenceNodeT{}}
			if 0 < depth {
				mine.parent = enclosing[depth-1]
			}
			enclosing = append(slices.Clip(enclosing), mine)
			depth += 1
		}
		call.flag = depth
		for _, input := range call.Inputs {
			switch input := input.(type) {
			case *CallNodeT:
				find(input, depth, enclosing)
			case *ReferenceNodeT:
				vart := input.Variable
				if vart.Binder != nil && !vart.HasFlag("package") && vart.Binder.flag < depth {
					for d := vart.Binder.flag; d < depth-1; d++ {
						enclosing[d].addFree(vart)
					}
					enclosing[depth-1].addFree(vart, input)
				}
			}
		}
		for _, next := range call.Next {
			find(next, depth, enclosing)
		}
		call.flag = 0
		if mine != nil && call != top {
			Push(&procs, mine)
		}
	}
	find(top, 0, nil)
	return procs
}

// Returns the closures in 'procs', in the same order, after removing
// the free variables that are procedures other than closures, as those
// are called directly and need no value.  Closures' structs
// are used to call them.  A procedure is a closure if it has a free
// variable that is not a procedure, or one that is a closure.  This is
// repeated until nothing changes, as a chain of calls between
// procedures in a 'letrec' can be in any order.
func removeNonClosures(procs []*procFreeVarsT) []*procFreeVarsT {
	procFree := map[*CallNodeT]*procFreeVarsT{}
	for _, proc := range procs {
		procFree[proc.proc] = proc
	}
	procOf := func(vart *VariableT) *procFreeVarsT {
		binder := vart.Binder
		return procFree[binder.Inputs[slices.Index(binder.Outputs, vart)].(*CallNodeT)]
	}
	isClosure := map[*procFreeVarsT]bool{}
	for changed := true; changed; {
		changed = false
		for _, proc := range procs {
			if isClosure[proc] {
				continue
			}
			for vart := range proc.free {
				if !isProcVariable(vart) || isClosure[procOf(vart)] {
					isClosure[proc] = true
					changed = true
					break
				}
			}
		}
	}
	closures := []*procFreeVarsT{}
	for _, proc := range procs {
		if isClosure[proc] {
			maps.DeleteFunc(proc.free, func(vart *VariableT, _ []*ReferenceNodeT) bool {
				return isProcVariable(vart) && !isClosure[procOf(vart)]
			})
			Push(&closures, proc)
		}
	}
	return closures
}

// Adds 'vart' as a free variable, along with any of its references.
func (proc *procFreeVarsT) addFree(vart *VariableT, refs ...*ReferenceNodeT) {
	proc.free[vart] = append(proc.free[vart], refs...)
}

// Whether 'vart' is bound to a procedure by a 'let' or 'letrec'.
func isProcVariable(vart *VariableT) bool {
	binder := vart.Binder
	name := binder.Primop.Name()
	if name != "let" && name != "letrec" {
		return false
	}
	return IsProcLambdaNode(binder.Inputs[slices.Index(binder.Outputs, vart)])
}

// Makes 'proc' a closure, returning its variable and the variable
// bound to its struct.  A free variable that is a closure's procedure
// has that closure's struct, from 'structs', as its value.
func makeClosure(
	proc *procFreeVarsT,
	structs map[*VariableT]*VariableT,
	closureTypes ClosureTypesT) (*VariableT, *VariableT) {

	binder := proc.proc.Parent()
	if binder == nil || binder.Primop.Name() != "let" {
		panic(fmt.Sprintf("procedure %s_%d has free variables but is not bound by 'let'",
			proc.proc.Name, proc.proc.Id))
	}
	procVar := binder.Outputs[proc.proc.Index()]
	value := func(vart *VariableT) *VariableT {
		structVar, isClosure := structs[vart]
		if isClosure {
			return structVar
		}
		return vart
	}
	fieldType := func(vart *VariableT) types.Type {
		typ := value(vart).Type
		if closureTypes.IsAggregate(typ) {
			return closureTypes.PointerType(typ)
		}
		return typ
	}
	freeVars := slices.Collect(maps.Keys(proc.free))
	// Largest first, as each field's alignment is its size, so there is
	// no padding.  Then by Id, so that the order is always the same.
	slices.SortFunc(freeVars, func(x, y *VariableT) int {
		xSize := closureTypes.SizeBytes(fieldType(x))
		ySize := closureTypes.SizeBytes(fieldType(y))
		if xSize != ySize {
			return ySize - xSize
		}
		return value(x).Id - value(y).Id
	})
	fieldTypes := Map(fieldType, freeVars)
	structType := closureTypes.StructType(fieldTypes)

	// Make the struct just before the 'let'.  The references to the free
	// variables there are free references of the enclosing procedure, if
	// the variables are free in it too.
	structVar := MakeVariable(proc.proc.Name+"Closure", structType)
	InsertCallParent(binder, MakeCall(LookupPrimop("new"), []*VariableT{structVar}))
	for i, vart := range freeVars {
		ref := MakeReferenceNode(value(vart))
		_, isParentFree := proc.parent.free[vart]
		if isParentFree {
			proc.parent.addFree(vart, ref)
		}
		fieldValue := NodeT(ref)
		if closureTypes.IsAggregate(ref.Variable.Type) {
			pointer := MakeVariable(vart.Name, fieldTypes[i])
			InsertCallParent(binder, MakeCall(LookupPrimop("aggregateToPointer"), []*VariableT{pointer}, ref))
			fieldValue = MakeReferenceNode(pointer)
		}
		field := insertFieldPointer(binder, structVar, i, vart.Name, fieldTypes[i], closureTypes)
		InsertCallParent(binder, MakeCall(LookupPrimop("pointerSet"), nil, MakeReferenceNode(field), fieldValue))
	}

	// The procedure's parameter, and the reads of its fields.
	closureVar := MakeVariable("closure", structType)
	closureVar.Binder = proc.proc
	proc.proc.Outputs = slices.Insert(proc.proc.Outputs, 1, closureVar)
	for i, vart := range freeVars {
		for _, ref := range proc.free[vart] {
			if ref.Variable == vart && vart != value(vart) {
				// A call to a closure, so the free reference is to its struct.
				ref = ref.Parent().Inputs[1].(*ReferenceNodeT)
			}
			call := ref.Parent()
			field := insertFieldPointer(call, closureVar, i, vart.Name, fieldTypes[i], closureTypes)
			fieldValue := MakeVariable(vart.Name, fieldTypes[i])
			InsertCallParent(call, MakeCall(LookupPrimop("pointerRef"), []*VariableT{fieldValue}, MakeReferenceNode(field)))
			if closureTypes.IsAggregate(ref.Variable.Type) {
				aggregate := MakeVariable(vart.Name, ref.Variable.Type)
				InsertCallParent(call,
					MakeCall(LookupPrimop("pointerToAggregate"), []*VariableT{aggregate}, MakeReferenceNode(fieldValue)))
				fieldValue = aggregate
			}
			ReplaceInput(ref, MakeReferenceNode(fieldValue))
		}
	}

	// Calls pass the struct.
	for _, ref := range procVar.Refs {
		call := ref.Parent()
		if call.Primop.Name() != "procCall" || ref.Index() != 0 {
			panic(fmt.Sprintf("procedure %s_%d is used as a value, which is not supported yet",
				proc.proc.Name, proc.proc.Id))
		}
		insertInput(call, 1, MakeReferenceNode(structVar))
	}
	return procVar, structVar
}

// Inserts fieldPointer(aggregate, i) before 'call', returning its
// output, which is named 'name'.
func insertFieldPointer(
	call *CallNodeT,
	aggregate *VariableT,
	i int,
	name string,
	fieldType types.Type,
	closureTypes ClosureTypesT) *VariableT {

	field := MakeVariable(name, closureTypes.PointerType(fieldType))
	index := MakeLiteral(big.NewInt(int64(i)), closureTypes.IntType())
	InsertCallParent(call, MakeCall(LookupPrimop("fieldPointer"), []*VariableT{field},
		MakeReferenceNode(aggregate), index))
	return field
}

// Inserts 'node' as call's i'th input.
func insertInput(call *CallNodeT, i int, node NodeT) {
	call.Inputs = slices.Insert(call.Inputs, i, nil)
	for j := i + 1; j < len(call.Inputs); j++ {
		call.Inputs[j].SetIndex(j)
	}
	call.Inputs[i] = node
	node.SetParent(call)
	node.SetIndex(i)
}
