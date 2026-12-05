// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package backend

import (
	"fmt"
	"go/types"
	"maps"
	"math/big"
	"slices"

	"github.com/s48/transform/cps"
)

// Closure conversion, done after simplification and before register
// allocation, as the register allocator requires that procedures have
// no free variables.
//
// A procedure value is a pointer to a closure, a struct whose first
// field is the procedure's code pointer and whose other fields hold
// the procedure's free variables, if any.  A call to a procedure value
// is a procCall whose procedure is the value.  The back end loads the
// code pointer from the closure and calls it, passing the closure as
// the first argument after the continuation.  Every
// procedure used as a value gets its closure as a parameter, whether or
// not it has free variables, so that these calls line up.  A procedure
// with no free variables that is used as a value gets a closure holding
// only its code pointer, made on the heap where the value is used.
// These could be static, once there is static data that holds code
// addresses.
//
// A method value's closure, which holds its receiver, is made by the
// back end (see MethodValuePrimopT).  The method itself has no closure
// parameter, as it has no free variables, and the back end gives it an
// entry point that replaces the closure with the receiver.  A method is
// never used as a value itself, as method expressions that are values
// are procedures that call the method.
//
// The general call is short-circuited where it is known which
// procedure is called.  The call jumps directly to the procedure's
// code, passing its closure if it has one.  A procedure that is not
// used as a value, so that all of its calls are known, has a closure
// only if it has free variables, and the closure has no code pointer.
//
// A procedure with free variables, other than the top one, has its
// closure made at the start of the body of the 'let' that binds it.  The procedure gets the
// closure as a parameter after its continuation, and each reference to
// a free variable becomes a read of the closure's field.  An
// aggregate's field holds a pointer to it, as a procedure refers to the
// variables it shares, not to copies of them.  Closures with free
// variables are only bound by 'let', as Go has no recursive local
// procedures without first-class ones.
//
// Closures are converted innermost first, so that the free variables
// of a procedure include those of the closures made inside it.  A
// closure bound by an earlier 'let' is converted before those in the
// let's body, as calls to it in them pass its closure, which then may
// be a free variable of theirs.

// The types closures need, which come from the back end, as variables'
// types are native types by the time closures are converted.
type ClosureTypesT interface {
	StructType(fieldTypes []types.Type) types.Type
	PointerType(contents types.Type) types.Type
	IsAggregate(typ types.Type) bool
	IntType() types.Type
	SizeBytes(typ types.Type) int
	ProcType() types.Type // a procedure value, a pointer to a closure
	CodeType() types.Type // a code pointer
}

type closureConverterT struct {
	types ClosureTypesT
	// The value of each closure's procedure variable: its closure, or,
	// for a closure that is used as a value, a pointer to it.
	values map[*cps.VariableT]*cps.VariableT
	// The references to closures' procedure variables, and those that
	// replaced them, which refer to the closures' values.
	moved map[*cps.ReferenceNodeT]*cps.ReferenceNodeT
}

// Returns 'top' and the procedures in it, sorted by Id.
func ConvertClosures(top *cps.CallNodeT, closureTypes ClosureTypesT) []*cps.CallNodeT {
	procs := findFreeVars(top, makeProcFreeVars)
	bindProcValues(procs, closureTypes)
	isValue := map[*cps.CallNodeT]bool{}
	for _, proc := range procs {
		isValue[proc] = slices.ContainsFunc(procVariable(proc).Refs, isValueRef)
	}
	closures := removeNonClosures(procs)
	conv := &closureConverterT{
		types:  closureTypes,
		values: map[*cps.VariableT]*cps.VariableT{},
		moved:  map[*cps.ReferenceNodeT]*cps.ReferenceNodeT{},
	}
	for _, proc := range procs {
		if isValue[proc] && !slices.Contains(closures, proc) {
			conv.makeCodeClosures(proc, procVariable(proc))
		}
	}
	for _, proc := range closures {
		conv.makeClosure(proc, isValue[proc])
	}
	result := append([]*cps.CallNodeT{top}, procs...)
	for _, proc := range result {
		proc.Block = nil
	}
	slices.SortFunc(result, func(x, y *cps.CallNodeT) int { return x.Id - y.Id })
	return result
}

// Gives each procedure that is not bound by 'let' or 'letrec' a
// variable, bound by a new 'let' just before the call that it is an
// input to.  These are procedures used as values, such as a func
// literal passed as an argument.  The new variable's one reference is
// in the same procedure as the 'let', so it is not a free variable.
func bindProcValues(procs []*cps.CallNodeT, closureTypes ClosureTypesT) {
	for _, lambda := range procs {
		call := lambda.Parent()
		name := call.Primop.Name()
		if name == "let" || name == "letrec" {
			continue
		}
		index := lambda.Index()
		vart := cps.MakeVariable(lambda.Name, closureTypes.ProcType())
		cps.DetachInput(lambda)
		cps.AttachInput(call, index, cps.MakeReferenceNode(vart))
		cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("let"), []*cps.VariableT{vart}, lambda))
	}
}

// Whether 'ref' is a reference to the procedure called by a procedure
// call.
func isCallRef(ref *cps.ReferenceNodeT) bool {
	return ref.Parent().IsCall() && ref.Index() == ref.Parent().CalledArg()
}

// Whether 'ref' is a reference to a procedure that uses the procedure as
// a value.  A methodValue uses only the method's code.
func isValueRef(ref *cps.ReferenceNodeT) bool {
	return !isCallRef(ref) && ref.Parent().Primop.Name() != "methodValue"
}

// The variable bound to 'proc' by a 'let' or 'letrec'.
func procVariable(proc *cps.CallNodeT) *cps.VariableT {
	return proc.Parent().Outputs[proc.Index()]
}

// A procedure and its free variables.  The references to a free
// variable are only those directly in the procedure, not those in
// procedures inside it.  A procedure inside it that refers to the
// variable has the variable as a free variable as well, so it is a
// closure, and is converted first.  The references are then replaced
// by ones where its closure is made, which are added here.
//
// The references to a closure's variable are the procCalls that call
// it and its uses as a value.  Once the closure is converted, each of
// these is replaced by, or passes, a reference to the closure's value,
// and that is the free reference.
//
// findFreeVars puts each procedure's procFreeVarsT in its Block field.
type procFreeVarsT struct {
	cps.DummyBlockT
	parent *cps.CallNodeT // the enclosing procedure
	free   map[*cps.VariableT][]*cps.ReferenceNodeT
}

func makeProcFreeVars() *procFreeVarsT {
	return &procFreeVarsT{free: map[*cps.VariableT][]*cps.ReferenceNodeT{}}
}

func (proc *procFreeVarsT) setParent(parent *cps.CallNodeT)                    { proc.parent = parent }
func (proc *procFreeVarsT) freeVars() map[*cps.VariableT][]*cps.ReferenceNodeT { return proc.free }

// The free variables of 'proc', from findFreeVars.
func freeVarsOf(proc *cps.CallNodeT) *procFreeVarsT {
	return proc.Block.(*procFreeVarsT)
}

// What findFreeVars puts in a procedure's Block field: the procedure's
// enclosing procedure, which is nil for 'top', and its free variables,
// with the references to each of them that are directly in the
// procedure.
type freeVarsT interface {
	cps.BasicBlockT
	setParent(parent *cps.CallNodeT)
	freeVars() map[*cps.VariableT][]*cps.ReferenceNodeT
}

// Returns all of the procedures in 'top', other than 'top' itself,
// innermost first and otherwise in order.  This is the order closures
// are converted in.  The Block field of each procedure, and of 'top',
// is set to a new freeVarsT from 'makeFreeVars', which has the
// procedure's free variables, if any.  The caller has to set them back
// to nil.  Package variables are not free variables, but local
// procedures are.
//
// Each call's flag is set to its procedure nesting depth while it is
// being walked, which for a variable's binder is the depth the variable
// is bound at.  A variable referenced at a greater depth is a free
// variable of the procedures between the two.
func findFreeVars[FV freeVarsT](top *cps.CallNodeT, makeFreeVars func() FV) []*cps.CallNodeT {
	procs := []*cps.CallNodeT{}
	// Adds 'vart' as a free variable of 'proc', along with any of its
	// references.
	addFree := func(proc *cps.CallNodeT, vart *cps.VariableT, refs ...*cps.ReferenceNodeT) {
		free := proc.Block.(FV).freeVars()
		free[vart] = append(free[vart], refs...)
	}
	// 'enclosing' has the enclosing procedures, outermost first, so the
	// one at depth d is enclosing[d-1].
	var find func(call *cps.CallNodeT, depth int, enclosing []*cps.CallNodeT)
	find = func(call *cps.CallNodeT, depth int, enclosing []*cps.CallNodeT) {
		if call.CallType == cps.ProcLambda {
			mine := makeFreeVars()
			if 0 < depth {
				mine.setParent(enclosing[depth-1])
			}
			call.Block = mine
			enclosing = append(slices.Clip(enclosing), call)
			depth += 1
		}
		call.SetFlag(depth)
		for _, input := range call.Inputs {
			switch input := input.(type) {
			case *cps.CallNodeT:
				find(input, depth, enclosing)
			case *cps.ReferenceNodeT:
				vart := input.Variable
				if vart.Binder != nil && !vart.HasFlag("package") && vart.Binder.Flag() < depth {
					for d := vart.Binder.Flag(); d < depth-1; d++ {
						addFree(enclosing[d], vart)
					}
					addFree(enclosing[depth-1], vart, input)
				}
			}
		}
		for _, next := range call.Next {
			find(next, depth, enclosing)
		}
		call.SetFlag(0)
		if call.CallType == cps.ProcLambda && call != top {
			cps.Push(&procs, call)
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
func removeNonClosures(procs []*cps.CallNodeT) []*cps.CallNodeT {
	procOf := func(vart *cps.VariableT) *cps.CallNodeT {
		binder := vart.Binder
		return binder.Inputs[slices.Index(binder.Outputs, vart)].(*cps.CallNodeT)
	}
	isClosure := map[*cps.CallNodeT]bool{}
	for changed := true; changed; {
		changed = false
		for _, proc := range procs {
			if isClosure[proc] {
				continue
			}
			for vart := range freeVarsOf(proc).free {
				if !isProcVariable(vart) || isClosure[procOf(vart)] {
					isClosure[proc] = true
					changed = true
					break
				}
			}
		}
	}
	closures := []*cps.CallNodeT{}
	for _, proc := range procs {
		if isClosure[proc] {
			maps.DeleteFunc(freeVarsOf(proc).free, func(vart *cps.VariableT, _ []*cps.ReferenceNodeT) bool {
				return isProcVariable(vart) && !isClosure[procOf(vart)]
			})
			cps.Push(&closures, proc)
		}
	}
	return closures
}

// Whether 'vart' is bound to a procedure by a 'let' or 'letrec'.
func isProcVariable(vart *cps.VariableT) bool {
	binder := vart.Binder
	name := binder.Primop.Name()
	if name != "let" && name != "letrec" {
		return false
	}
	return cps.IsProcLambdaNode(binder.Inputs[slices.Index(binder.Outputs, vart)])
}

// Converts 'proc', a package procedure bound to 'procVar', to the
// calling convention for package procedures.  Each one except a method
// takes a closure after its continuation, whether or not it is used as a
// value, as uses in other packages are not known, so that all calls to
// it line up.  Known calls pass zero.  A method has no closure, as its
// receiver is where the closure would be.
//
// Only 'proc' is changed, so that each package procedure can be
// compiled separately: it gets its closure parameter, its calls to
// package procedures pass zero, and each of its uses of one as a value
// gets a new closure that holds only the code pointer.  Package
// procedures have no free variables and are not bound by 'let' or
// 'letrec', so ConvertClosures does not see them.
func ConvertPackageProc(proc *cps.CallNodeT, procVar *cps.VariableT, closureTypes ClosureTypesT) {
	conv := &closureConverterT{
		types:  closureTypes,
		values: map[*cps.VariableT]*cps.VariableT{},
		moved:  map[*cps.ReferenceNodeT]*cps.ReferenceNodeT{},
	}
	if !procVar.HasFlag("method") {
		addClosureParam(proc, closureTypes.ProcType())
	}
	refs := []*cps.ReferenceNodeT{}
	findPackageProcRefs(proc, &refs)
	for _, ref := range refs {
		if isCallRef(ref) {
			cps.InsertInput(ref.Parent(), ref.Parent().ArgumentStart(), cps.MakeLiteral(big.NewInt(0), conv.types.IntType()))
		} else if isValueRef(ref) {
			conv.makeCodeClosure(ref)
		}
	}
}

// Adds the references in 'call' and the calls after it to package
// procedures other than methods, which have no closures.
func findPackageProcRefs(call *cps.CallNodeT, refs *[]*cps.ReferenceNodeT) {
	for _, input := range call.Inputs {
		switch input := input.(type) {
		case *cps.ReferenceNodeT:
			vart := input.Variable
			if isPackageProc(vart) && !vart.HasFlag("method") {
				cps.Push(refs, input)
			}
		case *cps.CallNodeT:
			findPackageProcRefs(input, refs)
		}
	}
	for _, next := range call.Next {
		findPackageProcRefs(next, refs)
	}
}

// Whether 'vart' is a package procedure, rather than a package variable
// or a primop.
func isPackageProc(vart *cps.VariableT) bool {
	return vart.HasFlag("package") && !vart.HasFlag("packageVar") && vart.Flags["primop"] == nil
}

// 'proc', which has no free variables and is bound to 'procVar', is used
// as a value.  It gets a closure parameter, which known calls pass as
// zero, and each use as a value gets a code closure.
func (conv *closureConverterT) makeCodeClosures(proc *cps.CallNodeT, procVar *cps.VariableT) {
	addClosureParam(proc, conv.types.ProcType())
	for _, ref := range slices.Clone(procVar.Refs) {
		if isCallRef(ref) {
			cps.InsertInput(ref.Parent(), ref.Parent().ArgumentStart(), cps.MakeLiteral(big.NewInt(0), conv.types.IntType()))
			continue
		}
		if !isValueRef(ref) {
			// A method value's method gets its receiver where the closure
			// parameter would be.
			panic(fmt.Sprintf("procedure %s_%d is used both as a value and in a method value",
				proc.Name, proc.Id))
		}
		conv.makeCodeClosure(ref)
	}
}

// 'ref', a use of a procedure with no free variables as a value, is
// replaced by a new closure that holds only the procedure's code
// pointer.
func (conv *closureConverterT) makeCodeClosure(ref *cps.ReferenceNodeT) {
	procVar := ref.Variable
	call := ref.Parent()
	structType := conv.types.StructType([]types.Type{conv.types.CodeType()})
	closure := cps.MakeVariable(procVar.Name+"Closure", structType)
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("new"), []*cps.VariableT{closure}))
	conv.setCode(call, closure, procVar)
	cps.ReplaceInput(ref, cps.MakeReferenceNode(conv.closureValue(call, closure, procVar.Name)))
}

// Makes 'proc' a closure.  A closure used as a value has the code
// pointer as its first field.
func (conv *closureConverterT) makeClosure(proc *cps.CallNodeT, isValue bool) {
	binder := proc.Parent()
	if binder == nil || binder.Primop.Name() != "let" {
		panic(fmt.Sprintf("procedure %s_%d has free variables but is not bound by 'let'",
			proc.Name, proc.Id))
	}
	procVar := procVariable(proc)
	procRefs := slices.Clone(procVar.Refs)
	free := freeVarsOf(proc)
	freeVars := slices.Collect(maps.Keys(free.free))
	// Largest first, as each field's alignment is its size, so there is
	// no padding.  Then by Id, so that the order is always the same.
	slices.SortFunc(freeVars, func(x, y *cps.VariableT) int {
		xSize := conv.types.SizeBytes(conv.fieldType(x))
		ySize := conv.types.SizeBytes(conv.fieldType(y))
		if xSize != ySize {
			return ySize - xSize
		}
		return conv.value(x).Id - conv.value(y).Id
	})
	fieldTypes := cps.Map(conv.fieldType, freeVars)
	first := 0 // the index of the first free variable's field
	if isValue {
		fieldTypes = slices.Insert(fieldTypes, 0, conv.types.CodeType())
		first = 1
	}
	structType := conv.types.StructType(fieldTypes)

	// The struct is made at the start of the let's body, where the
	// procedure is bound, for its code pointer.  The procedure gets it as
	// a parameter, and reads the free variables from it.
	body := binder.Next[0]
	structVar := cps.MakeVariable(proc.Name+"Closure", structType)
	cps.InsertCallParent(body, cps.MakeCall(cps.LookupPrimop("new"), []*cps.VariableT{structVar}))
	if isValue {
		conv.setCode(body, structVar, procVar)
	}
	closureVar := addClosureParam(proc, structType)
	for i, vart := range freeVars {
		conv.storeField(body, structVar, first+i, vart, freeVarsOf(free.parent))
		for _, ref := range free.free[vart] {
			conv.readField(ref, closureVar, first+i, vart)
		}
	}
	closureValue := structVar
	if isValue {
		closureValue = conv.closureValue(body, structVar, procVar.Name)
	}

	// Known calls pass the closure's value, which replaces the procedure
	// where it is used as a value.
	for _, ref := range procRefs {
		newRef := cps.MakeReferenceNode(closureValue)
		if isCallRef(ref) {
			cps.InsertInput(ref.Parent(), ref.Parent().ArgumentStart(), newRef)
		} else {
			cps.ReplaceInput(ref, newRef)
		}
		conv.moved[ref] = newRef
	}
	conv.values[procVar] = closureValue
}

// The value of 'vart' when it is a free variable.  If it is a closure's
// procedure, this is the closure's value.
func (conv *closureConverterT) value(vart *cps.VariableT) *cps.VariableT {
	closureValue, isClosure := conv.values[vart]
	if isClosure {
		return closureValue
	}
	return vart
}

// The type of the field that holds the free variable 'vart'.  An
// aggregate's field holds a pointer to it.
func (conv *closureConverterT) fieldType(vart *cps.VariableT) types.Type {
	typ := conv.value(vart).Type
	if conv.types.IsAggregate(typ) {
		return conv.types.PointerType(typ)
	}
	return typ
}

// Stores the value of the free variable 'vart' in field 'i' of
// 'closure', before 'body'.  The reference to the value there is a free
// reference of the enclosing procedure, 'parent', if the variable is
// free in it too.
func (conv *closureConverterT) storeField(
	body *cps.CallNodeT,
	closure *cps.VariableT,
	i int,
	vart *cps.VariableT,
	parent *procFreeVarsT,
) {
	ref := cps.MakeReferenceNode(conv.value(vart))
	_, isParentFree := parent.free[vart]
	if isParentFree {
		parent.free[vart] = append(parent.free[vart], ref)
	}
	fieldType := conv.fieldType(vart)
	fieldValue := cps.NodeT(ref)
	if conv.types.IsAggregate(ref.Variable.Type) {
		pointer := cps.MakeVariable(vart.Name, fieldType)
		cps.InsertCallParent(body, cps.MakeCall(cps.LookupPrimop("aggregateToPointer"), []*cps.VariableT{pointer}, ref))
		fieldValue = cps.MakeReferenceNode(pointer)
	}
	field := insertFieldPointer(body, closure, i, vart.Name, fieldType, conv.types)
	cps.InsertCallParent(body, cps.MakeCall(cps.LookupPrimop("pointerSet"), nil, cps.MakeReferenceNode(field), fieldValue))
}

// Replaces 'ref', a free reference to 'vart', with a read of field 'i' of
// 'closure'.  If 'vart' is a closure's procedure, 'ref' has been
// replaced by a reference to the closure's value, which is what is
// replaced.
func (conv *closureConverterT) readField(ref *cps.ReferenceNodeT, closure *cps.VariableT, i int, vart *cps.VariableT) {
	moved, isMoved := conv.moved[ref]
	if isMoved {
		ref = moved
	}
	call := ref.Parent()
	fieldType := conv.fieldType(vart)
	field := insertFieldPointer(call, closure, i, vart.Name, fieldType, conv.types)
	fieldValue := cps.MakeVariable(vart.Name, fieldType)
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("pointerRef"), []*cps.VariableT{fieldValue}, cps.MakeReferenceNode(field)))
	if conv.types.IsAggregate(ref.Variable.Type) {
		aggregate := cps.MakeVariable(vart.Name, ref.Variable.Type)
		cps.InsertCallParent(call,
			cps.MakeCall(cps.LookupPrimop("pointerToAggregate"), []*cps.VariableT{aggregate}, cps.MakeReferenceNode(fieldValue)))
		fieldValue = aggregate
	}
	cps.ReplaceInput(ref, cps.MakeReferenceNode(fieldValue))
}

// Stores the code pointer of the procedure bound to 'procVar' in the
// first field of 'closure', before 'call'.
func (conv *closureConverterT) setCode(call *cps.CallNodeT, closure *cps.VariableT, procVar *cps.VariableT) {
	codeType := conv.types.CodeType()
	field := insertFieldPointer(call, closure, 0, procVar.Name+"Code", codeType, conv.types)
	code := cps.MakeVariable(procVar.Name+"Code", codeType)
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("codePointer"), []*cps.VariableT{code}, cps.MakeReferenceNode(procVar)))
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("pointerSet"), nil, cps.MakeReferenceNode(field), cps.MakeReferenceNode(code)))
}

// Returns a procedure value pointing to 'closure', made before 'call'.
func (conv *closureConverterT) closureValue(call *cps.CallNodeT, closure *cps.VariableT, name string) *cps.VariableT {
	value := cps.MakeVariable(name, conv.types.ProcType())
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("aggregateToPointer"), []*cps.VariableT{value}, cps.MakeReferenceNode(closure)))
	return value
}

// Adds a closure parameter of type 'typ' to 'proc', after its
// continuation.
func addClosureParam(proc *cps.CallNodeT, typ types.Type) *cps.VariableT {
	closureVar := cps.MakeVariable("closure", typ)
	closureVar.Binder = proc
	proc.Outputs = slices.Insert(proc.Outputs, 1, closureVar)
	return closureVar
}

// Inserts fieldPointer(aggregate, i) before 'call', returning its
// output, which is named 'name'.
func insertFieldPointer(
	call *cps.CallNodeT,
	aggregate *cps.VariableT,
	i int,
	name string,
	fieldType types.Type,
	closureTypes ClosureTypesT,
) *cps.VariableT {
	field := cps.MakeVariable(name, closureTypes.PointerType(fieldType))
	index := cps.MakeLiteral(big.NewInt(int64(i)), closureTypes.IntType())
	cps.InsertCallParent(call, cps.MakeCall(cps.LookupPrimop("fieldPointer"), []*cps.VariableT{field},
		cps.MakeReferenceNode(aggregate), index))
	return field
}
