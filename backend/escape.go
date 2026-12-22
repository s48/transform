// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package backend

import (
	"fmt"
	"go/types"
	"math"
	"slices"
	"strings"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Escape analysis: finding the objects made by 'new' that a back end
// can put in the frame of the procedure that makes them, instead of on
// the heap.  It is done on the package's procedures once they have been
// simplified and closure converted, so that the closures that closure
// conversion makes are among the objects, and each procedure, including
// those nested in others, has a frame of its own.
//
// It follows the Go compiler's escape analysis.  The values are put in a
// graph of locations: each variable that may hold an address, each
// object, which holds the values stored in it, each procedure's results,
// and the heap.  An edge says that the value of one location flows to
// another, with a count of the dereferences on the way: -1 from an
// object to the variable that 'new' binds to its address, 1 from a
// pointer to a value loaded from what it points to, and 0 for a value
// passed to a parameter, stored in an object, or returned.  The fewest
// dereferences on a path from one location to another say how the
// first's value reaches the second: below zero it is the first's
// address that does, zero its value, one the values that it points to,
// and so on.  Once an address has been taken it is the address that
// flows on, so a count below zero counts as zero for the rest of the
// path.
//
// An object escapes if its address reaches a location that outlives it:
//   - the heap, which gets the values passed to procedures that aren't
//     known, kept by primops, stored in objects other than those made by
//     the same procedure, or used by primops that don't say what they do
//     with them (see EscapeEdgesT);
//   - a location that escapes;
//   - a procedure's results;
//   - a location in the same procedure that is outside a loop that the
//     object is made in, as the object's place in the frame is used
//     again each time around the loop.  The loops are the jump lambdas
//     bound by letrec, whose parameters are outside them.
// Calling a procedure value makes the values that its closure holds
// escape, but not the closure: a procedure only reads its closure's
// fields.
//
// A parameter of a procedure leaks if its value, or what it points to,
// reaches the heap, a location that escapes, or one of the procedure's
// results, as whatever is passed to the parameter then goes there too.
// The fewest dereferences on the way say what leaks: zero for the value
// itself, one for the values that it points to, and so on.  Reaching
// the results of another procedure in the same group counts as reaching
// the heap, as a parameter's leaks only name its own procedure's results.
//
// The procedures are done in groups, the strongly connected components
// of the graph of which procedures call which, each group after those
// that it calls.  Calls within a group are edges from the arguments to
// the parameters and from the callee's results to the call's outputs.
// Each parameter's leaks are recorded (see ParamLeaksT), and calls in
// later groups use them instead: an argument flows to the heap, and to
// the call's outputs, with those numbers of dereferences.  The leaks of
// the package's procedures are recorded on their variables
// (ParamLeaksFlag), for the back end to keep for the packages compiled
// later, where it puts the flag on the variables of the procedures that
// they import.
//
// As the address of an object in the frame is only stored in other
// objects in the frame made by the same procedure, and the procedures
// that it is passed to only keep it in their own frames or return it to
// their callers, it can only be used while the procedure that makes it
// is running.  An object made in a loop is dead by the time the loop
// comes around and makes another one, as its address doesn't reach
// anything outside the loop.

// The flag on the output variable of a call to 'new' whose object can
// be in the frame.
const NoEscapeFlag = "noEscape"

// The flag on a package procedure's variable that has its parameters'
// leaks, a []ParamLeaksT.  FindEscapes sets it for the procedures of the
// package being compiled, and the back end sets it beforehand for those
// of the packages compiled earlier.
const ParamLeaksFlag = "paramLeaks"

// Where a parameter's value goes: the fewest dereferences by which it
// reaches the heap, and each of its procedure's results, or NoLeak.
// Zero means that the value itself does, one the values that it points
// to, and so on.  A result past the end of Results gets nothing.
type ParamLeaksT struct {
	Heap    int
	Results []int
}

// Where a parameter's value doesn't reach.
const NoLeak = math.MaxInt32

// Implemented by primops to say where the values of their inputs go,
// by adding edges to 'graph' for 'call' (see the exported methods of
// EscapeGraphT).  The inputs of a primop that doesn't implement this
// all flow to the heap.
type EscapeEdgesT interface {
	AddEscapeEdges(graph *EscapeGraphT, call *cps.CallNodeT)
}

// A place that values flow to.
type LocationT struct {
	name      string         // for debugging
	proc      *cps.CallNodeT // the procedure that it is in, if any
	loopDepth int            // the loops in 'proc' that it is in
	object    *cps.CallNodeT // for an object, the call to 'new'
	param     bool           // whether it is a parameter of 'proc'
	result    int            // for one of 'proc's results, its index, else -1
	// The values that flow to it.
	edges   []edgeT
	escapes bool
	reason  string      // why it escapes, for debugging
	leaks   ParamLeaksT // for a parameter
	// For walkAll and walkOne.
	queued bool
	// The number of the last walk that reached this location.  If it
	// isn't the current walk, 'derefs' and 'via' are left from an earlier
	// one and are not used.
	walk int
	// The fewest dereferences on a path found so far from here to the
	// current walk's root.  Below zero, this location's address reaches
	// the root.
	derefs int
	via    *edgeT // the edge into the root on that path
}

// The value of 'source' flowing to a location, with 'derefs'
// dereferences.  For an edge into the heap, 'why' says why, for
// debugging.
type edgeT struct {
	source *LocationT
	derefs int
	why    string
}

type EscapeGraphT struct {
	// The known procedures, by their variables.
	procs map[*cps.VariableT]*cps.CallNodeT
	// The leaks of the parameters of the procedures done so far.
	leaks map[*cps.CallNodeT][]ParamLeaksT
	// The objects of the procedures done so far, for debugging.
	objects []*LocationT
	walk    int // the number of the walk being done (see walkOne)

	// The locations of the group of procedures being done, in the order
	// made, by their variables, calls to 'new', and procedures.
	group     util.SetT[*cps.CallNodeT]
	proc      *cps.CallNodeT // the procedure whose edges are being added
	heap      *LocationT
	locations []*LocationT
	vars      map[*cps.VariableT]*LocationT
	news      map[*cps.CallNodeT]*LocationT
	results   map[*cps.CallNodeT][]*LocationT
}

// Sets NoEscapeFlag on the outputs of the calls to 'new' in the package
// procedures 'procs', and in the procedures nested in them, whose
// objects can be in their procedures' frames, and ParamLeaksFlag on the
// variables of 'procs'.  If 'debug' is true it prints what it finds.
func FindEscapes(procs []cps.PackageProcT, debug bool) {
	graph := &EscapeGraphT{
		procs: map[*cps.VariableT]*cps.CallNodeT{},
		leaks: map[*cps.CallNodeT][]ParamLeaksT{},
	}
	all := []*cps.CallNodeT{}
	for _, proc := range procs {
		graph.procs[proc.Var] = proc.Val
		all = append(all, proc.Val)
		walkCalls(proc.Val, func(call *cps.CallNodeT) {
			if call.CallType == cps.ProcLambda && call != proc.Val {
				all = append(all, call)
				vart := cps.LambdaBinding(call)
				if vart != nil {
					graph.procs[vart] = call
				}
			}
		})
	}
	// The components come with each before those it calls.
	groups := util.StronglyConnectedComponents(all, graph.callees)
	for _, group := range slices.Backward(groups) {
		graph.doGroup(group)
	}
	for _, proc := range procs {
		proc.Var.Flags[ParamLeaksFlag] = graph.leaks[proc.Val]
	}
	if debug {
		graph.print(procs)
	}
}

// The known procedures that 'proc' calls.
func (graph *EscapeGraphT) callees(proc *cps.CallNodeT) []*cps.CallNodeT {
	callees := []*cps.CallNodeT{}
	procCalls(proc, func(call *cps.CallNodeT) {
		if call.IsCall() {
			callee := graph.procs[call.InputVariable(call.CalledArg())]
			if callee != nil && !slices.Contains(callees, callee) {
				callees = append(callees, callee)
			}
		}
	})
	return callees
}

//----------------------------------------------------------------
// Making the location graph.

// Finds the objects in the procedures in 'group' that escape, and the
// leaks of the procedures' parameters.
func (graph *EscapeGraphT) doGroup(group []*cps.CallNodeT) {
	graph.group = util.NewSet(group...)
	graph.heap = &LocationT{name: "the heap", escapes: true, result: -1}
	graph.locations = nil
	graph.vars = map[*cps.VariableT]*LocationT{}
	graph.news = map[*cps.CallNodeT]*LocationT{}
	graph.results = map[*cps.CallNodeT][]*LocationT{}
	for _, proc := range group {
		for _, param := range proc.Outputs[1:] {
			loc := graph.Variable(param)
			if loc != nil {
				loc.param = true
				loc.leaks.Heap = NoLeak
			}
		}
		graph.proc = proc
		procCalls(proc, graph.addEdges)
	}
	graph.walkAll()
	for _, proc := range group {
		params := proc.Outputs[1:]
		leaks := make([]ParamLeaksT, len(params))
		for i, param := range params {
			leaks[i].Heap = NoLeak
			loc := graph.vars[param]
			if loc != nil {
				leaks[i] = loc.leaks
			}
		}
		graph.leaks[proc] = leaks
	}
	for _, loc := range graph.locations {
		if loc.object != nil {
			if !loc.escapes {
				loc.object.Outputs[0].Flags[NoEscapeFlag] = true
			}
			graph.objects = append(graph.objects, loc)
		}
	}
}

// A new location called 'name', at 'binder', the call that binds or
// makes it, if any.
func (graph *EscapeGraphT) newLocation(name string, binder *cps.CallNodeT) *LocationT {
	loc := &LocationT{name: name, result: -1}
	if binder != nil {
		loc.proc = procOf(binder)
		loc.loopDepth = loopDepth(binder)
	}
	graph.locations = append(graph.locations, loc)
	return loc
}

// The location of 'vart', which is made the first time it is needed, or
// nil if 'vart' can't hold an address.
func (graph *EscapeGraphT) Variable(vart *cps.VariableT) *LocationT {
	if !mayHoldAddress(vart.Type) {
		return nil
	}
	loc := graph.vars[vart]
	if loc == nil {
		loc = graph.newLocation(vart.String(), vart.Binder)
		graph.vars[vart] = loc
	}
	return loc
}

// The location of the object that 'call', a call to 'new', makes.
func (graph *EscapeGraphT) Object(call *cps.CallNodeT) *LocationT {
	loc := graph.news[call]
	if loc == nil {
		output := call.Outputs[0]
		loc = graph.newLocation(output.String(), call)
		loc.object = call
		graph.news[call] = loc
	}
	return loc
}

// The location of result 'i' of 'proc'.
func (graph *EscapeGraphT) result(proc *cps.CallNodeT, i int) *LocationT {
	results := graph.results[proc]
	for len(results) <= i {
		loc := graph.newLocation(fmt.Sprintf("result %d of %s_%d", len(results), proc.Name, proc.Id), proc)
		loc.result = len(results)
		results = append(results, loc)
	}
	graph.results[proc] = results
	return results[i]
}

// Adds the edges for 'call', which is in the procedure being done.
func (graph *EscapeGraphT) addEdges(call *cps.CallNodeT) {
	if call.IsLambda() {
		return
	}
	primop, isEscapeEdges := call.Primop.(EscapeEdgesT)
	if isEscapeEdges {
		primop.AddEscapeEdges(graph, call)
		return
	}
	for i := range call.Inputs {
		graph.Escapes(call, i, "used by "+call.Primop.Name())
	}
}

// The heap, which outlives everything.
func (graph *EscapeGraphT) Heap() *LocationT {
	return graph.heap
}

// The location of input 'i' of 'call', or nil if it isn't a variable that
// may hold an address.
func (graph *EscapeGraphT) Input(call *cps.CallNodeT, i int) *LocationT {
	vart := call.InputVariable(i)
	if vart == nil {
		return nil
	}
	return graph.Variable(vart)
}

// The location of output 'i' of 'call', or nil if it can't hold an
// address.
func (graph *EscapeGraphT) Output(call *cps.CallNodeT, i int) *LocationT {
	return graph.Variable(call.Outputs[i])
}

// The location of result 'i' of the procedure being done.
func (graph *EscapeGraphT) Result(i int) *LocationT {
	return graph.result(graph.proc, i)
}

// The location of the object made by a call to 'new' in the procedure
// being done that input 0 of 'call' points into, or nil if there isn't
// one.  The pointer is the object or is made from it by primops that make
// pointers into their inputs.
func (graph *EscapeGraphT) StoredInto(call *cps.CallNodeT) *LocationT {
	vart := call.InputVariable(0)
	for vart != nil {
		binder := vart.Binder
		if binder == nil || binder.IsLambda() {
			return nil
		}
		if binder.Primop.Name() == "new" {
			if procOf(binder) != graph.proc {
				return nil
			}
			return graph.Object(binder)
		}
		pointerInto, isPointerInto := binder.Primop.(cps.PointerIntoInputT)
		if !isPointerInto {
			return nil
		}
		next := (*cps.VariableT)(nil)
		for i := range binder.Inputs {
			if pointerInto.PointerIntoInput(binder, i) {
				next = binder.InputVariable(i)
				break
			}
		}
		vart = next
	}
	return nil
}

// Adds an edge from 'source' to 'loc', with 'derefs' dereferences, if both
// are there.  For an edge to the heap, 'why' says why, for debugging.
func (graph *EscapeGraphT) AddEdge(loc *LocationT, source *LocationT, derefs int, why string) {
	if loc != nil && source != nil {
		loc.edges = append(loc.edges, edgeT{source: source, derefs: derefs, why: why})
	}
}

// Input 'i' of 'call' flows to the heap, for 'why'.
func (graph *EscapeGraphT) Escapes(call *cps.CallNodeT, i int, why string) {
	graph.AddEdge(graph.heap, graph.Input(call, i), 0, why)
}

// The addresses in the data that each of 'call's inputs points to may go
// anywhere.
func (graph *EscapeGraphT) ContentsEscape(call *cps.CallNodeT) {
	for i := range call.Inputs {
		graph.AddEdge(graph.heap, graph.Input(call, i), 1, "its contents used by "+call.Primop.Name())
	}
}

// Output 0 of 'call' is a pointer into input 'i'.
func (graph *EscapeGraphT) PointsInto(call *cps.CallNodeT, i int) {
	graph.AddEdge(graph.Output(call, 0), graph.Input(call, i), 0, "")
}

// Input 'i' of 'call' is stored in the data that input 0 points to, which
// is in an object made by the procedure being done, or else may be
// anywhere.
func (graph *EscapeGraphT) Stored(call *cps.CallNodeT, i int) {
	object := graph.StoredInto(call)
	if object == nil {
		graph.Escapes(call, i, "stored in an object that its procedure doesn't make")
	} else {
		graph.AddEdge(object, graph.Input(call, i), 0, "")
	}
}

// Adds the edges for 'call', a procedure call.  A procedure in the group
// being done gets the arguments in its parameters and returns its
// results to the call's outputs.  Otherwise the arguments go where the
// leaks of the procedure's parameters say, if it is known.
func (graph *EscapeGraphT) AddCallEdges(call *cps.CallNodeT) {
	graph.AddEdge(graph.heap, graph.Input(call, call.CalledArg()), 1, "its closure called")
	calleeVar := call.InputVariable(call.CalledArg())
	callee := graph.procs[calleeVar]
	start := call.ArgumentStart()
	if callee != nil && graph.group.Contains(callee) {
		for i := start; i < len(call.Inputs); i++ {
			// The procedure's output 0 is its continuation, so its
			// parameters start at output 1.
			param := i - start + 1
			if len(callee.Outputs) <= param {
				graph.AddEdge(graph.heap, graph.Input(call, i), 0, "passed to a procedure")
			} else {
				graph.AddEdge(graph.Variable(callee.Outputs[param]), graph.Input(call, i), 0, "")
			}
		}
		for i, output := range call.Outputs {
			graph.AddEdge(graph.Variable(output), graph.result(callee, i), 0, "")
		}
		return
	}
	var leaks []ParamLeaksT
	known := false
	if callee != nil {
		leaks, known = graph.leaks[callee]
	} else if calleeVar != nil {
		leaks, known = calleeVar.Flags[ParamLeaksFlag].([]ParamLeaksT)
	}
	for i := start; i < len(call.Inputs); i++ {
		source := graph.Input(call, i)
		param := i - start
		if !known || len(leaks) <= param {
			graph.AddEdge(graph.heap, source, 0, "passed to a procedure that isn't known")
			continue
		}
		leak := leaks[param]
		if leak.Heap != NoLeak {
			graph.AddEdge(graph.heap, source, leak.Heap, "passed to a parameter that escapes")
		}
		for j, derefs := range leak.Results {
			if derefs != NoLeak && j < len(call.Outputs) {
				graph.AddEdge(graph.Variable(call.Outputs[j]), source, derefs, "")
			}
		}
	}
}

//----------------------------------------------------------------
// Analyzing the location graph.

// Walks the graph from each location, and again from each that is found
// to escape, as the values that reach it then reach the heap.  The heap
// is done first.
func (graph *EscapeGraphT) walkAll() {
	todo := []*LocationT{}
	enqueue := func(loc *LocationT) {
		if !loc.queued {
			loc.queued = true
			todo = append(todo, loc)
		}
	}
	for _, loc := range graph.locations {
		enqueue(loc)
	}
	enqueue(graph.heap)
	for 0 < len(todo) {
		root := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		root.queued = false
		graph.walkOne(root, enqueue)
	}
}

// Finds the fewest dereferences from each location to 'root'.  Those
// whose addresses reach it, and that it outlives, escape, and are given
// to 'enqueue' to be walked from in turn.  The parameters that reach it
// may leak.  Locations that escape are not walked through, as they are
// walked from themselves.
func (graph *EscapeGraphT) walkOne(root *LocationT, enqueue func(*LocationT)) {
	graph.walk += 1
	root.walk = graph.walk
	root.derefs = 0
	root.via = nil
	todo := []*LocationT{root}
	for 0 < len(todo) {
		loc := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		derefs := loc.derefs
		if derefs < 0 {
			if !loc.escapes && outlives(root, loc) {
				loc.escapes = true
				loc.reason = reason(root, loc)
				enqueue(loc)
			}
			derefs = 0
		}
		if loc.param {
			loc.leak(root, derefs)
		}
		for i := range loc.edges {
			edge := &loc.edges[i]
			source := edge.source
			if source.escapes {
				continue
			}
			sourceDerefs := derefs + edge.derefs
			if source.walk != graph.walk || sourceDerefs < source.derefs {
				source.walk = graph.walk
				source.derefs = sourceDerefs
				source.via = loc.via
				if loc == root {
					source.via = edge
				}
				todo = append(todo, source)
			}
		}
	}
}

// Whether 'root' outlives 'loc', so that 'loc' escapes if its address
// reaches 'root'.
func outlives(root *LocationT, loc *LocationT) bool {
	if root.escapes || 0 <= root.result {
		return true
	}
	return root.proc == loc.proc && root.loopDepth < loc.loopDepth
}

// Why 'loc' escapes, as its address reaches 'root', for debugging.
func reason(root *LocationT, loc *LocationT) string {
	switch {
	case 0 <= root.result:
		return "returned"
	case root.proc == nil && root.escapes:
		if loc.via != nil && loc.via.why != "" {
			return loc.via.why
		}
		return "reaches the heap"
	case root.escapes:
		return "reaches " + root.name + ", which escapes"
	}
	return "reaches " + root.name + ", which is outside a loop that it is made in"
}

// 'loc', a parameter, reaches 'root' with 'derefs' dereferences.  It
// leaks if 'root' escapes or is one of its procedure's results.  Other
// procedures' results get it by way of the heap.
func (loc *LocationT) leak(root *LocationT, derefs int) {
	switch {
	case root.escapes:
		loc.leaks.Heap = min(loc.leaks.Heap, derefs)
	case 0 <= root.result && root.proc != loc.proc:
		loc.leaks.Heap = min(loc.leaks.Heap, derefs)
	case 0 <= root.result:
		for len(loc.leaks.Results) <= root.result {
			loc.leaks.Results = append(loc.leaks.Results, NoLeak)
		}
		loc.leaks.Results[root.result] = min(loc.leaks.Results[root.result], derefs)
	}
}

// The number of loops, jump lambdas bound by letrec, that 'call' is in,
// not counting 'call' itself, within its procedure.
func loopDepth(call *cps.CallNodeT) int {
	depth := 0
	for call.CallType != cps.ProcLambda {
		call = call.Parent()
		if call.CallType == cps.JumpLambda && call.Parent().Primop.Name() == "letrec" {
			depth += 1
		}
	}
	return depth
}

// Whether a value of type 'typ' may be the address of an object.
// Integers and booleans can't, and native types that are integers say
// so with IntegerTypeT.
func mayHoldAddress(typ types.Type) bool {
	if typ == nil {
		return false
	}
	_, isInteger := typ.(cps.IntegerTypeT)
	if isInteger {
		return false
	}
	basic, isBasic := typ.Underlying().(*types.Basic)
	return !isBasic || basic.Info()&(types.IsNumeric|types.IsBoolean) == 0
}

// The procedure lambda that 'call' is in.
func procOf(call *cps.CallNodeT) *cps.CallNodeT {
	for call.CallType != cps.ProcLambda {
		call = call.Parent()
	}
	return call
}

// Calls 'f' on 'call' and each call below it.
func walkCalls(call *cps.CallNodeT, f func(*cps.CallNodeT)) {
	f(call)
	for _, input := range call.Inputs {
		if cps.IsCallNode(input) {
			walkCalls(input.(*cps.CallNodeT), f)
		}
	}
	for _, next := range call.Next {
		walkCalls(next, f)
	}
}

// Calls 'f' on 'proc' and each call in it, but not those in the
// procedures nested in it.
func procCalls(proc *cps.CallNodeT, f func(*cps.CallNodeT)) {
	var walk func(call *cps.CallNodeT)
	walk = func(call *cps.CallNodeT) {
		f(call)
		for _, input := range call.Inputs {
			if cps.IsJumpLambdaNode(input) {
				walk(input.(*cps.CallNodeT))
			}
		}
		for _, next := range call.Next {
			walk(next)
		}
	}
	walk(proc)
}

// Prints, for each package procedure, and each procedure nested in it,
// the leaks of its parameters, and the objects made in it, and whether
// each escapes.
func (graph *EscapeGraphT) print(procs []cps.PackageProcT) {
	for _, proc := range procs {
		graph.printProc(proc.Var.Name, proc.Val)
		walkCalls(proc.Val, func(call *cps.CallNodeT) {
			if call.CallType == cps.ProcLambda && call != proc.Val {
				name := fmt.Sprintf("%s_%d", call.Name, call.Id)
				vart := cps.LambdaBinding(call)
				if vart != nil {
					name = fmt.Sprintf("%s_%d", vart.Name, vart.Id)
				}
				graph.printProc(name, call)
			}
		})
	}
}

// Prints the leaks of the parameters of the procedure 'proc', called
// 'name', and the objects made in it, and whether each escapes.
func (graph *EscapeGraphT) printProc(name string, proc *cps.CallNodeT) {
	fmt.Printf("%s escapes:\n", name)
	for i, param := range proc.Outputs[1:] {
		if mayHoldAddress(param.Type) {
			fmt.Printf("  parameter %s: %s\n", param.Name, leaksString(graph.leaks[proc][i]))
		}
	}
	for _, loc := range graph.objects {
		if loc.proc == proc {
			where := "frame"
			if loc.escapes {
				where = "escapes, " + loc.reason
			}
			fmt.Printf("  %s %s: %s\n", loc.name, cps.TheFileSet.Position(loc.object.Source()), where)
		}
	}
}

// 'leaks', for debugging.
func leaksString(leaks ParamLeaksT) string {
	parts := []string{}
	if leaks.Heap != NoLeak {
		parts = append(parts, fmt.Sprintf("the heap with %d dereferences", leaks.Heap))
	}
	for i, derefs := range leaks.Results {
		if derefs != NoLeak {
			parts = append(parts, fmt.Sprintf("result %d with %d dereferences", i, derefs))
		}
	}
	if len(parts) == 0 {
		return "safe"
	}
	return "leaks to " + strings.Join(parts, ", and to ")
}
