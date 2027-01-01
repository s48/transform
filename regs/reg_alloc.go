// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Register allocation version 3.
//
// Registers will be assigned to 'chains'.  The initial set
// of chains are just the inputs and outputs of each call
// (ignoring those that do not need to be in registers, and
// the arguments of jumps and outputs of JumpLambdas, which
// just pass values along, and values that do not start out in
// registers, which are described below).
// They can necessarily be assigned registers, as any single
// call is limited to the architecture's registers.
// A chain consists of a set of connected links.
//
// A 'link' is a live range that could be assigned a register.
// A link has:
//   - The set of program points in its live range.
//   - 'Starts' which is a slice of links from which it can receive a value.
//   - 'Ends' which is a slice of links to which it provides a value.
//   - A chain, if it has been assigned to one.
// Initially, the inputs and outputs of all calls have a chain
// with a single link that covers just that call.  These are
// connected by additional links, not initially in chains, that
// connect definitions and uses of variables.  For example, if
// variable X is defined in call A and has two uses, one in call
// B and the next in call C then we will get the following:
//  - Three links with anchors, one for each of the calls.
//  - Two connecting links without anchors, one between the
//    A and B anchor links and one between the B and C anchor
//    links.
//  - Thus the A anchor link will have no starts and one end,
//    the one at B will have one start and one end, and the
//    one at C will have one start and no ends.
// Every link has at least one program point.  If there are none between
// two anchors, as when B directly follows A and uses X early, the anchors
// are connected directly.  The search from A's chain finds B's chain at
// the end of an empty path.
// Links end at the end of a basic block and are connected to the
// links for the same variable at the start of the following blocks.
// Thus there are no parallel links: at each program point a variable
// has at most one link.  The exception is a variable that is live in a
// loop but not referenced in it.  It has a single link that covers the
// entire loop, or the outermost such loop if there are several, which
// is considered to be outside the loop.  At a jump the links of the
// arguments are connected to those of the JumpLambda's outputs, except
// for arguments that are live after the jump (see connectJump).  Links
// and chains are for values, and the same value may be bound to
// different variables.  When all links have been added you can follow
// the links from where a value is created to all of the places that it
// is used.
//
// The next step is to merge chains using the links between them
// in such a way that the normal coloring algorithm will be able to
// assign a register to each chain.
//
// The main data structure is a priority queue of searches, one for
// each chain that has links below it that are not yet in chains.  A
// search is a tree of such links, going down from the chain.  A link
// is only added to a tree once, so the number of paths does not
// matter.  Searches are ordered by the depth of their shallowest leaf,
// in units of program points, with shallower ones having priority over
// deeper ones.  Empty paths, between chains that are directly connected,
// come first.  Constants come after everything else, as they never need
// to be spilled.  Before length, paths whose least executed link is
// executed more come first, as good allocation is more important there.
// These counts are compared by the largest power of two that is at most
// each, so that length decides between paths whose counts are close.
// Each link's count is the number of times that the code it covers was
// executed in a profiled run or, if the procedure has no profile, an
// estimate of ten raised to the power of the depth of the innermost loop
// containing that code.
//
// The algorithm progresses by removing the first search and extending
// it along its shallowest leaf.  If this reaches a chain, possibly the
// one it started from, then the path to it is made into a chain, merged
// with both of the chains it connects if possible, or with one or the
// other, or with neither.  The search for the upper chain, and for the
// path's chain if that is different, then start over.  The search for
// any chain that was merged into another is cancelled.  Any other
// search that was using a link that is now in a chain also starts
// over.  Going down is sufficient to find all of the links, as every
// link has some chain above it.  After a spill there may be links that
// are only reachable through the spilled one.  These stay in memory, and
// the value is loaded when it reaches the chain below them.
//
// A path can be merged with a set of chains, which may be empty, if
// none of their live ranges overlap and doing so meets the
// neighbor-count criteria.  The neighbors of a chain are the chains
// whose live ranges overlap its own.  A neighbor is significant if it
// has at least as many neighbors as it has allowed registers, with all of
// these counted as they will be after the merge.  The result must either
// have fewer significant neighbors than it has allowed registers (Briggs)
// or have all of its significant neighbors already be neighbors of one
// of the chains being merged that has the same allowed registers
// (George).  If neither is true then the merge can still be done if
// removing chains, as the coloring algorithm does, shows that they could
// all be colored afterwards.
//
// If a path can't be added as a whole then the links in it are tried
// individually, from the lower end up.  The first that can't be put in
// a chain is spilled.  The value then has to be loaded somewhere below that
// link, and the block counts are used to find the best place.  Any links
// that there is then no reason to have in registers are spilled as well (see
// reg_spill.go).  These include ones that are already in chains, which are
// removed from them.  Other links are left for other paths.  Any link that
// never ends up in a chain is in memory.  When merging is done
// every link is in a chain, which is in a register, or is a source link,
// or is a constant's, or is in memory.  The allocator keeps the set of
// links that are not in chains, and marks the variables of those that are
// in memory, so that the move finder does not have to look for them.
// Other than that links may be removed from chains there is no backtracking.
// The search priorities are intended to make the link that does not get a
// register the right one to spill.
//
// Some values do not start out in registers assigned by the allocator.
// These are constants and values created in fixed registers, such as
// arguments and returned values.  Where such a value is created there is
// a source link, which is never in a chain.  Its location is the constant
// or the fixed register.  As there may be no chain above them, there are
// searches from source links, as there are from chains.  Values used in
// fixed registers are moved there as part of the call that uses them.  A
// link that leads to such a use can be the end of a path, as a chain can.
//
// Each procedure is allocated separately.  For now procedures cannot have
// free variables, as there are no lexical environments.
//
// Each register class is merged and colored separately, as chains in
// different classes never conflict and links never connect them.  The
// allocator keeps the chains and root links (source links and the extra
// constant links described below) of each class apart.
//
// Calls can change the values in some registers, such as those that a
// procedure call does not preserve.  Each chain has a set of registers
// that it is allowed, which excludes any that are changed by calls that
// the chain is live across.  The merging criteria and the coloring use
// each chain's number of allowed registers.
//
// Constants are not stored in memory.  They are instead loaded wherever
// they are needed and are not already in a register, with nothing done
// where they are bound.  As searches from constants have the lowest
// priority, there is also a search from the last link of each constant
// that is passed to a jump.  That may be the only source of the value of
// the JumpLambda's output.
//
// The chains are then assigned registers using the usual graph coloring
// algorithm, which the criteria ensure will succeed.  This leaves:
//  - Moves, wherever a link in one chain connects to one in a chain with
//    a different register.
//  - Stores, where values that are ever in memory are created.  If an
//    output of a JumpLambda is in memory then so are the arguments that
//    are passed to it, if they can share the same slot.  Otherwise the
//    value is stored by the jump.
//  - Loads, from memory or of a constant, where a link that is not in a
//    chain connects to one that is.
// These always come between calls, as any link that begins or ends within
// a call is the start or end of a value.  They are returned in a map from
// calls to what has to happen there.  Those between blocks are done either
// as part of a jump or, following a conditional, before the first call in
// the next block.

package regs

import (
	"fmt"
	"iter"
	"maps"
	"slices"

	"github.com/s48/transform/cps"
	"github.com/s48/transform/util"
)

// Variable fields used for register allocation, kept in the variable's
// RegAlloc field.

type varRegAllocT struct {
	definition *linkT
	uses       map[cps.NodeT]*linkT
	// The literal, if the value is bound to one by a loadReg call.  These
	// are never stored in memory, as they can be loaded whenever they are
	// needed.  Set when finding live ranges.
	constant cps.NodeT
	// Some link of the value is in memory.  Set when the first one is spilled
	// or, if none of them are, when merging is done.
	inMemory bool
	// The value's slot, if it has one.  Values in memory have slots, as may
	// arguments passed to JumpLambda outputs that are in memory, which then
	// share the output's slot.
	hasSlot bool
	slot    int
}

// The allocator's fields for 'vart', made when first needed.
func regAlloc(vart *cps.VariableT) *varRegAllocT {
	alloc, found := vart.RegAlloc.(*varRegAllocT)
	if !found {
		alloc = &varRegAllocT{}
		vart.RegAlloc = alloc
	}
	return alloc
}

func init() { cps.VariableRegister = Register }

func Register(vart *cps.VariableT) cps.RegisterT {
	alloc, found := vart.RegAlloc.(*varRegAllocT)
	if !found || alloc.definition == nil {
		return nil
	}
	chain := alloc.definition.chain.root()
	if chain == nil {
		return nil // a constant that is loaded when it is needed
	}
	return chain.Register
}

func ReferenceRegister(vart *cps.VariableT, node cps.NodeT) cps.RegisterT {
	link := regAlloc(vart).uses[node]
	if link == nil {
		panic(fmt.Sprintf("No register for %s", node))
	}
	return link.chain.root().Register
}

func addUse(vart *cps.VariableT, node cps.NodeT, link *linkT) {
	alloc := regAlloc(vart)
	if alloc.uses == nil {
		alloc.uses = map[cps.NodeT]*linkT{node: link}
	} else {
		alloc.uses[node] = link
	}
}

type linkT struct {
	id       int // for debugging
	variable *cps.VariableT
	starts   []*linkT
	ends     []*linkT
	// The links of the outputs that a jump passes this link's value to,
	// where the value splits: it is live after the jump, so this link is
	// not connected to the outputs (see connectJump).  The jump moves the
	// value to the outputs, so this is a use, and the link can be the end of
	// a path just as a chain can.  Searches go on to these links, but a path
	// to one of them starts there rather than including this link.
	splits    []*linkT
	liveRange liveRangeT
	chain     *chainT // if it is in one
	spilled   bool    // it cannot be in a chain
	// The link is for a value's creation or use in a call, and has to be in a
	// chain.
	isAnchor bool
	// Non-nil for a source link, which is where a value is created other
	// than in a register that the allocator assigns.  Source links are never
	// in chains.  This is the value's location, either a constant or a fixed
	// register.
	source *RegLocationT
	// The link starts within a call, after a use whose anchor ends at the
	// call's early point.  As moves are only possible between calls, this
	// can only be in the anchor's chain or in memory.
	followsAnchor bool
	// The uses of the value in fixed registers at which this link holds the
	// value.  A link may reach several, as there may be no anchors between
	// them.  A value that starts in a fixed register has a source link.  A
	// link with fixed uses can be the end of a path just as a chain can.
	fixedUses []fixedUseT
	// Links that hold other values, but that would best be in the same
	// register as this one (see cps.UpdatesInputT).
	related  []*linkT
	searches []*searchT // searches that may be using this link
	// The number of times that the code that the link covers is executed.
	count uint64
}

// The value is moved to 'register' as part of 'call'.
type fixedUseT struct {
	call     *cps.CallNodeT
	register cps.RegisterT
}

var nextLinkIdx = -1

func nextLinkId() int {
	nextLinkIdx += 1
	return nextLinkIdx
}

func joinLinks(from *linkT, to *linkT) {
	cps.Push(&to.starts, from)
	cps.Push(&from.ends, to)
}

// For debugging.  If true the links for each variable are printed.
var PrintRegisterLinks = false

func (alloc *allocatorT) printLinks(blocks []*regBlockT) {
	for _, block := range blocks {
		fmt.Printf("block %s_%d [%d, %d)\n", block.Start.Name, block.Start.Id,
			block.startIndex, block.endIndex)
	}
	// Sort the variables to get deterministic behavior.
	for _, vart := range sortedVars(maps.Keys(alloc.allVars)) {
		if regAlloc(vart).definition != nil {
			printVarLinks(vart, regAlloc(vart).definition)
		}
	}
	for _, block := range blocks {
		for _, vart := range block.Start.Outputs {
			liveLink := block.liveLinks[vart]
			if liveLink != nil {
				printVarLinks(vart, liveLink.link)
			}
		}
	}
}

func printVarLinks(vart *cps.VariableT, link *linkT) {
	seen := util.SetT[*linkT]{}
	fmt.Printf("%s:\n", vart)
	var printLink func(link *linkT, indent string)
	printLink = func(link *linkT, indent string) {
		// Jumps connect to the links of other variables.
		if seen.Contains(link) || link.variable != vart {
			fmt.Printf("%s -> %d %s\n", indent, link.id, link.variable)
			return
		}
		seen.Add(link)
		tag := ""
		if link.chain != nil {
			tag = " chain "
		}
		fmt.Printf("%s%d %s%s", indent, link.id, link.variable, tag)
		for _, interval := range link.liveRange.intervals {
			fmt.Printf("[%d, %d]", interval.start, interval.end)
		}
		fmt.Printf("\n")
		indent += "  "
		for _, end := range link.ends {
			printLink(end, indent)
		}
	}
	printLink(link, "")
}

type chainT struct {
	id        int
	links     []*linkT
	liveRange *liveRangeT // All of the links' intervals combined.
	class     *cps.RegisterClassT
	conflicts util.SetT[*chainT]
	allowed   cps.RegisterSetT // registers that the chain can be assigned
	search    *searchT         // for links below this, if there are any
	Register  cps.RegisterT    // what gets assigned to this
	peer      *chainT
}

var nextChainIdx = -1

func nextChainId() int {
	nextChainIdx += 1
	return nextChainIdx
}

func newChain(link *linkT, class *cps.RegisterClassT) *chainT {
	chain := &chainT{
		id:        nextChainId(),
		class:     class,
		liveRange: &liveRangeT{},
		conflicts: util.NewSet[*chainT](),
		allowed:   class.NewRegisterSet(),
	}
	chain.addLink(link)
	return chain
}

func (chain *chainT) root() *chainT {
	if chain == nil {
		return chain
	}
	for chain.peer != nil {
		chain = chain.peer
	}
	return chain
}

func (chain *chainT) addLink(link *linkT) {
	chain = chain.root()
	link.chain = chain
	chain.liveRange = chain.liveRange.union(&link.liveRange)
	cps.Push(&chain.links, link)
}

func (chain *chainT) merge(other *chainT) {
	chain = chain.root()
	other = other.root()
	other.peer = chain
	chain.liveRange = chain.liveRange.union(other.liveRange)
	chain.links = append(chain.links, other.links...)
	for otherConflict := range other.conflicts {
		otherConflict.conflicts.Remove(other)
		otherConflict.conflicts.Add(chain)
		chain.conflicts.Add(otherConflict)
	}
}

//----------------------------------------------------------------

type regBlockT struct {
	cps.GenericLoopBlockT[*regBlockT]
	startIndex int // program point of the early phase of 'Start'
	endIndex   int // program point after the late phase of 'End'
	callCount  int // number of calls in the block
	calls      []*cps.CallNodeT

	seen        bool
	loop        *regLoopT                     // innermost loop containing this block, if any
	liveIn      util.SetT[*cps.VariableT]     // variables live at the start of the block
	liveOutputs util.SetT[*cps.VariableT]     // JumpLambda outputs whose values are used
	jumpArgs    []*cps.VariableT              // jump arguments, nil if not in a register
	liveLinks   map[*cps.VariableT]*liveLinkT // when done these are for the start of the block
	endLinks    map[*cps.VariableT]*linkT     // links live at the end of the block
	inputSpecs  [][]*cps.RegUseSpecT          // cached for each call in the block
	outputSpecs [][]*cps.RegUseSpecT
}

// liveLinkT represents a live variable during the bottom-up scan
// that finds live ranges.
type liveLinkT struct {
	endIndex int    // The end of the current interval being scanned.
	link     *linkT // The connecting link that the interval will be added to.
}

func makeRegBlock() *regBlockT {
	return &regBlockT{}
}

// Caches the register specs of the block's calls.

func (block *regBlockT) Initialize(start *cps.CallNodeT, end *cps.CallNodeT) {
	block.GenericLoopBlockT.Initialize(start, end)
	for call := start; ; call = call.Next[0] {
		cps.Push(&block.calls, call)
		inputs, outputs := call.Primop.RegisterUsage(call)
		block.inputSpecs = append(block.inputSpecs, inputs)
		block.outputSpecs = append(block.outputSpecs, outputs)

		if outputs != nil {
			if len(outputs) != len(call.Outputs) {
				panic(fmt.Sprintf(
					"Primop %s returned %d output registers but has %d outputs.",
					call.Primop.Name(), len(outputs), len(call.Outputs)))
			}
		}
		if inputs != nil {
			if len(inputs) != len(call.Inputs) {
				panic(fmt.Sprintf(
					"Primop %s returned %d input registers but has %d inputs.",
					call.Primop.Name(), len(inputs), len(call.Inputs)))
			}
		}
		if call == end {
			if end.Primop.Name() == "jump" {
				block.jumpArgs = findJumpArgs(end, inputs)
			}
			break
		}
	}
	block.callCount = len(block.inputSpecs)
}

// The inputs to merging for one register class.
type classInputsT struct {
	chains util.SetT[*chainT]
	// Links that have searches of their own, as their values may not come
	// from a chain.  These are source links and the last links of constants
	// that are passed to jumps.
	rootLinks []*linkT
}

func (alloc *allocatorT) classInputs(class *cps.RegisterClassT) *classInputsT {
	if alloc.classes == nil {
		alloc.classes = map[*cps.RegisterClassT]*classInputsT{}
	}
	inputs := alloc.classes[class]
	if inputs == nil {
		inputs = &classInputsT{chains: util.NewSet[*chainT]()}
		alloc.classes[class] = inputs
	}
	return inputs
}

func (alloc *allocatorT) addChain(chain *chainT) {
	alloc.classInputs(chain.class).chains.Add(chain)
}

func (alloc *allocatorT) addRootLink(link *linkT, class *cps.RegisterClassT) {
	inputs := alloc.classInputs(class)
	cps.Push(&inputs.rootLinks, link)
}

type allocatorT struct {
	allVars util.SetT[*cps.VariableT]
	// The number of times that the blocks were executed in a profiled
	// run, or nil.
	counts cps.BlockCountsT

	// This includes early and late points for each CPS call in the
	// program.  Equal to twice the number of CPS calls.
	numProgramPoints int

	// The chains and root links of each register class.  Classes are merged
	// and colored separately.
	classes map[*cps.RegisterClassT]*classInputsT
	// Registers whose values are changed at each program point, which is
	// the late point of each call that changes any.
	clobbers map[int][]cps.RegisterT
	// Links whose values are moved to or from fixed registers.
	preferences []preferenceT
	// The variables with links in memory, sorted by id.
	inMemory []*cps.VariableT
	// Links that are not in chains.  Links are added when they are made and
	// removed when they are put in a chain, so when merging is done these
	// are the source links, constants' links, and the links that are in
	// memory.  Anchor links are made in chains and are never here.
	unchainedLinks util.SetT[*linkT]
	// The chains that are live at each program point.
	chainPoints []util.SetT[*chainT]
	searchQueue *util.PriorityQueueT[*searchT]
}

// Returns the moves, loads and stores needed at each call in 'procs',
// the procedures in the code, which are allocated separately.

// 'counts' has the number of times that the procedures' blocks were
// executed in a profiled run, or is nil if there was none.
func AllocateRegisters(
	procs []*cps.CallNodeT,
	counts cps.BlockCountsT,
	classes ...*cps.RegisterClassT,
) *RegAllocationT {
	result := &RegAllocationT{
		Moves:  RegMoveMapT{},
		Frames: map[*cps.CallNodeT]*RegFrameT{},
	}
	for _, proc := range procs {
		allocator := &allocatorT{allVars: util.NewSet[*cps.VariableT](),
			counts: counts}
		moves, regFrame := allocator.allocate(proc, classes)
		maps.Copy(result.Moves, moves)
		result.Frames[proc] = regFrame
	}
	return result
}

// Each procedure is allocated separately.
func (alloc *allocatorT) allocate(
	proc *cps.CallNodeT,
	classes []*cps.RegisterClassT,
) (RegMoveMapT, *RegFrameT) {
	cps.FindBasicBlocks[*regBlockT](proc, makeRegBlock)
	blocks := orderBlocks(proc.Block.(*regBlockT))
	index := 0
	for _, block := range blocks {
		block.startIndex = index
		index += block.callCount * 2 // early, late
		block.endIndex = index
	}

	alloc.numProgramPoints = index
	alloc.makeLinks(blocks)
	if len(blocks[0].liveIn) != 0 {
		freeVars := []string{}
		for vart := range blocks[0].liveIn {
			cps.Push(&freeVars, vart.String())
		}
		panic(
			fmt.Sprintf("procedure %s_%d has missing register spec or free variables %s, which are not supported yet",
				proc.Name, proc.Id, freeVars))
	}

	if PrintRegisterLinks {
		alloc.printLinks(blocks)
	}

	for _, class := range classes {
		alloc.mergeChains(class)
		alloc.colorChains(class)
	}
	alloc.markInMemory()
	return alloc.findMoves(blocks)
}

// The links that merging left out of chains are in memory, other than
// source links and constants, which are loaded when they are needed.
func (alloc *allocatorT) markInMemory() {
	for link := range alloc.unchainedLinks {
		if link.source == nil {
			alloc.putInMemory(link.variable)
		}
	}
	slices.SortFunc(alloc.inMemory,
		func(x, y *cps.VariableT) int { return x.Id - y.Id })
}

func (alloc *allocatorT) putInMemory(vart *cps.VariableT) {
	if regAlloc(vart).constant == nil && !regAlloc(vart).inMemory {
		regAlloc(vart).inMemory = true
		cps.Push(&alloc.inMemory, vart)
	}
}

// Returns the blocks reachable from 'start' in reverse postorder.
// Except for the back edges of loops, every block comes before all of
// its next blocks.  Next blocks are visited last to first so that a
// block's first next block tends to come directly after it.

func orderBlocks(start *regBlockT) []*regBlockT {
	blocks := []*regBlockT{}
	var visit func(block *regBlockT)
	visit = func(block *regBlockT) {
		block.seen = true
		for _, next := range slices.Backward(block.Next) {
			if !next.seen {
				visit(next)
			}
		}
		blocks = append(blocks, block)
	}
	visit(start)
	slices.Reverse(blocks)
	return blocks
}

// The blocks must be in the order returned by orderBlocks.

func (alloc *allocatorT) makeLinks(blocks []*regBlockT) {
	alloc.unchainedLinks = util.NewSet[*linkT]()
	headers := cps.FindLoops(blocks)
	cps.SetBlockCounts(blocks, alloc.counts)
	estimateCounts(blocks)
	alloc.findClobbers(blocks)
	findLiveIn(blocks)
	alloc.makeLoopLinks(blocks, headers)
	for _, block := range slices.Backward(blocks) {
		alloc.findLiveRanges(block.Start)
	}
	// These are done last because with loops a block's next block may be
	// processed after the block.
	for _, block := range blocks {
		block.connectNext()
		alloc.connectJump(block)
	}
}

func (alloc *allocatorT) findLiveRanges(top *cps.CallNodeT) {
	block := top.Block.(*regBlockT)
	// Links do not cross block boundaries.  Each variable that is live
	// at the end of the block gets a new link, which is connected to the
	// following blocks in connectNext.
	block.liveLinks = map[*cps.VariableT]*liveLinkT{}
	block.endLinks = map[*cps.VariableT]*linkT{}
	// Sort the variables to get deterministic behavior.
	for _, vart := range sortedVars(maps.Keys(block.liveOut())) {
		if block.loop.link(vart) == nil {
			link := alloc.makeBlockLink(block, vart)
			block.liveLinks[vart] = &liveLinkT{endIndex: block.endIndex, link: link}
			block.endLinks[vart] = link
		}
	}

	callIndex := block.callCount - 1
	lateIndex := block.endIndex - 1
	for call := block.End; 0 <= callIndex; call = call.Parent() {
		for i, spec := range block.outputSpecs[callIndex] {
			// The values of a JumpLambda's outputs come from the jumps to it,
			// so they are just live at the start of the block.
			if spec == nil || call.CallType == cps.JumpLambda {
				continue
			}
			vart := call.Outputs[i]
			alloc.allVars.Add(vart)
			regAlloc(vart).constant = nil
			if call.Primop.Name() == "loadReg" {
				regAlloc(vart).constant = call.Inputs[0]
			}
			start := lateIndex + spec.PhaseOffset
			end := lateIndex + 1 // inclusive -> exclusive

			liveLink := block.liveLinks[vart]
			if spec.Fixed == nil && regAlloc(vart).constant == nil {
				regAlloc(vart).definition = alloc.addAnchorLink(block, vart, start,
					end, spec.Class, liveLink)
			} else if liveLink != nil {
				// A source link, not an anchor, as this does not have to be in
				// a register.  A constant can be loaded when it is needed and
				// a value in a fixed register is moved out of it.
				link := alloc.makeBlockLink(block, vart)
				link.liveRange.add(intervalT{start, end})
				link.source = &RegLocationT{Register: spec.Fixed,
					Constant: regAlloc(vart).constant}
				if spec.Fixed != nil {
					alloc.addPreference(block, liveLink.link, spec.Fixed)
				}
				alloc.connectBelow(block, link, end, liveLink)
				regAlloc(vart).definition = link
				alloc.addRootLink(link, spec.Class)
			}
			delete(block.liveLinks, vart)
		}

		inputs := getInputs(call, anchoredSpecs(block.inputSpecs[callIndex]))
		if call.Primop.Name() == "jump" {
			inputs = nil // these just need to be live at the end of the block
		}
		// Values that are moved to fixed registers have no anchors.  They just
		// need to be live at the call's early point.
		fixedInputs := []*cps.VariableT{}
		fixedRegisters := []cps.RegisterT{}
		for i, spec := range block.inputSpecs[callIndex] {
			if spec != nil && spec.Fixed != nil {
				vart := call.Inputs[i].(*cps.ReferenceNodeT).Variable
				cps.Push(&fixedInputs, vart)
				cps.Push(&fixedRegisters, spec.Fixed)
				if block.liveLinks[vart] == nil {
					link := alloc.makeBlockLink(block, vart)
					block.liveLinks[vart] = &liveLinkT{endIndex: lateIndex,
						link: link}
				}
				alloc.addPreference(block, block.liveLinks[vart].link, spec.Fixed)
			}
		}
		anchors := map[*cps.VariableT]*linkT{}
		for _, input := range inputs {
			vart := input.variable
			start := lateIndex + cps.EarlyRegUse
			end := lateIndex + input.phaseOffset + 1 // +1 for inclusive to exclusive
			liveLink := block.liveLinks[vart]
			if liveLink != nil && end != lateIndex+1 {
				liveLink.link.followsAnchor = true
			}
			link := alloc.addAnchorLink(block, vart, start, end, input.class,
				liveLink)
			anchors[vart] = link
			for _, index := range input.argIndexes {
				addUse(vart, call.Inputs[index], link)
			}
			connectLink := alloc.makeBlockLink(block, vart)
			joinLinks(connectLink, link)
			block.liveLinks[vart] = &liveLinkT{endIndex: start, link: connectLink}
		}
		// The link that has the value at the call's early point is the
		// anchor, if the value is also used in a register that the allocator
		// assigns.  The fixed use is recorded even if the value is used later,
		// as it may be the only reason for the value to be in a register, as
		// when the value is passed around a loop.
		for i, vart := range fixedInputs {
			link := anchors[vart]
			if link == nil {
				link = block.liveLinks[vart].link
			}
			cps.Push(&link.fixedUses, fixedUseT{call, fixedRegisters[i]})
		}
		updates, isUpdate := call.Primop.(cps.UpdatesInputT)
		if isUpdate {
			input := anchors[call.InputVariable(updates.UpdatedInput(call))]
			output := regAlloc(call.Outputs[0]).definition
			cps.Push(&input.related, output)
			cps.Push(&output.related, input)
		}
		callIndex -= 1
		lateIndex -= 2
	}

	// Each has its own link, so the order does not matter.
	for _, liveLink := range block.liveLinks {
		if block.startIndex < liveLink.endIndex {
			liveLink.link.liveRange.add(intervalT{block.startIndex,
				liveLink.endIndex})
		} else {
			// The variable is used early in the first call, so the block starts
			// with that use's anchor.
			empty := liveLink.link
			liveLink.link = empty.ends[0]
			liveLink.link.starts = nil
			alloc.removeLink(empty, liveLink.link)
		}
	}
}

// Every link other than an anchor is made here, which puts it in the set
// of links that are not in chains.  'count' is the number of times that
// the code the link covers is executed.
func (alloc *allocatorT) makeLink(vart *cps.VariableT, count uint64) *linkT {
	link := &linkT{id: nextLinkId(), variable: vart, count: count}
	alloc.unchainedLinks.Add(link)
	return link
}

// A link for a variable in 'block'.
func (alloc *allocatorT) makeBlockLink(
	block *regBlockT,
	vart *cps.VariableT,
) *linkT {
	return alloc.makeLink(vart, block.Count)
}

// Connect the links at the end of this block to those at the starts of
// the next ones.

func (block *regBlockT) connectNext() {
	for _, next := range block.Next {
		for _, vart := range sortedVars(maps.Keys(next.liveIn)) {
			from := block.loop.link(vart)
			if from == nil {
				from = block.endLinks[vart]
			}
			to := next.loop.link(vart)
			if to == nil {
				to = next.liveLinks[vart].link
			}
			// They are the same if this is within a loop that does not
			// reference the variable, and a loop may have several exits to
			// the same block.
			if from != to && !slices.Contains(from.ends, to) {
				joinLinks(from, to)
			}
		}
	}
}

// If the block ends with a jump, connect the links of the jump's arguments
// to those of the outputs of the JumpLambda it jumps to.  The jump moves
// each argument to its output's location whether or not they are
// connected (see findJumpMoves), so the connections are only for merging.
//
// An argument that is live after the jump, other than a constant, is not
// connected.  It is live alongside the output, so the two need different
// registers and the jump needs a move.  If the argument's links before
// the jump were merged with the output, those after it would need a
// register of their own, and a second move wherever they meet the first
// again, as when the value goes around an outer loop.  The output's link
// is added to the argument's splits instead, so that searches can still
// reach it.

func (alloc *allocatorT) connectJump(block *regBlockT) {
	for i, argument := range block.jumpArgs {
		// The output may not be used.
		output := block.Next[0].outputLink(i)
		if argument != nil && output != nil {
			end := block.endLinks[argument]
			if regAlloc(argument).constant == nil &&
				block.Next[0].liveIn.Contains(argument) {

				cps.Push(&end.splits, output)
			} else {
				joinLinks(end, output)
				// The output's value may come only from constants, which are not in
				// chains.  Searches from constants have the lowest priority, so
				// this has a search of its own.
				if regAlloc(argument).constant != nil &&
					alloc.rootLinkClass(end) == nil {

					alloc.addRootLink(end,
						alloc.rootLinkClass(regAlloc(argument).definition))
				}
			}
		}
	}
}

// The class of a root link, or nil if 'link' is not one.
func (alloc *allocatorT) rootLinkClass(link *linkT) *cps.RegisterClassT {
	for class, inputs := range alloc.classes {
		if slices.Contains(inputs.rootLinks, link) {
			return class
		}
	}
	return nil
}

// The link for the i'th output of a JumpLambda, or nil if it isn't used.
func (block *regBlockT) outputLink(i int) *linkT {
	liveLink := block.liveLinks[block.Start.Outputs[i]]
	if liveLink == nil {
		return nil
	}
	return liveLink.link
}

// The first input is the jump target.
func findJumpArgs(jump *cps.CallNodeT, specs []*cps.RegUseSpecT) []*cps.VariableT {
	args := make([]*cps.VariableT, len(jump.Inputs)-1)
	for i := range args {
		if specs[i+1] != nil {
			args[i] = jump.Inputs[i+1].(*cps.ReferenceNodeT).Variable
		}
	}
	return args
}

func sortedVars(vars iter.Seq[*cps.VariableT]) []*cps.VariableT {
	return slices.SortedFunc(vars,
		func(x, y *cps.VariableT) int { return x.Id - y.Id })
}

// The specs for inputs that get anchors, which are those that are not in
// fixed registers.
func anchoredSpecs(specs []*cps.RegUseSpecT) []*cps.RegUseSpecT {
	result := make([]*cps.RegUseSpecT, len(specs))
	for i, spec := range specs {
		if spec != nil && spec.Fixed == nil {
			result[i] = spec
		}
	}
	return result
}

// A call may have more than one reference to a variable, so we
// collect the uses of each variable in a call's inputs.  These are
// in the order in which the variables first appear.

type callInputT struct {
	variable    *cps.VariableT
	class       *cps.RegisterClassT
	phaseOffset int   // maximum phase offset of all uses
	argIndexes  []int // indexes into the call's inputs
}

func getInputs(call *cps.CallNodeT, specs []*cps.RegUseSpecT) []*callInputT {
	result := []*callInputT{}
	for i, spec := range specs {
		if spec == nil {
			continue
		}
		input := call.Inputs[i]
		if !cps.IsReferenceNode(input) {
			panic("got register spec for non-reference " + cps.CallString(call))
		}
		vart := input.(*cps.ReferenceNodeT).Variable
		index := slices.IndexFunc(result, func(input *callInputT) bool {
			return input.variable == vart
		})
		if index < 0 {
			cps.Push(&result,
				&callInputT{vart, spec.Class, spec.PhaseOffset, []int{i}})
		} else {
			callInput := result[index]
			callInput.phaseOffset = max(callInput.phaseOffset, spec.PhaseOffset)
			cps.Push(&callInput.argIndexes, i)
		}
	}
	return result
}

func (alloc *allocatorT) addAnchorLink(
	block *regBlockT,
	vart *cps.VariableT,
	start int,
	end int,
	class *cps.RegisterClassT,
	liveLink *liveLinkT,
) *linkT {
	link := &linkT{
		id:        nextLinkId(),
		variable:  vart,
		liveRange: liveRangeT{[]intervalT{{start, end}}},
		isAnchor:  true,
		count:     block.Count,
	}
	// It's nil if vart is never referenced.
	if liveLink != nil {
		alloc.connectBelow(block, link, end, liveLink)
	}
	chain := newChain(link, class)
	chain.allowed = alloc.allowedRegisters(&link.liveRange, class)
	alloc.addChain(chain)
	return link
}

// Finds the registers that each call clobbers, and checks that fixed
// registers are used safely.
func (alloc *allocatorT) findClobbers(blocks []*regBlockT) {
	alloc.clobbers = map[int][]cps.RegisterT{}
	for _, block := range blocks {
		for i, call := range block.calls {
			var clobbered []cps.RegisterT
			primop, ok := call.Primop.(cps.ClobbersRegistersT)
			if ok {
				clobbered = primop.ClobberedRegisters(call)
				alloc.clobbers[block.startIndex+2*i+1] = clobbered
			}
			checkFixedRegisters(block, i, clobbered)
		}
	}
}

// Values are moved to and from fixed registers without checking whether
// those registers hold other values at the time, so there must not be
// any.  That is true for the calling convention, for which fixed
// registers are meant: a procedure call clobbers every register that it
// passes values in, a return ends the procedure, and the parameters are
// set at its start.  Any use of fixed registers must follow these rules,
// or this panics:
//   - A call that has any fixed inputs has only fixed inputs, other than
//     those that do not need a register.  Otherwise a non-fixed input could
//     be in the register that a fixed input is moved to.
//   - The call clobbers each of its fixed inputs' registers, unless it
//     ends a block that has no next blocks, as a return does.
//   - Fixed outputs are late, and the call clobbers their registers, unless
//     it is the first call of a block that no block goes to, as a
//     procedure's lambda is.
//
// Jumps are not checked, as their inputs are moved by the jump.
// 'clobbered' is what the i'th call in the block clobbers.
func checkFixedRegisters(block *regBlockT, i int, clobbered []cps.RegisterT) {
	call := block.calls[i]
	if call.Primop.Name() == "jump" {
		return
	}
	for _, spec := range block.outputSpecs[i] {
		if spec == nil || spec.Fixed == nil {
			continue
		}
		if spec.PhaseOffset != cps.LateRegUse {
			panic(fmt.Sprintf("call %s has an early fixed output in %s",
				cps.CallString(call), spec.Fixed))
		}
		if !(i == 0 && len(block.Previous) == 0) &&
			!slices.Contains(clobbered, spec.Fixed) {

			panic(fmt.Sprintf(
				"call %s does not clobber %s, the register of a fixed output",
				cps.CallString(call), spec.Fixed))
		}
	}
	inputs := block.inputSpecs[i]
	hasFixed := slices.ContainsFunc(inputs, func(spec *cps.RegUseSpecT) bool {
		return spec != nil && spec.Fixed != nil
	})
	if !hasFixed {
		return
	}
	for _, spec := range inputs {
		if spec == nil {
			continue
		}
		if spec.Fixed == nil {
			panic(fmt.Sprintf("call %s has both fixed and non-fixed inputs",
				cps.CallString(call)))
		}
		if !(call == block.End && len(block.Next) == 0) &&
			!slices.Contains(clobbered, spec.Fixed) {
			panic(fmt.Sprintf(
				"call %s does not clobber %s, the register of a fixed input",
				cps.CallString(call), spec.Fixed))
		}
	}
}

// The registers in the class that are not clobbered anywhere in 'live'.
func (alloc *allocatorT) allowedRegisters(
	live *liveRangeT,
	class *cps.RegisterClassT,
) cps.RegisterSetT {
	allowed := class.NewRegisterSet()
	for point, registers := range alloc.clobbers {
		if live.intervalConflicts(intervalT{point, point + 1}) {
			for _, register := range registers {
				_, found := class.RegisterIndex[register]
				if found {
					allowed = class.RemoveRegister(allowed, register)
				}
			}
		}
	}
	return allowed
}

// The value in the link is moved to or from the register.  It would be
// better if the link were in that register.  The weight is the number of
// times that the move is executed.
type preferenceT struct {
	link     *linkT
	register cps.RegisterT
	weight   uint64
}

func (alloc *allocatorT) addPreference(
	block *regBlockT,
	link *linkT,
	register cps.RegisterT,
) {
	cps.Push(&alloc.preferences, preferenceT{link, register, block.Count})
}

// Connect a link that ends at 'end' to the one below it.  If the one below
// would have no program points, 'link' takes its place.  Two anchors may
// then be connected, with an empty path between their chains.
func (alloc *allocatorT) connectBelow(
	block *regBlockT,
	link *linkT,
	end int,
	liveLink *liveLinkT,
) {
	below := liveLink.link
	if liveLink.endIndex != end {
		below.liveRange.add(intervalT{end, liveLink.endIndex})
		joinLinks(link, below)
		return
	}
	for _, next := range below.ends {
		next.starts[slices.Index(next.starts, below)] = link
		cps.Push(&link.ends, next)
	}
	if block.endLinks[below.variable] == below {
		block.endLinks[below.variable] = link
	}
	replacement := link
	if len(below.ends) == 1 {
		replacement = below.ends[0] // an anchor, unlike a source link
	}
	alloc.removeLink(below, replacement)
}

// Links are made before it is known where they start, so some turn out to
// have no program points.  These are removed, and 'replacement' gets their
// fixed uses and preferences.
func (alloc *allocatorT) removeLink(empty *linkT, replacement *linkT) {
	alloc.unchainedLinks.Remove(empty)
	replacement.fixedUses = append(replacement.fixedUses, empty.fixedUses...)
	for i := range alloc.preferences {
		if alloc.preferences[i].link == empty {
			alloc.preferences[i].link = replacement
		}
	}
}
