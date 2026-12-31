// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

// Optimizations of loops.  This file has the block type that they share.

package loop

import (
	. "github.com/s48/transform/cps"
)

// A basic block and its place in the loops of its procedure (see
// GenericLoopBlockT).  A loop is represented by the block that is its
// header.
type loopBlockT struct {
	GenericLoopBlockT[*loopBlockT]
}

func makeLoopBlock() *loopBlockT {
	return &loopBlockT{}
}
