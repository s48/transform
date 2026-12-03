// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package regs

import (
	"fmt"
)

type liveRangeT struct {
	intervals []intervalT // nonoverlapping, sorted from highest to lowest
}

type intervalT struct {
	start int // index of call, inclusive
	end   int // ditto, exclusive
}

// Intervals must be nonempty and added from highest to lowest.
func (live *liveRangeT) add(interval intervalT) {
	if interval.end <= interval.start {
		panic(fmt.Sprintf("adding bad interval [%d, %d) to live range",
			interval.start, interval.end))
	}
	intervals := live.intervals
	if len(intervals) != 0 {
		last := &intervals[len(intervals)-1]
		if last.start < interval.end {
			panic(fmt.Sprintf("adding interval [%d, %d) that is not below [%d, %d)",
				interval.start, interval.end, last.start, last.end))
		}
		if interval.end == last.start {
			last.start = interval.start
			return
		}
	}
	live.intervals = append(live.intervals, interval)
}

// The number of program points in the live range.
func (live *liveRangeT) size() int {
	size := 0
	for _, interval := range live.intervals {
		size += interval.end - interval.start
	}
	return size
}

func (live *liveRangeT) conflicts(other *liveRangeT) bool {
	x := live.intervals
	y := other.intervals
	i := 0
	j := 0
	for i < len(x) && j < len(y) {
		if x[i].end <= y[j].start {
			j += 1
		} else if y[j].end <= x[i].start {
			i += 1
		} else {
			return true
		}
	}
	return false
}

func (live *liveRangeT) intervalConflicts(y intervalT) bool {
	for _, x := range live.intervals {
		if y.end <= x.start {
			continue
		} else if x.end <= y.start {
			break
		} else {
			return true
		}
	}
	return false
}

func (live *liveRangeT) union(other *liveRangeT) *liveRangeT {
	if live.conflicts(other) {
		panic("union of conflicting live ranges")
	}
	x := live.intervals
	y := other.intervals
	i := 0
	j := 0
	result := &liveRangeT{}
	for i < len(x) && j < len(y) {
		if y[j].start <= x[i].start {
			result.add(x[i])
			i += 1
		} else {
			result.add(y[j])
			j += 1
		}
	}
	for ; i < len(x); i++ {
		result.add(x[i])
	}
	for ; j < len(y); j++ {
		result.add(y[j])
	}
	return result
}
