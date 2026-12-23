// Copyright 2026 Richard Kelsey. All rights reserved.
// See file LICENSE for notices and license.

package util

import (
	"iter"
	"slices"
)

// A set whose members are kept in the order given by 'compare', so that
// iterating over it gives them in the same order every time.  'compare'
// returns a negative number if its first argument comes first, a
// positive one if its second does, and zero if they are the same member.
type OrderedSetT[E any] struct {
	members []E // sorted by 'compare'
	compare func(E, E) int
}

func NewOrderedSet[E any](compare func(E, E) int, members ...E) *OrderedSetT[E] {
	set := &OrderedSetT[E]{compare: compare}
	for _, member := range members {
		set.Add(member)
	}
	return set
}

// Adds 'member', if it isn't already there.
func (set *OrderedSetT[E]) Add(member E) {
	i, found := slices.BinarySearchFunc(set.members, member, set.compare)
	if !found {
		set.members = slices.Insert(set.members, i, member)
	}
}

// Removes 'member', if it is there.
func (set *OrderedSetT[E]) Remove(member E) {
	i, found := slices.BinarySearchFunc(set.members, member, set.compare)
	if found {
		set.members = slices.Delete(set.members, i, i+1)
	}
}

func (set *OrderedSetT[E]) Contains(member E) bool {
	_, found := slices.BinarySearchFunc(set.members, member, set.compare)
	return found
}

func (set *OrderedSetT[E]) Len() int {
	return len(set.members)
}

// The members, in order.  The set must not be changed while this is
// being iterated over.
func (set *OrderedSetT[E]) All() iter.Seq[E] {
	return slices.Values(set.members)
}
