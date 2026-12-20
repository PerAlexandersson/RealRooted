/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Weighted finite sums with a unique successful index

This file records a coefficient-type-generic double-counting lemma for a
finite family in which every object has a unique successful index.
-/

public section

namespace Finset

variable {α ι M : Type*} [AddCommMonoid M]

/-- If each member of `objects` has a unique successful index in `indices`
and every successful-index fiber has the same weighted sum, then the total
weight is the cardinality of `indices` times that common fiber sum. -/
theorem sum_eq_card_nsmul_of_existsUnique_mem_and_filter_sum
    (objects : Finset α) (indices : Finset ι) (success : ι → α → Prop)
    [DecidableRel success]
    (weight : α → M) (fiberSum : M)
    (hunique : ∀ a ∈ objects, ∃! i, i ∈ indices ∧ success i a)
    (hfiber : ∀ i ∈ indices,
      ∑ a ∈ objects.filter (success i), weight a = fiberSum) :
    ∑ a ∈ objects, weight a = indices.card • fiberSum := by
  classical
  have hone (a : α) (ha : a ∈ objects) :
      (∑ i ∈ indices, if success i a then weight a else 0) = weight a := by
    obtain ⟨i, hi, hu⟩ := hunique a ha
    rw [Finset.sum_eq_single_of_mem i hi.1 fun j hj hji => by
      have hn : ¬success j a := fun h => hji (hu j ⟨hj, h⟩)
      simp [hn]]
    simp [hi.2]
  rw [Finset.sum_congr rfl fun a ha => (hone a ha).symm, Finset.sum_comm,
    Finset.sum_congr rfl fun i hi => (Finset.sum_filter _ _).symm.trans (hfiber i hi)]
  simp

end Finset
