module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Finite crossing exhaustion

This file isolates the discrete equality case used in root-crossing arguments.
If a sequence of natural-valued chamber counts can drop by at most the
multiplicity of each successive crossing, then its total endpoint drop is at
most the total crossing multiplicity. When the reverse inequality is supplied
by an external crossing budget, every crossing must be an exact downward jump
of its full multiplicity.
-/

public section

namespace RealRooted

/-- Counting multiplicities over the distinct elements satisfying a predicate
recovers the predicate count in the original multiset. -/
theorem sum_count_filter_toFinset_eq_countP
    {α : Type*} [DecidableEq α] (s : Multiset α) (p : α → Prop)
    [DecidablePred p] :
    ∑ a ∈ s.toFinset.filter p, s.count a = s.countP p := by
  rw [Multiset.countP_eq_card_filter,
    ← Multiset.toFinset_sum_count_eq (s.filter p)]
  refine Finset.sum_congr ?_ ?_
  · ext a
    simp
  · intro a ha
    rw [Multiset.count_filter_of_pos]
    exact (by simpa using ha : a ∈ s ∧ p a).2

/-- If all chamber-count drops are bounded by their crossing multiplicities,
and the endpoint drop exhausts the total multiplicity budget, then every
crossing is a downward jump of its full multiplicity. -/
theorem nat_crossing_exhaustion
    {K : ℕ} {N m : ℕ → ℕ} {D : ℕ}
    (hjump : ∀ i < K, N i ≤ N (i + 1) + m i)
    (hend : N 0 = N K + D)
    (hbudget : ∑ i ∈ Finset.range K, m i ≤ D) :
    ∀ i < K, N i = N (i + 1) + m i := by
  intro i hi
  by_contra hne
  have hlt := Finset.sum_lt_sum (f := fun j => (N j : ℤ) - N (j + 1)) (g := fun j => (m j : ℤ))
    (fun j hj => by have := hjump j (Finset.mem_range.1 hj); lia)
    ⟨i, Finset.mem_range.2 hi, by have := hjump i hi; lia⟩
  rw [Finset.sum_range_sub' (fun j => (N j : ℤ))] at hlt
  have hb : (∑ j ∈ Finset.range K, (m j : ℤ)) ≤ D := by exact_mod_cast hbudget
  lia

end RealRooted
