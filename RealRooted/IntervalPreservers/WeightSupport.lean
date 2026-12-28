module

public import RealRooted.IntervalPreservers.Tuples
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Interval support of limiting weights

We identify the two extremes of the weight support used in the shorter proof
of `l:kernel` in AlexanderssonFormalizations issue 283 and the interval-preserver manuscript.
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The strictly positive endpoint weights have interval support (`l:kernel`). -/
theorem weights_support_interval (u : List ℝ) (hu : ∀ a ∈ u, a ∈ Icc (0 : ℝ) 1) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ u.length ∧
      ∀ k : ℕ, 0 < (weights u).coeff k ↔ a ≤ k ∧ k ≤ b := by
  have hp0 : weights u ≠ 0 := by
    intro h
    have h' := weights_eval_one u
    simp [h] at h'
  let a := (weights u).natTrailingDegree
  let b := (weights u).natDegree
  have ha0 : (weights u).coeff a ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hp0
  have hb0 : (weights u).coeff b ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  refine ⟨a, b, natTrailingDegree_le_natDegree _, weights_natDegree_le u, ?_⟩
  intro k
  constructor
  · intro hk
    exact ⟨natTrailingDegree_le_of_ne_zero hk.ne', le_natDegree_of_ne_zero hk.ne'⟩
  · rintro ⟨hak, hkb⟩
    have hk0 : (weights u).coeff k ≠ 0 := by
      rcases hak.eq_or_lt with rfl | hak'
      · exact ha0
      rcases hkb.eq_or_lt with rfl | hkb'
      · exact hb0
      exact weights_no_internal_zeros u hu a k b hak' hkb' le_rfl ha0 hb0
    exact lt_of_le_of_ne (weights_nonneg u hu k) hk0.symm

end

end

end RealRooted.IntervalPreservers
