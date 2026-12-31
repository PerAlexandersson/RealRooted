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
  have hp0 : weights u ≠ 0 := fun h => by simpa [h] using weights_eval_one u
  have ha0 := coeff_natTrailingDegree_ne_zero.mpr hp0
  have hb0 := leadingCoeff_ne_zero.mpr hp0
  refine ⟨_, _, natTrailingDegree_le_natDegree _, weights_natDegree_le u,
    fun k => ⟨fun hk => ?_, ?_⟩⟩
  · exact ⟨natTrailingDegree_le_of_ne_zero hk.ne', le_natDegree_of_ne_zero hk.ne'⟩
  · rintro ⟨hak, hkb⟩
    refine (weights_nonneg u hu k).lt_of_ne' ?_
    obtain rfl | hak' := hak.eq_or_lt
    · exact ha0
    obtain rfl | hkb' := hkb.eq_or_lt
    · exact hb0
    exact weights_no_internal_zeros u hu _ k _ hak' hkb' le_rfl ha0 hb0

end

end

end RealRooted.IntervalPreservers
