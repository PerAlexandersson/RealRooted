/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Polynomials determined by shifted binomial sums

A polynomial of degree at most `d` over a semiring with left-cancellative addition is determined by
the `d + 1` sums `∑ i ∈ range (d + 1), p.coeff i * choose (t + d - i) d` for `0 ≤ t ≤ d`.
The proof is a triangular induction on the coefficients.

## Main statements

* `Polynomial.eq_of_sum_coeff_mul_shifted_choose_eq`: two polynomials of degree at most `d` with
  equal shifted-binomial sums for all `t ≤ d` are equal.
-/

public section

open scoped BigOperators

namespace Polynomial

variable {R : Type*} [Semiring R] [IsLeftCancelAdd R]

/-- Polynomials of degree at most `d` are determined by their first `d + 1`
shifted-binomial sums. -/
theorem eq_of_sum_coeff_mul_shifted_choose_eq
    {d : ℕ} {r s : R[X]}
    (hr : r.natDegree ≤ d) (hs : s.natDegree ≤ d)
    (h : ∀ t ≤ d,
      (∑ i ∈ Finset.range (d + 1), r.coeff i *
        (Nat.choose (t + d - i) d : R)) =
      ∑ i ∈ Finset.range (d + 1), s.coeff i *
        (Nat.choose (t + d - i) d : R)) :
    r = s := by
  have hcoeff : ∀ n ≤ d, r.coeff n = s.coeff n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        have hnmem : n ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by lia)
        have hsum := h n hn
        rw [← Finset.sum_erase_add _ _ hnmem, ← Finset.sum_erase_add _ _ hnmem,
          Finset.sum_congr rfl (fun i hi => ?_)] at hsum
        · simpa using add_left_cancel hsum
        · rcases Finset.mem_erase.mp hi with ⟨hin, hirange⟩
          have := Finset.mem_range.mp hirange
          rcases lt_or_gt_of_ne hin with hilow | hni
          · rw [ih i hilow (by lia)]
          · rw [Nat.choose_eq_zero_of_lt (by lia)]
            simp
  ext n
  rcases le_or_gt n d with hn | hn
  · exact hcoeff n hn
  · rw [coeff_eq_zero_of_natDegree_lt (hr.trans_lt hn),
      coeff_eq_zero_of_natDegree_lt (hs.trans_lt hn)]

end Polynomial
