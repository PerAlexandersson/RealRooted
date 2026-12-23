/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic

/-!
# Binomial inversion

The alternating binomial transform inverts the binomial transform over a commutative ring.
This follows from Mathlib's forward-difference formula for the binomial coefficient basis.
-/

public section

namespace Finset

/-- The alternating binomial transform inverts the binomial transform. -/
theorem sum_alternating_choose_sum_choose {R : Type*} [CommRing R] (a : ℕ → R) (m : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : R) ^ (m - j) * (m.choose j : R) *
      (∑ k ∈ range (j + 1), (j.choose k : R) * a k) = a m := by
  let F : ℕ → R := fun j ↦ ∑ k ∈ range (m + 1), (j.choose k : R) * a k
  have hF (j : ℕ) (hj : j ≤ m) : F j = ∑ k ∈ range (j + 1), (j.choose k : R) * a k :=
    (Finset.sum_subset (Finset.range_subset_range.mpr (by lia)) fun k _ hk ↦ by
      simp [Nat.choose_eq_zero_of_lt (by simpa using hk)]).symm
  have hdiff : (fwdDiff (1 : ℕ))^[m] F 0 = a m := by
    have heq : F = ∑ k ∈ range (m + 1), a k • (fun j : ℕ ↦ (j.choose k : R)) := by
      funext j
      simp [F, mul_comm]
    simp [heq, fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, fwdDiff_iter_choose_zero]
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  simp only [smul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at hdiff
  rw [← hdiff]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hF j (by have := mem_range.mp hj; lia)]

end Finset
