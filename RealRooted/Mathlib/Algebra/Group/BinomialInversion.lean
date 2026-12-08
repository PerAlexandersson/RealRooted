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
  let F : ℕ → R := fun j ↦ ∑ k ∈ range (m + 1), a k * (j.choose k : R)
  have hF (j : ℕ) (hj : j ≤ m) :
      F j = ∑ k ∈ range (j + 1), (j.choose k : R) * a k := by
    dsimp [F]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by lia : j + 1 ≤ m + 1))]
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · intro k _ hkj
      have hk : j < k := by have := mem_range.not.mp hkj; lia
      rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]
  have hdiff : (fwdDiff (1 : ℕ))^[m] F 0 = a m := by
    have heq : F = ∑ k ∈ range (m + 1), a k • (fun j : ℕ ↦ (j.choose k : R)) := by
      funext j
      simp only [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    simp only [fwdDiff_iter_finsetSum, fwdDiff_iter_const_smul, Finset.sum_apply,
      Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul]
    simp
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  simp only [smul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at hdiff
  rw [← hdiff]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hF j (by have := mem_range.mp hj; lia)]

end Finset
