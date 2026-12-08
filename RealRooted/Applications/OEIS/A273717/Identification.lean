/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A273717Coefficients
public import RealRooted.Applications.OEIS.A273717.CubicLaurent
import RealRooted.Applications.OEIS.A273717.Coefficients
import RealRooted.Applications.OEIS.A273717.Recurrence
import Mathlib.Tactic

/-!
# Identification with the native A273717 coefficient formula

We convert the direct Catalan coefficient formula to the existing extended
factorial convention, then apply two-seed recurrence uniqueness. The old
factorial telescope is not used in either identification.
-/

public noncomputable section

namespace RealRooted.A273717

open PowerSeries
open Applications.OEIS

/-- The guarded natural summand is the existing integer-indexed factorial term. -/
private theorem a273717Term_nat (n k j : ℕ) :
    a273717Term n k j = if j ≤ k ∧ 2 * k + j ≤ n then
      (n - k).factorial * (2 : ℝ) ^ (n - 2 * k - j) /
        (j.factorial * (j + 1).factorial * (k - j).factorial *
          (n - 2 * k - j).factorial) else 0 := by
  by_cases hj : j ≤ k
  · simp only [hj, true_and]
    by_cases h : 2 * k + j ≤ n
    · have hnk : (n : ℤ) - k = ((n - k : ℕ) : ℤ) := by lia
      have hkj : (k : ℤ) - j = ((k - j : ℕ) : ℤ) := by lia
      have hnj : (n : ℤ) - 2 * k - j = ((n - 2 * k - j : ℕ) : ℤ) := by lia
      have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by lia
      rw [ite_eq_left h, a273717Term, hnk, hkj, hnj, hj1]
      simp only [a273717Factorial, Nat.cast_nonneg, ite_true, Int.toNat_natCast,
        a273717ReciprocalFactorial, reciprocalFactorial_natCast,
        Rat.cast_inv, Rat.cast_natCast, zpow_natCast]
      field_simp
    · rw [ite_eq_right h]
      simp only [a273717Term, a273717ReciprocalFactorial]
      rw [reciprocalFactorial_of_neg (by lia : (n : ℤ) - 2 * k - j < 0),
        Rat.cast_zero, mul_zero]
  · rw [ite_eq_right (by simp only [hj, false_and, not_false_eq_true])]
    simp only [a273717Term, a273717ReciprocalFactorial]
    rw [reciprocalFactorial_of_neg (by lia : (k : ℤ) - j < 0), Rat.cast_zero]
    ring

/-- The Catalan branch has exactly the pre-existing factorial-sum coefficients. -/
theorem coeff_generatingFunction_eq_a273717Coeff (n k : ℕ) :
    (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k =
      a273717Coeff n k := by
  by_cases hk : k ≤ n + 1
  · rw [coeff_coeff_generatingFunction]
    have he : a273717Coeff n k =
        ∑ j ∈ Finset.range (k + 1), a273717Term n k j := by
      rw [a273717Coeff]
      symm
      apply Finset.sum_subset (Finset.range_mono (by lia : k + 1 ≤ n + 2))
      intro j _ hj
      rw [a273717Term_nat, ite_eq_right (by
        have : k + 1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
        lia)]
    rw [he]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; lia
    rw [a273717Term_nat, ite_and, ite_eq_left hjk]
  · rw [coeff_coeff_generatingFunction_eq_zero n k (by lia), a273717Coeff]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [a273717Term_nat, ite_eq_right (by lia : ¬(j ≤ k ∧ 2 * k + j ≤ n))]

/-- The factorial-sum identification also covers negative integer coefficient indices. -/
theorem coeff_generatingFunction_eq_a273717Coeff_int (n : ℕ) (k : ℤ) :
    (if 0 ≤ k then
      (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k.toNat else 0) =
      a273717Coeff n k := by
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, coeff_generatingFunction_eq_a273717Coeff, Int.toNat_of_nonneg hk]
  · rw [ite_eq_right hk, a273717Coeff]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp only [a273717Term, a273717ReciprocalFactorial]
    rw [reciprocalFactorial_of_neg (by lia : k - (j : ℤ) < 0), Rat.cast_zero]
    ring

/-- The native recurrence rows are the coefficients of the Catalan generating function. -/
theorem native_eq_coeff_generatingFunction (n : ℕ) :
    Applications.OEIS.A273717 n =
      coeff n (generatingFunction (Polynomial.X : Polynomial ℝ)) :=
  eq_coeff_generatingFunction_of_recurrence Applications.OEIS.A273717 rfl rfl A273717_rec n

/-- A telescope-free proof of the native factorial coefficient identity. -/
theorem native_coeff_eq_a273717Coeff (n k : ℕ) :
    (Applications.OEIS.A273717 n).coeff k = a273717Coeff n k := by
  rw [native_eq_coeff_generatingFunction, coeff_generatingFunction_eq_a273717Coeff]

end RealRooted.A273717
