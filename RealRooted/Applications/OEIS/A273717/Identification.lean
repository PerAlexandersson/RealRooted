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
factorial convention, then apply two-seed recurrence uniqueness. This gives
`A273717_coeff_eq_Pc`, the agreement of the native rows with the factorial
coefficient sum, without a factorial telescope.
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
  rw [coeff_coeff_generatingFunction, a273717Coeff]
  simp only [a273717Term_nat, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  lia

/-- The factorial-sum identification also covers negative integer coefficient indices. -/
theorem coeff_generatingFunction_eq_a273717Coeff_int (n : ℕ) (k : ℤ) :
    (if 0 ≤ k then
      (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k.toNat else 0) =
      a273717Coeff n k := by
  by_cases hk : 0 ≤ k
  · rw [ite_eq_left hk, coeff_generatingFunction_eq_a273717Coeff, Int.toNat_of_nonneg hk]
  · rw [ite_eq_right hk, a273717Coeff]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    simp [a273717Term, a273717ReciprocalFactorial,
      reciprocalFactorial_of_neg (by lia : k - (j : ℤ) < 0)]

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

namespace RealRooted.Applications.OEIS

/-- The native recurrence agrees with its factorial coefficient sum. -/
lemma A273717_coeff_eq_Pc : ∀ (m k : ℕ),
    (A273717 m).coeff k = a273717Coeff m (k : ℤ) :=
  RealRooted.A273717.native_coeff_eq_a273717Coeff

end RealRooted.Applications.OEIS
