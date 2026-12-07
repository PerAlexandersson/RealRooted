/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A093127.GeneratingFunction
import RealRooted.PowerSeries.Narayana.GeneratingFunction
import RealRooted.CombinatorialExamples.CatalanWordPeaks.GeneratingFunction
import Mathlib.Tactic

/-!
# Lagrange coefficients of the A093127 auxiliary branch

We specialize the Narayana Lagrange equation by `x ↦ xt`. The existing diagonal
ring homomorphism transports the equation as well as its exact coefficients.
The zero row is kept separate, as required by the correction in issue #2242.
-/

public noncomputable section

namespace RealRooted.A093127

open PowerSeries
open CatalanWordPeaks.GeneratingFunction

/-- Diagonal specialization of the Narayana branch gives the auxiliary series. -/
private theorem auxiliarySeries_eq_one_add_diagonal :
    auxiliarySeries = 1 + diagonal (NarayanaSeries.series (A := ℝ)) := by
  symm
  apply eq_auxiliarySeries
  have h := congrArg (diagonalHom (A := ℝ)) (NarayanaSeries.series_eq (A := ℝ))
  simp only [map_mul, map_add, map_one, diagonalHom_X, diagonalHom_C_X] at h
  change diagonal NarayanaSeries.series =
    X * (1 + diagonal NarayanaSeries.series) *
      (1 + C Polynomial.X * X * diagonal NarayanaSeries.series) at h
  linear_combination h

/-- The Lagrange coefficient formula, with the full support guard. -/
theorem coeff_coeff_auxiliarySeries {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    (coeff N auxiliarySeries).coeff k =
      if 2 * k + 1 ≤ N then
        ((N - k).choose k : ℝ) * ((N - k).choose (k + 1) : ℝ) / (N - k : ℕ)
      else 0 := by
  rw [auxiliarySeries_eq_one_add_diagonal, map_add, coeff_one, ite_eq_right hN,
    zero_add, coeff_diagonal]
  by_cases hk : 2 * k + 1 ≤ N
  · have hkn : k ≤ N := by lia
    have hm : N - k = (N - k - 1) + 1 := by lia
    have hkm : k ≤ N - k - 1 := by lia
    rw [ite_eq_left hkn, ite_eq_left hk, hm]
    have h := NarayanaSeries.succ_mul_coeff_coeff_series (A := ℝ) (N - k - 1) k
    rw [ite_eq_left hkm] at h
    apply (eq_div_iff (by positivity : ((N - k - 1 + 1 : ℕ) : ℝ) ≠ 0)).mpr
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  · rw [ite_eq_right hk]
    by_cases hkn : k ≤ N
    · rw [ite_eq_left hkn]
      rcases hm : N - k with _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, NarayanaSeries.constantCoeff_series,
          Polynomial.coeff_zero]
      · have hkm : ¬ k ≤ m := by lia
        have h := NarayanaSeries.succ_mul_coeff_coeff_series (A := ℝ) m k
        rw [ite_eq_right hkm] at h
        exact (mul_eq_zero.mp h).resolve_left (by positivity)
    · rw [ite_eq_right hkn]

/-- The positive rows have the difference of the two Lagrange coefficients. -/
theorem coeff_row_eq_lagrange {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    (row n).coeff k = (coeff (n + 2) auxiliarySeries).coeff k -
      (coeff n auxiliarySeries).coeff (k - 1) := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [row_eq_auxiliarySeries hn, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Nat.add_sub_cancel]

end RealRooted.A093127
