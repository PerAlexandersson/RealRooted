/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Quantitative sign-comparison bounds

These are the scalar estimates in Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`, with the constants and simplified second
ratio confirmed in `REFEREE_REPORT.md`. The geometric-tail lemma accepts a
termwise bound; it does not assert the missing Fourier estimate for sections.
-/

public section

open Finset

namespace RealRooted.LegendrePerturbation

/-- The first three normalized terms dominate a quadratic in `|q|z`. -/
theorem quadratic_head_ge {q z c d D : ℝ} (hq : |q| ≤ 1) (hz : 0 ≤ z)
    (hc : 2 ≤ c) (hd : d ≤ D) (hD : 0 ≤ D) :
    1 - (1 / 2 + D) * (|q| * z) + (|q| * z) ^ 2 / 2 ≤
      1 - q * z / 2 + q ^ 2 * (c * z ^ 2 / 4 - d * z) := by
  have hqabs := abs_nonneg q
  have hq_sq : q ^ 2 ≤ |q| := by nlinarith [sq_abs q]
  have hqz := mul_le_mul_of_nonneg_right (le_abs_self q) hz
  have hq_sq_z := mul_le_mul_of_nonneg_right hq_sq hz
  have hfirst := mul_nonneg (sub_nonneg.mpr hc)
    (mul_nonneg (sq_nonneg q) (sq_nonneg z))
  have hsecond := mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg (sq_nonneg q) hz)
  have hthird := mul_le_mul_of_nonneg_left hq_sq_z hD
  have habs : (|q| * z) ^ 2 = q ^ 2 * z ^ 2 := by
    calc
      (|q| * z) ^ 2 = |q| ^ 2 * z ^ 2 := by ring
      _ = q ^ 2 * z ^ 2 := by rw [sq_abs]
  nlinarith only [hfirst, hsecond, hthird, hqz, habs]

/-- The uniform lower bound for the first three normalized terms in degrees at least six. -/
theorem quadratic_head_ge_large {q z c d : ℝ} (hq : |q| ≤ 1) (hz : 0 ≤ z)
    (hc : 2 ≤ c) (hd : d ≤ 7 / 20) :
    511 / 800 ≤ 1 - q * z / 2 + q ^ 2 * (c * z ^ 2 / 4 - d * z) := by
  have hh := quadratic_head_ge hq hz hc hd (by norm_num : (0 : ℝ) ≤ 7 / 20)
  nlinarith [sq_nonneg (|q| * z - 17 / 20)]

/-- The lower bound for the first three normalized terms in degrees four and five. -/
theorem quadratic_head_ge_small {q z c d : ℝ} (hq : |q| ≤ 1) (hz : 0 ≤ z)
    (hc : 2 ≤ c) (hd : d ≤ 5 / 12) :
    167 / 288 ≤ 1 - q * z / 2 + q ^ 2 * (c * z ^ 2 / 4 - d * z) := by
  have hh := quadratic_head_ge hq hz hc hd (by norm_num : (0 : ℝ) ≤ 5 / 12)
  nlinarith [sq_nonneg (|q| * z - 11 / 12)]

/-- Independent weights of absolute value at most one preserve a geometric-tail bound. -/
theorem abs_sum_mul_le_quarter {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (a t : ℕ → ℝ)
    (ha : ∀ j ∈ Ico 3 N, |a j| ≤ 1)
    (ht : ∀ j ∈ Ico 3 N, |t j| ≤ K * (1 / 2 : ℝ) ^ j) :
    |∑ j ∈ Ico 3 N, a j * t j| ≤ K / 4 := by
  calc
    |∑ j ∈ Ico 3 N, a j * t j| ≤ ∑ j ∈ Ico 3 N, |a j * t j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ico 3 N, K * (1 / 2 : ℝ) ^ j := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      calc
        |a j| * |t j| ≤ 1 * |t j| := mul_le_mul_of_nonneg_right (ha j hj) (abs_nonneg _)
        _ ≤ K * (1 / 2 : ℝ) ^ j := by simpa only [one_mul] using ht j hj
    _ = K * ∑ j ∈ Ico 3 N, (1 / 2 : ℝ) ^ j := (mul_sum _ _ _).symm
    _ ≤ K / 4 := by
      have hg := geom_sum_Ico_le_of_lt_one (m := 3) (n := N)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      norm_num at hg
      nlinarith [mul_le_mul_of_nonneg_left hg hK]

/-- The Gaussian-tail constant is strictly smaller than the lower head bound. -/
theorem sqrt_two_pi_div_four_lt : Real.sqrt (2 * Real.pi) / 4 < 511 / 800 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)
  have hp := Real.pi_lt_d2
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

end RealRooted.LegendrePerturbation
