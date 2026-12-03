/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.Basic
public import RealRooted.Legendre.CubicRows
import RealRooted.Legendre.CubicBounds
import RealRooted.Legendre.CubicCentral
import RealRooted.Legendre.CubicSignGrid
import RealRooted.Legendre.CubicSections
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Strict sign agreement at every Legendre extremum

We prove the comparison for arbitrary independent bounded tail weights.
This is the analytic sign conclusion of Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`, with the referee's small-degree estimates.
-/

public section

noncomputable section

open Polynomial Finset Real

namespace RealRooted.LegendrePerturbation

private theorem head_tail_mul_pos {R L t c : ℝ} (hL : L ≠ 0)
    (hR : c ≤ R) (ht : |t| < c * |L|) : 0 < (R * L + t) * L := by
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · rw [abs_of_neg hneg] at ht
    have hb := (abs_lt.mp ht).2
    have hm := mul_le_mul_of_nonpos_right hR hneg.le
    exact mul_pos_of_neg_of_neg (by nlinarith) hneg
  · rw [abs_of_pos hpos] at ht
    have hb := (abs_lt.mp ht).1
    have hm := mul_le_mul_of_nonneg_right hR hpos.le
    exact mul_pos (by nlinarith) hpos

/-- The weighted transformed row has the Legendre sign at every stationary
point, for all admissible low weights and independent bounded tail weights. -/
theorem transformedPolynomial_eval_mul_pos (k : ℕ) {a : ℕ → ℝ} {q : ℝ}
    (hq : |q| ≤ 1) (ha0 : a 0 = 1) (ha1 : a 1 = q) (ha2 : a 2 = q ^ 2)
    (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) {u : ℝ}
    (hu : (shiftedLegendreReal (k + 2)).derivative.IsRoot u) :
    0 < (transformedPolynomial (k + 2) a).eval u * (shiftedLegendreReal (k + 2)).eval u := by
  have hub := shiftedLegendreReal_derivative_isRoot_mem_Ioo (by lia : 2 ≤ k + 2) hu
  have hu0 := hub.1
  have hu1 := hub.2
  have hLne : (shiftedLegendreReal (k + 2)).eval u ≠ 0 := by
    have h := shiftedLegendreReal_sq_eval_ge (by lia : k + 2 ≠ 0) hu
    have hp : (0 : ℝ) < 1 / (2 * ((k + 2 : ℕ) : ℝ)) := by positivity
    intro hz
    rw [hz] at h
    nlinarith
  by_cases hk : k < 2
  · have hhalf : (k + 2) / 2 = 1 := by lia
    have hrow : (transformedPolynomial (k + 2) a).eval u =
        (1 - 2 * q * u * (1 - u)) * (shiftedLegendreReal (k + 2)).eval u := by
      rw [transformedPolynomial_eq_sum, hhalf, eval_finsetSum]
      norm_num only [sum_range_succ, sum_range_zero, eval_mul, eval_C,
        ha0, ha1, one_mul, zero_add]
      rw [transformedSection_zero, transformedSection_one_eval k hub.1 hub.2 hu]
      ring
    have hq1 : q ≤ 1 := (le_abs_self q).trans hq
    have hz : 0 ≤ u * (1 - u) := by positivity
    have hqz := mul_le_mul_of_nonneg_right hq1 hz
    have hR : 1 / 2 ≤ 1 - 2 * q * u * (1 - u) := by
      nlinarith [sq_nonneg (u - 1 / 2)]
    rw [hrow]
    have hp := head_tail_mul_pos hLne hR
      (by simp only [abs_zero]; positivity : |(0 : ℝ)| < 1 / 2 *
        |(shiftedLegendreReal (k + 2)).eval u|)
    simpa only [add_zero] using hp
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by lia⟩
    let L := (shiftedLegendreReal (n + 4)).eval u
    let H := (transformedSection (n + 4) 0).eval u +
      q * (transformedSection (n + 4) 1).eval u +
      q ^ 2 * (transformedSection (n + 4) 2).eval u
    let z := 4 * u * (1 - u)
    let c := (2 * (n : ℝ) + 7) / (n + 3)
    let d := ((n : ℝ) + 5) / (4 * (n + 3))
    let R := 1 - q * z / 2 + q ^ 2 * (c * z ^ 2 / 4 - d * z)
    have hhead : H = R * L := first_three_transformedSections_eval n q hub.1 hub.2 hu
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hc : 2 ≤ c := by
      apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 3)).mpr
      linarith
    by_cases hn : n < 2
    · have hhalf : (n + 4) / 2 = 2 := by lia
      have hd : d ≤ 5 / 12 := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 3))).mpr
        linarith
      have hR : 167 / 288 ≤ R := quadratic_head_ge_small hq hz hc hd
      have hrow : (transformedPolynomial (n + 4) a).eval u = H := by
        rw [transformedPolynomial_eq_sum, hhalf, eval_finsetSum]
        norm_num only [sum_range_succ, sum_range_zero, eval_mul, eval_C,
          ha0, ha1, ha2, one_mul, zero_add]
        rfl
      rw [hrow, hhead]
      have hp := head_tail_mul_pos hLne hR
        (by simp only [abs_zero]; positivity : |(0 : ℝ)| < 167 / 288 * |L|)
      simpa only [add_zero] using hp
    · have hd : d ≤ 7 / 20 := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * ((n : ℝ) + 3))).mpr
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (Nat.not_lt.mp hn)
        linarith
      have hR : 511 / 800 ≤ R := quadratic_head_ge_large hq hz hc hd
      let t := ∑ j ∈ Ico 3 ((n + 4) / 2 + 1), a j * (transformedSection (n + 4) j).eval u
      have htail : |t| ≤ Real.sqrt (2 * Real.pi) * |L| / 4 :=
        abs_transformedPolynomial_tail_le (n + 4) hub.1 hub.2 hu ha
      have hstrict : |t| < 511 / 800 * |L| := by
        have hp := mul_lt_mul_of_pos_right sqrt_two_pi_div_four_lt (abs_pos.mpr hLne)
        nlinarith only [htail, hp]
      have hrow : (transformedPolynomial (n + 4) a).eval u = H + t := by
        rw [transformedPolynomial_eq_sum, eval_finsetSum]
        simp only [eval_mul, eval_C]
        rw [← sum_range_add_sum_Ico _ (by have := Nat.mod_add_div (n + 4) 2; lia :
          3 ≤ (n + 4) / 2 + 1)]
        congr 1
        norm_num only [sum_range_succ, sum_range_zero, ha0, ha1, ha2, one_mul, zero_add]
        rfl
      rw [hrow, hhead]
      exact head_tail_mul_pos hLne hR hstrict

end RealRooted.LegendrePerturbation
