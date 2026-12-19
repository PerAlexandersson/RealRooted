/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import RealRooted.Legendre.CubicSections
import RealRooted.Legendre.CubicCoefficients
import RealRooted.Legendre.CubicFourier
import RealRooted.Legendre.CubicCentral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-!
# Uniform tail bound at Legendre extrema

We combine the Fourier coefficient estimate with the Sonin energy lower bound.
The resulting bound permits arbitrary independent coefficients in the tail,
as required by Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`.
-/

public section

noncomputable section

open Polynomial Real

namespace RealRooted.LegendrePerturbation

/-- Every positive-index transformed section has a geometric relative bound
at an interior stationary point of the degree-`n` Legendre polynomial. -/
theorem abs_transformedSection_eval_le (m j : ℕ) (hmj : j + 1 ≤ m) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hu : (shiftedLegendreReal (m + (j + 1))).derivative.eval u = 0) :
    |(transformedSection (m + (j + 1)) (j + 1)).eval u| ≤
      Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (j + 1) *
        |(shiftedLegendreReal (m + (j + 1))).eval u| := by
  let r := Real.sqrt (u * (1 - u))
  let b := ‖((laplaceKernel (1 - 2 * u) (2 * r)) ^ m).coeff (m + (j + 1))‖
  let L := (shiftedLegendreReal (m + (j + 1))).eval u
  let T := (transformedSection (m + (j + 1)) (j + 1)).eval u
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrsq : r ^ 2 = u * (1 - u) := Real.sq_sqrt (by positivity)
  have hrhalf : r ≤ 1 / 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have hm : m ≠ 0 := by lia
  have hb := norm_coeff_laplaceKernel_pow_le (by nlinarith [hrsq] : (1 - 2 * u) ^ 2 +
    (2 * r) ^ 2 = 1) (by positivity : 0 < 2 * r) m (m + (j + 1)) hm
  have hbprod : 8 * (m : ℝ) * r ^ 2 * b ^ 2 ≤ Real.pi := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) * (2 * r) ^ 2)).mp
      ((Real.le_sqrt (norm_nonneg _) (by positivity)).mp hb)
    nlinarith only [h]
  have htr : |T| = r ^ (j + 1) * b := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_neg,
      Complex.norm_I, one_mul, abs_of_nonneg (Real.sqrt_nonneg (u * (1 - u)))] using
      congrArg norm (transformedSection_eval_eq_coeff m (j + 1) hu0 hu1)
  have hL : 1 ≤ 4 * (m : ℝ) * L ^ 2 := by
    have h := shiftedLegendreReal_sq_eval_ge (by lia) hu
    rw [div_le_iff₀ (by positivity)] at h
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hmj
    push_cast at h
    nlinarith only [h, mul_nonneg (sub_nonneg.2 this) (sq_nonneg L)]
  apply (sq_le_sq₀ (abs_nonneg T) (by positivity)).mp
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 8 * (m : ℝ))).mp
  calc
    8 * (m : ℝ) * |T| ^ 2 = (r ^ j) ^ 2 * (8 * m * r ^ 2 * b ^ 2) := by rw [htr, pow_succ]; ring
    _ ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * Real.pi := by gcongr
    _ ≤ (4 * m * L ^ 2) * (((1 / 2 : ℝ) ^ j) ^ 2 * Real.pi) :=
      by apply le_mul_of_one_le_left _ hL; positivity
    _ = 8 * m * (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ (j + 1) * |L|) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, pow_succ]
      ring

end RealRooted.LegendrePerturbation
