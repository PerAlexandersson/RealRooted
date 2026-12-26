/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Real beta integrals

This file extracts the real interval-integral form of the beta integral from
Mathlib's complex-valued API.
-/

public section

open MeasureTheory Set

noncomputable section

namespace intervalIntegral

private theorem betaWeight_eq_re_betaIntegrand
    {a b x : ℝ} (hx : x ∈ Set.uIoo (0 : ℝ) 1) :
    x ^ a * (1 - x) ^ b =
      ((x : ℂ) ^ (((a + 1 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((b + 1 : ℝ) : ℂ) - 1)).re := by
  have hxpos : 0 < x := by simpa using hx.1
  have hxone : 0 < 1 - x := by simpa using hx.2
  norm_cast
  rw [← Complex.ofReal_cpow hxpos.le, ← Complex.ofReal_cpow hxone.le]
  norm_num

/-- The real beta weight is interval integrable in its classical parameter
range. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun x : ℝ => x ^ a * (1 - x) ^ b)
      volume 0 1 := by
  have hcomplex := Complex.betaIntegral_convergent
    (u := ((a + 1 : ℝ) : ℂ)) (v := ((b + 1 : ℝ) : ℂ))
    (by norm_num; linarith) (by norm_num; linarith)
  have hre : IntervalIntegrable
      (fun x : ℝ =>
        ((x : ℂ) ^ (((a + 1 : ℝ) : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((b + 1 : ℝ) : ℂ) - 1)).re)
      volume 0 1 :=
    ⟨hcomplex.1.re, hcomplex.2.re⟩
  exact hre.congr_uIoo fun x hx => (betaWeight_eq_re_betaIntegrand hx).symm

/-- The classical real beta integral in Gamma-function form. -/
theorem integral_rpow_mul_one_sub_rpow_zero_one
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (∫ x : ℝ in 0..1, x ^ a * (1 - x) ^ b) =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) /
        Real.Gamma (a + b + 2) := by
  have hu : 0 < (((a + 1 : ℝ) : ℂ)).re := by norm_num; linarith
  have hv : 0 < (((b + 1 : ℝ) : ℂ)).re := by norm_num; linarith
  have h := Complex.reCLM.intervalIntegral_comp_comm (Complex.betaIntegral_convergent hu hv)
  simp only [Complex.reCLM_apply] at h
  rw [intervalIntegral.integral_congr_uIoo fun x hx => betaWeight_eq_re_betaIntegrand hx, h,
    ← Complex.betaIntegral, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv,
    show ((a + 1 : ℝ) : ℂ) + (b + 1 : ℝ) = ((a + b + 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

end intervalIntegral
