/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Integrals of a real power times a logarithm

This file supplies the improper integral at zero obtained by differentiating
the elementary real-power integral with respect to its exponent.
-/

public section

open Filter MeasureTheory Set Topology

namespace intervalIntegral

private theorem hasDerivAt_rpowLogPrimitive {r x : ℝ} (hr : -1 < r)
    (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ =>
        y ^ (r + 1) / (r + 1) ^ 2 -
          y ^ (r + 1) * Real.log y / (r + 1))
      (-(x ^ r * Real.log x)) x := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hpow := Real.hasDerivAt_rpow_const (p := r + 1) (Or.inl hx.ne')
  have hlog := Real.hasDerivAt_log hx.ne'
  have h := (hpow.div_const ((r + 1) ^ 2)).sub
    ((hpow.mul hlog).div_const (r + 1))
  have hscalar :
      (r + 1) * x ^ (r + 1 - 1) / (r + 1) ^ 2 -
          ((r + 1) * x ^ (r + 1 - 1) * Real.log x +
            x ^ (r + 1) * x⁻¹) / (r + 1) =
        -(x ^ r * Real.log x) := by
    rw [show r + 1 - 1 = r by ring, Real.rpow_add_one hx.ne' r]
    field_simp
    ring
  exact h.congr_deriv hscalar

private theorem tendsto_rpowLogPrimitive_zero {r : ℝ} (hr : -1 < r) :
    Tendsto
      (fun x : ℝ =>
        x ^ (r + 1) / (r + 1) ^ 2 -
          x ^ (r + 1) * Real.log x / (r + 1))
      (𝓝[>] 0) (𝓝 0) := by
  have hr1 : 0 < r + 1 := by linarith
  have hpow : Tendsto (fun x : ℝ => x ^ (r + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun x : ℝ => x ^ (r + 1))
        (Ioi 0) 0 :=
      (Real.continuous_rpow_const hr1.le).continuousAt.continuousWithinAt
    simpa [Real.zero_rpow hr1.ne'] using
      hc.tendsto
  have hlogpow :
      Tendsto (fun x : ℝ => Real.log x * x ^ (r + 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero hr1
  have h := (hpow.div_const ((r + 1) ^ 2)).sub
    (hlogpow.mul_const ((r + 1)⁻¹))
  convert h using 1
  · ext x
    ring
  · simp

private theorem tendsto_rpowLogPrimitive_one {r : ℝ} (hr : -1 < r) :
    Tendsto
      (fun x : ℝ =>
        x ^ (r + 1) / (r + 1) ^ 2 -
          x ^ (r + 1) * Real.log x / (r + 1))
      (𝓝[<] 1)
      (𝓝 ((r + 1)⁻¹ ^ 2)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hcont : ContinuousAt
      (fun x : ℝ =>
        x ^ (r + 1) / (r + 1) ^ 2 -
          x ^ (r + 1) * Real.log x / (r + 1)) 1 :=
    (((continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul_const
      (((r + 1) ^ 2)⁻¹)).sub
        (((continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul
          (Real.continuousAt_log one_ne_zero)).mul_const ((r + 1)⁻¹)))
  have hvalue :
      (1 : ℝ) ^ (r + 1) / (r + 1) ^ 2 -
          1 ^ (r + 1) * Real.log 1 / (r + 1) =
        (r + 1)⁻¹ ^ 2 := by
    simp only [Real.one_rpow, Real.log_one, mul_zero, zero_div, sub_zero]
    field_simp
  rw [← hvalue]
  exact hcont.tendsto.mono_left inf_le_left

/-- For `r > -1`, `x ^ r * log x` is interval-integrable across zero. -/
theorem intervalIntegrable_rpow_mul_log {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun x : ℝ => x ^ r * Real.log x) volume 0 1 := by
  let raw := fun x : ℝ =>
    x ^ (r + 1) / (r + 1) ^ 2 -
      x ^ (r + 1) * Real.log x / (r + 1)
  have hraw_cont : ContinuousOn raw (Ioo (0 : ℝ) 1) := by
    have h0 : ∀ x ∈ Ioo (0 : ℝ) 1, x ≠ 0 := fun x hx => hx.1.ne'
    refine ((ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (h0 x hx)).div_const _).sub
      (((ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (h0 x hx)).mul
        (Real.continuousOn_log.mono fun x hx => h0 x hx)).div_const _)
  have hneg_int : IntervalIntegrable
      (fun x : ℝ => -(x ^ r * Real.log x)) volume 0 1 := by
    refine intervalIntegrable_deriv_of_nonneg (g := extendFrom (Ioo (0 : ℝ) 1) raw)
      (by simpa [uIcc_of_le] using continuousOn_Icc_extendFrom_Ioo hraw_cont
            (tendsto_rpowLogPrimitive_zero hr) (tendsto_rpowLogPrimitive_one hr)) ?_ ?_ <;>
    intro x hx <;> rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    · refine (hasDerivAt_rpowLogPrimitive hr hx.1).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact extendFrom_extends hraw_cont y hy
    · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx.1.le r)
        (Real.log_nonpos hx.1.le hx.2.le))
  convert hneg_int.neg using 1
  ext x
  simp

/-- The integral of `x ^ r * log x` from zero to one. -/
theorem integral_rpow_mul_log_zero_one {r : ℝ} (hr : -1 < r) :
    (∫ x : ℝ in 0..1, x ^ r * Real.log x) = -1 / (r + 1) ^ 2 := by
  have hint : IntervalIntegrable
      (fun x : ℝ => -(x ^ r * Real.log x)) volume 0 1 :=
    (intervalIntegrable_rpow_mul_log hr).neg
  have hneg :
      (∫ x : ℝ in 0..1, -(x ^ r * Real.log x)) = (r + 1)⁻¹ ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := fun x : ℝ =>
        x ^ (r + 1) / (r + 1) ^ 2 -
          x ^ (r + 1) * Real.log x / (r + 1))
      (fa := 0) (fb := (r + 1)⁻¹ ^ 2)
      (hint := hint)]
    · ring
    · norm_num
    · exact fun x hx => hasDerivAt_rpowLogPrimitive hr hx.1
    · exact tendsto_rpowLogPrimitive_zero hr
    · exact tendsto_rpowLogPrimitive_one hr
  have hneg' : -(∫ x : ℝ in 0..1, x ^ r * Real.log x) =
      (r + 1)⁻¹ ^ 2 := by
    rwa [← integral_neg]
  calc
    (∫ x : ℝ in 0..1, x ^ r * Real.log x) = -((r + 1)⁻¹ ^ 2) := by
      linarith
    _ = -1 / (r + 1) ^ 2 := by field_simp

end intervalIntegral
