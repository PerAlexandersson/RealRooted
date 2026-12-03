/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Polynomial.Fourier
import RealRooted.Legendre.CubicGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic

/-!
# Fourier coefficient bound for the Legendre Laplace kernel

On the unit circle the quadratic kernel is a unit factor times
`y + i s cos θ`. Its coefficient integral is bounded by the angular norm
envelope, then by a Gaussian integral, as in Theorem 1 of the unpublished
manuscript `short-proofs/A176331/REPORT.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Real MeasureTheory Set

namespace RealRooted.LegendrePerturbation

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The quadratic polynomial whose circle values give the Legendre Laplace integrand. -/
def laplaceKernel (y s : ℝ) : ℂ[X] :=
  C (Complex.I * (s / 2)) * (X ^ 2 + 1) + C (y : ℂ) * X

/-- Polynomial coefficients are bounded by the mean norm of their unit-circle values. -/
theorem norm_coeff_le_integral_toAddCircle (p : ℂ[X]) (k : ℕ) :
    ‖p.coeff k‖ ≤ (1 / (2 * Real.pi)) *
      ∫ t in (0 : ℝ)..2 * Real.pi, ‖p.toAddCircle (t : AddCircle (2 * Real.pi))‖ := by
  rw [← fourierCoeff_toAddCircle_natCast, fourierCoeff_eq_intervalIntegral _ _ 0,
    zero_add, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∫ t in (0 : ℝ)..2 * Real.pi,
        ‖fourier (-(k : ℤ)) (t : AddCircle (2 * Real.pi)) •
          p.toAddCircle (t : AddCircle (2 * Real.pi))‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

/-- The kernel's circle value factors as a unit factor times the Laplace integrand. -/
theorem laplaceKernel_eval_exp (y s t : ℝ) :
    (laplaceKernel y s).eval (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * Complex.I) *
        ((y : ℂ) + ((s * Real.cos t : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · norm_num [laplaceKernel, Complex.exp_mul_I, pow_two,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  · norm_num [laplaceKernel, Complex.exp_mul_I, pow_two,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    linear_combination -(s / 2) * (Real.sin_sq_add_cos_sq t)

/-- The circle norm of the Legendre Laplace kernel is the square-root envelope. -/
theorem norm_laplaceKernel_eval_exp {y s : ℝ} (hy : y ^ 2 + s ^ 2 = 1) (t : ℝ) :
    ‖(laplaceKernel y s).eval (Complex.exp ((t : ℂ) * Complex.I))‖ =
      Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) := by
  rw [laplaceKernel_eval_exp, norm_mul, Complex.norm_exp]
  norm_num only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, Real.exp_zero, one_mul]
  rw [Complex.norm_add_mul_I]
  congr 1
  linear_combination hy + s ^ 2 * (Real.sin_sq_add_cos_sq t)

private theorem integral_sin_sq_quarter (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..2 * Real.pi, f (Real.sin t ^ 2)) =
      4 * ∫ t in (0 : ℝ)..Real.pi / 2, f (Real.sin t ^ 2) := by
  let g := fun t : ℝ => f (Real.sin t ^ 2)
  have hg : Continuous g := hf.comp (Real.continuous_sin.pow 2)
  have hp : Function.Periodic g Real.pi := by
    intro t
    dsimp [g]
    rw [Real.sin_add_pi, neg_sq]
  have hreflection : (∫ t in Real.pi / 2..Real.pi, g t) =
      ∫ t in (0 : ℝ)..Real.pi / 2, g t := by
    have h := intervalIntegral.integral_comp_sub_left (f := g)
      (a := Real.pi / 2) (b := Real.pi) Real.pi
    simpa only [g, Real.sin_pi_sub, sub_self,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using h
  have hhalf := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hg.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hshift := hp.intervalIntegral_add_eq Real.pi 0
  rw [← two_mul Real.pi, zero_add] at hshift
  have hfull := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 Real.pi)
    (hg.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  change (∫ t in (0 : ℝ)..2 * Real.pi, g t) =
    4 * ∫ t in (0 : ℝ)..Real.pi / 2, g t
  linarith

/-- Every coefficient of a positive power of the Legendre Laplace kernel has
the uniform Gaussian bound. -/
theorem norm_coeff_laplaceKernel_pow_le {y s : ℝ} (hy : y ^ 2 + s ^ 2 = 1)
    (hs : 0 < s) (m k : ℕ) (hm : m ≠ 0) :
    ‖((laplaceKernel y s) ^ m).coeff k‖ ≤
      Real.sqrt (Real.pi / (2 * m * s ^ 2)) := by
  have hb := norm_coeff_le_integral_toAddCircle ((laplaceKernel y s) ^ m) k
  have hv (t : ℝ) :
      ‖((laplaceKernel y s) ^ m).toAddCircle (t : AddCircle (2 * Real.pi))‖ =
        Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) ^ m := by
    rw [Polynomial.toAddCircle, Polynomial.aeval_continuousMap_apply, eval_pow, norm_pow]
    have he : ((AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
      congr 1
      field_simp
    change ‖(laplaceKernel y s).eval
      (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ)‖ ^ m = _
    rw [he, norm_laplaceKernel_eval_exp hy]
  simp_rw [hv] at hb
  have hquarter := integral_sin_sq_quarter
    (fun z => Real.sqrt (1 - s ^ 2 * z) ^ m) (by fun_prop)
  rw [hquarter] at hb
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg y]
  have hgauss := integral_sqrt_one_sub_sin_sq_le m hm hs hs1
  calc
    _ ≤ _ := hb
    _ = (2 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi / 2,
        Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) ^ m) := by ring
    _ ≤ _ := hgauss

end RealRooted.LegendrePerturbation
