/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Gaussian bound for the Legendre coefficient envelope

This is the Gaussian integral estimate used in Theorem 1 of the unpublished
manuscript `short-proofs/A176331/REPORT.md`. The Fourier representation of
the transformed binomial sections is a separate ingredient.
-/

public section

open Real Set MeasureTheory

namespace RealRooted.LegendrePerturbation

/-- The angular Gaussian envelope is bounded by the half-line Gaussian integral. -/
theorem integral_exp_neg_sin_sq_le {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    (2 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi / 2,
      Real.exp (-M * s ^ 2 * Real.sin t ^ 2 / 2)) ≤
        Real.sqrt (Real.pi / (2 * M * s ^ 2)) := by
  let b := 2 * M * s ^ 2 / Real.pi ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hgauss := integrable_exp_neg_mul_sq hb
  have hcont : Continuous (fun t : ℝ => Real.exp (-M * s ^ 2 * Real.sin t ^ 2 / 2)) :=
    by fun_prop
  have hgcont : Continuous (fun t : ℝ => Real.exp (-b * t ^ 2)) := by fun_prop
  have hcmp : (∫ t in (0 : ℝ)..Real.pi / 2,
      Real.exp (-M * s ^ 2 * Real.sin t ^ 2 / 2)) ≤
        ∫ t in (0 : ℝ)..Real.pi / 2, Real.exp (-b * t ^ 2) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)
    intro t ht
    apply Real.exp_le_exp.mpr
    have hsin := Real.mul_le_sin ht.1 ht.2
    have hlin : 0 ≤ 2 / Real.pi * t := mul_nonneg (by positivity) ht.1
    have hsq := mul_self_le_mul_self hlin hsin
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ M * s ^ 2 / 2)
    dsimp [b]
    calc
      _ ≤ -(M * s ^ 2 / 2 * (2 / Real.pi * t * (2 / Real.pi * t))) := by
        nlinarith only [hm]
      _ = _ := by field_simp
  have hext : (∫ t in (0 : ℝ)..Real.pi / 2, Real.exp (-b * t ^ 2)) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-b * t ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    apply setIntegral_mono_set hgauss.integrableOn
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))
    exact Filter.Eventually.of_forall (fun _ ht => ht.1)
  calc
    _ ≤ (2 / Real.pi) * (Real.sqrt (Real.pi / b) / 2) := by
      rw [← integral_gaussian_Ioi]
      exact mul_le_mul_of_nonneg_left (hcmp.trans hext) (by positivity)
    _ = _ := by
      dsimp [b]
      rw [Real.sqrt_div Real.pi_pos.le,
        Real.sqrt_div (by positivity : 0 ≤ 2 * M * s ^ 2),
        Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
      field_simp

/-- A power of the square-root envelope is bounded by an exponential envelope. -/
theorem sqrt_one_sub_pow_le_exp (a : ℝ) (ha : a ≤ 1) (m : ℕ) :
    Real.sqrt (1 - a) ^ m ≤ Real.exp (-(m : ℝ) * a / 2) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ha)
  have he := Real.add_one_le_exp (-a)
  have heq : Real.exp (-a / 2) ^ 2 = Real.exp (-a) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbase : Real.sqrt (1 - a) ≤ Real.exp (-a / 2) := by
    nlinarith [Real.sqrt_nonneg (1 - a), Real.exp_pos (-a / 2)]
  calc
    _ ≤ Real.exp (-a / 2) ^ m := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbase m
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The angular norm envelope has the same Gaussian bound as its exponential majorant. -/
theorem integral_sqrt_one_sub_sin_sq_le (m : ℕ) (hm : m ≠ 0) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    (2 / Real.pi) * (∫ t in (0 : ℝ)..Real.pi / 2,
      Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) ^ m) ≤
        Real.sqrt (Real.pi / (2 * m * s ^ 2)) := by
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) ^ m) :=
    by fun_prop
  have hecont : Continuous (fun t : ℝ => Real.exp (-(m : ℝ) * s ^ 2 * Real.sin t ^ 2 / 2)) :=
    by fun_prop
  have hss : s ^ 2 ≤ 1 := by nlinarith
  have hcmp : (∫ t in (0 : ℝ)..Real.pi / 2,
      Real.sqrt (1 - s ^ 2 * Real.sin t ^ 2) ^ m) ≤
        ∫ t in (0 : ℝ)..Real.pi / 2,
          Real.exp (-(m : ℝ) * s ^ 2 * Real.sin t ^ 2 / 2) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _) (hecont.intervalIntegrable _ _)
    intro t _
    have ht : s ^ 2 * Real.sin t ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t,
        mul_nonneg (sub_nonneg.mpr hss) (sq_nonneg (Real.sin t)),
        sq_nonneg (Real.cos t)]
    have h := sqrt_one_sub_pow_le_exp (s ^ 2 * Real.sin t ^ 2) ht m
    convert h using 1
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left hcmp (by positivity)).trans
    (integral_exp_neg_sin_sq_le (by positivity) hs)

end RealRooted.LegendrePerturbation
