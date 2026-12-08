/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A273717.CubicLaurent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Applications.OEIS.A273717.Differential
import RealRooted.EulerOperator.QuadraticCertificate
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The native two-lag recurrence for the A273717 Catalan branch

We extract the coefficient of degree `n+2` from the first-order differential
identity and identify every native recurrence implementation from two seeds.
-/

public noncomputable section

namespace RealRooted.A273717

open Polynomial

local notation "P" => fun n ↦ PowerSeries.coeff n (generatingFunction (X : ℝ[X]))

/-- The constant row selected by the normalized quadratic branch. -/
theorem coeff_zero_generatingFunction : P 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (generatingFunction_quadratic (X : ℝ[X]))
  simp only [quadraticLeading, quadraticLinear, sub_mul, one_mul, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul'] at h
  norm_num [PowerSeries.coeff_one] at h
  change PowerSeries.coeff 0 (generatingFunction (X : ℝ[X])) = 1
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  linear_combination -h

/-- The first positive row selected by the normalized quadratic branch. -/
theorem coeff_one_generatingFunction : P 1 = 2 := by
  have h := congrArg (PowerSeries.coeff 1) (generatingFunction_quadratic (X : ℝ[X]))
  simp only [quadraticLeading, quadraticLinear, sub_mul, one_mul, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
    coeff_zero_generatingFunction] at h
  norm_num [PowerSeries.coeff_one] at h
  linear_combination -h

/-- The exact denominator-cleared native recurrence of issue #2235, equation (4). -/
theorem coeff_generatingFunction_recurrence (n : ℕ) :
    C ((n : ℝ) + 5) * P (n + 2) =
      C (-14) * X * (P (n + 1)).derivative +
      (C 12 * X + C (-8) * X ^ 2) * (P n).derivative +
      C (16 + 8 * (n : ℝ)) * P (n + 1) +
      (C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * P n := by
  have hode : differentialU * powerSeriesEuler (generatingFunction (X : ℝ[X])) +
      differentialW * PowerSeries.mapDerivation derivative' (generatingFunction (X : ℝ[X])) +
      differentialV * generatingFunction (X : ℝ[X]) = 3 := by
    rw [← powerSeriesEulerDerivation_apply]
    change differentialU * (PowerSeries.X * PowerSeries.derivative _) + _ + _ = _
    linear_combination generatingFunction_differential
  have h := congrArg (PowerSeries.coeff (n + 2)) hode
  have hR : PowerSeries.coeff (n + 2) (3 : PowerSeries ℝ[X]) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℝ[X])) 3, PowerSeries.coeff_C,
      ite_eq_right (by lia : n + 2 ≠ 0)]
  rw [hR] at h
  simp only [differentialU, differentialV, differentialW,
    add_mul, sub_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by lia : 2 ≤ n + 2), Nat.add_sub_cancel,
    coeff_powerSeriesEuler, PowerSeries.coeff_mapDerivation, derivative'_apply] at h
  apply Polynomial.funext
  intro z
  have hz := congrArg (eval z) h
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat,
    eval_natCast, eval_zero, eval_C] at hz ⊢
  push_cast at hz
  linear_combination hz

/-- Two seeds and the native recurrence identify the Catalan generating-function rows. -/
theorem eq_coeff_generatingFunction_of_recurrence (Q : ℕ → ℝ[X])
    (h0 : Q 0 = 1) (h1 : Q 1 = 2)
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 5) * Q (n + 2) =
      C (-14) * X * (Q (n + 1)).derivative +
      (C 12 * X + C (-8) * X ^ 2) * (Q n).derivative +
      C (16 + 8 * (n : ℝ)) * Q (n + 1) +
      (C (-12 - 12 * (n : ℝ)) + C (5 + 5 * (n : ℝ)) * X) * Q n)
    (n : ℕ) : Q n = P n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [h0, coeff_zero_generatingFunction]
  | one => rw [h1, coeff_one_generatingFunction]
  | more n hn hn1 =>
    apply mul_left_cancel₀
      (show C ((n : ℝ) + 5) ≠ (0 : ℝ[X]) by exact C_ne_zero.mpr (by positivity))
    rw [hrec, coeff_generatingFunction_recurrence, hn, hn1]

end RealRooted.A273717
