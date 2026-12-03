/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Applications.OEIS.A114580.Identification
public import RealRooted.Applications.OEIS.A114580.Model
import RealRooted.Applications.OEIS.A114580.GeneratingFunction
import RealRooted.EulerOperator.PowerSeries
import RealRooted.Mathlib.RingTheory.PowerSeries.MapDerivation
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The literal A114580 recurrence

Coefficient extraction from the differential equation identifies the binary-run
model with the literal three-lag derivative recurrence. The operator below is
exactly `pointingStep` from the downstream proofs repository (issue #2231).
-/

@[expose] public section

namespace RealRooted.A114580

open Polynomial

noncomputable section

/-- The differential recurrence operator for the Motzkin ascent rows. -/
def pointingStep (n : ℕ) (p q r : ℝ[X]) : ℝ[X] :=
  C (-2 * (1 / (5 + (n : ℝ)))) * X * p.derivative +
    C ((-8 / 5) * (1 / (5 + (n : ℝ)))) * X ^ 2 * p.derivative +
    C (6 * (1 / (5 + (n : ℝ)))) * X * q.derivative +
    C (-6 * (1 / (5 + (n : ℝ)))) * X ^ 2 * q.derivative +
    C (2 * (1 / (5 + (n : ℝ))) * (4 + (n : ℝ))) * p +
    C ((1 / (5 + (n : ℝ))) * (7 / 5 + 3 / 5 * (n : ℝ))) * X * p +
    C (-2 * (1 / (5 + (n : ℝ)))) * q +
    C ((1 / (5 + (n : ℝ))) * (34 / 5 + 18 / 5 * (n : ℝ))) * X * q +
    C ((1 / (5 + (n : ℝ))) * (-1 + -1 * (n : ℝ))) * r +
    C ((1 / (5 + (n : ℝ))) * (4 / 5 + 4 / 5 * (n : ℝ))) * X * r +
    C ((1 / (5 + (n : ℝ))) * (1 / 5 + 1 / 5 * (n : ℝ))) * X ^ 2 * r

/-- The algebraic generating function proves the literal three-lag model recurrence. -/
theorem pointingModel_recurrence (n : ℕ) :
    pointingModel (n + 3) = pointingStep n (pointingModel (n + 2))
      (pointingModel (n + 1)) (pointingModel n) := by
  have h := congrArg (PowerSeries.coeff (n + 3)) generatingFunction_differential
  have he : PowerSeries.X * differentialU * PowerSeries.derivative generatingFunction =
      differentialU * powerSeriesEuler generatingFunction := by
    have hEuler : powerSeriesEuler generatingFunction =
        PowerSeries.X * PowerSeries.derivative generatingFunction := by
      apply PowerSeries.ext
      intro j
      rw [coeff_powerSeriesEuler]
      cases j with
      | zero => simp
      | succ j =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        ring
    rw [hEuler]
    ring
  have hR : PowerSeries.coeff (n + 3) differentialR = 0 := by
    rw [differentialR, ← map_ofNat (PowerSeries.C (R := Polynomial ℝ)) 10]
    rw [map_sub, PowerSeries.coeff_C, ite_eq_right (by lia : n + 3 ≠ 0),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by lia : n + 3 ≠ 1), mul_zero, sub_self]
  rw [he, hR] at h
  simp only [differentialU, differentialV, differentialW, add_mul, sub_mul, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by lia : 2 ≤ n + 3), ite_eq_left (by lia : 3 ≤ n + 3),
    show n + 3 - 2 = n + 1 by lia, show n + 3 - 3 = n by lia,
    coeff_powerSeriesEuler, PowerSeries.coeff_mapDerivation, Polynomial.derivative'_apply,
    coeff_generatingFunction] at h
  apply Polynomial.funext
  intro z
  have hz := congrArg (Polynomial.eval z) h
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat,
    eval_natCast, eval_zero, eval_one] at hz
  simp only [pointingStep, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  have hn : (5 : ℝ) + n ≠ 0 := by positivity
  field_simp [hn]
  push_cast at hz
  linear_combination hz

end

end RealRooted.A114580
