/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A093127.GeneratingFunction
import RealRooted.Applications.OEIS.A093127.Differential
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The native four-lag recurrence for A093127

Coefficient extraction from the second-order Euler equation gives equation (8)
of issue #2242, including its polynomial factors in the row index. Recurrence
uniqueness identifies any native implementation from its four initial rows.
-/

public noncomputable section

namespace RealRooted.A093127

open Polynomial

/-- The algebraic generating function gives the denominator-cleared native recurrence. -/
theorem row_recurrence (n : ℕ) :
    C (((n : ℝ) + 3) * (n + 8)) * row (n + 4) =
      C (((n : ℝ) + 3) * (2 * n + 13)) * row (n + 3) +
      (-C (((n : ℝ) + 3) * (n + 5)) + C (2 * (n : ℝ) ^ 2 + 16 * n + 36) * X) *
        row (n + 2) +
      C ((2 * (n : ℝ) + 3) * (n + 5)) * X * row (n + 1) -
      C ((n : ℝ) * (n + 5)) * X ^ 2 * row n := by
  have h := congrArg (PowerSeries.coeff (n + 4)) generatingFunction_differential
  simp only [discriminant, differentialV, differentialW,
    ← map_pow (PowerSeries.C (R := Polynomial ℝ)), add_mul, sub_mul, neg_mul,
    one_mul, mul_assoc, map_add, map_sub, map_neg, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by lia : 2 ≤ n + 4), ite_eq_left (by lia : 3 ≤ n + 4),
    ite_eq_left (by lia : 4 ≤ n + 4),
    show n + 4 - 2 = n + 2 by lia, show n + 4 - 3 = n + 1 by lia,
    show n + 4 - 4 = n by lia, coeff_powerSeriesEuler_iterate, coeff_powerSeriesEuler,
    coeff_generatingFunction] at h
  have hzero : PowerSeries.coeff (n + 4) (4 : PowerSeries (Polynomial ℝ)) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := Polynomial ℝ)) 4,
      PowerSeries.coeff_C, ite_eq_right (by lia : n + 4 ≠ 0)]
  rw [hzero, neg_zero] at h
  apply Polynomial.funext
  intro z
  have hz := congrArg (Polynomial.eval z) h
  simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_X, eval_pow, eval_ofNat,
    eval_natCast, eval_zero, eval_C, map_mul] at hz ⊢
  push_cast at hz
  linear_combination hz

/-- The first positive row of the algebraic branch. -/
@[simp] theorem row_one : row 1 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) generatingFunction_quadratic
  simp only [quadraticLinear, ← map_pow (PowerSeries.C (R := Polynomial ℝ)),
    sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, coeff_generatingFunction,
    row_zero] at h
  norm_num [PowerSeries.coeff_one] at h
  linear_combination -h

/-- The second row of the algebraic branch. -/
@[simp] theorem row_two : row 2 = 1 + 2 * X := by
  have h := congrArg (PowerSeries.coeff 2) generatingFunction_quadratic
  simp only [quadraticLinear, ← map_pow (PowerSeries.C (R := Polynomial ℝ)),
    sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, coeff_generatingFunction,
    row_one] at h
  norm_num [PowerSeries.coeff_one] at h
  linear_combination -h

/-- The third row of the algebraic branch. -/
@[simp] theorem row_three : row 3 = 1 + 5 * X := by
  have h := congrArg (PowerSeries.coeff 3) generatingFunction_quadratic
  simp only [quadraticLinear, ← map_pow (PowerSeries.C (R := Polynomial ℝ)),
    sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, coeff_generatingFunction,
    row_two] at h
  norm_num [PowerSeries.coeff_one] at h
  linear_combination -h

/-- Four initial rows and the native cleared recurrence identify the algebraic rows. -/
theorem eq_row_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1)
    (h2 : P 2 = 1 + 2 * X) (h3 : P 3 = 1 + 5 * X)
    (hrec : ∀ n : ℕ,
      C (((n : ℝ) + 3) * (n + 8)) * P (n + 4) =
        C (((n : ℝ) + 3) * (2 * n + 13)) * P (n + 3) +
        (-C (((n : ℝ) + 3) * (n + 5)) + C (2 * (n : ℝ) ^ 2 + 16 * n + 36) * X) *
          P (n + 2) +
        C ((2 * (n : ℝ) + 3) * (n + 5)) * X * P (n + 1) -
        C ((n : ℝ) * (n + 5)) * X ^ 2 * P n) (n : ℕ) :
    P n = row n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa only [row_zero] using h0
    | 1 => simpa only [row_one] using h1
    | 2 => simpa only [row_two] using h2
    | 3 => simpa only [row_three] using h3
    | n + 4 =>
      have hn : C (((n : ℝ) + 3) * (n + 8)) ≠ (0 : ℝ[X]) := by
        simpa only [C_ne_zero] using (show ((n : ℝ) + 3) * (n + 8) ≠ 0 by positivity)
      apply mul_left_cancel₀ hn
      rw [hrec, row_recurrence, ih n (by lia), ih (n + 1) (by lia),
        ih (n + 2) (by lia), ih (n + 3) (by lia)]

end RealRooted.A093127
