/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A176331
import RealRooted.Applications.OEIS.A176331.Differential
import RealRooted.EulerOperator.QuadraticCertificate
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The native four-lag recurrence of the A176331 binomial model

We extract the coefficient of degree `n+4` from the checked differential
identity. This preserves the literal downstream `formulaModel_rec4` interface
from RealRooted issue #2238, without the auxiliary central-square recurrences.
-/

public noncomputable section

namespace RealRooted.Applications.OEIS.A176331

open Polynomial

/-- The binomial model satisfies the literal denominator-cleared native recurrence. -/
theorem polynomial_recurrence (n : ℕ) :
    (6 * (-4 - (n : ℝ[X]))) * polynomial (n + 4) =
      (-29 - 78 * X - X ^ 2) * (polynomial (n + 3)).derivative +
      (38 - 50 * X + 13 * X ^ 2 + 5 * X ^ 3) * (polynomial (n + 2)).derivative +
      (-9 + 14 * X + 13 * X ^ 2 - 4 * X ^ 3) * (polynomial (n + 1)).derivative +
      (2 * X - 2 * X ^ 3) * (polynomial n).derivative +
      ((83 + 30 * (n : ℝ[X])) + (-37 - 10 * (n : ℝ[X])) * X) * polynomial (n + 3) +
      ((58 + 33 * (n : ℝ[X])) + (56 + 10 * (n : ℝ[X])) * X +
        (8 + (n : ℝ[X])) * X ^ 2) * polynomial (n + 2) +
      ((-83 - 36 * (n : ℝ[X])) + 13 * X - 5 * X ^ 2 +
        (-2 - (n : ℝ[X])) * X ^ 3) * polynomial (n + 1) +
      ((16 + 7 * (n : ℝ[X])) - 4 * X - 2 * X ^ 2 +
        (2 + (n : ℝ[X])) * X ^ 3) * polynomial n := by
  have hode : differentialU * powerSeriesEuler generatingFunction +
      differentialW * PowerSeries.mapDerivation Polynomial.derivative' generatingFunction +
      differentialV * generatingFunction = differentialR := by
    rw [← powerSeriesEulerDerivation_apply]
    change differentialU * (PowerSeries.X * PowerSeries.derivative generatingFunction) +
      differentialW * PowerSeries.mapDerivation Polynomial.derivative' generatingFunction +
      differentialV * generatingFunction = differentialR
    linear_combination generatingFunction_differential
  have hR : PowerSeries.coeff (n + 4) differentialR = 0 := by
    simp [differentialR, neg_mul, add_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
      show n + 4 ≠ 2 by lia, show n + 4 ≠ 1 by lia]
  have h := congrArg (PowerSeries.coeff (n + 4)) hode
  rw [hR] at h
  simp only [differentialU, differentialV, differentialW,
    add_mul, sub_mul, neg_mul, mul_assoc, map_add, map_sub, map_neg,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by lia : 2 ≤ n + 4), ite_eq_left (by lia : 3 ≤ n + 4),
    ite_eq_left (by lia : 4 ≤ n + 4),
    show n + 4 - 2 = n + 2 by lia, show n + 4 - 3 = n + 1 by lia,
    show n + 4 - 4 = n by lia, coeff_powerSeriesEuler,
    PowerSeries.coeff_mapDerivation, Polynomial.derivative'_apply,
    coeff_generatingFunction] at h
  apply Polynomial.funext
  intro z
  have hz := congrArg (Polynomial.eval z) h
  simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_X, eval_pow, eval_ofNat,
    eval_natCast, eval_zero] at hz ⊢
  push_cast at hz
  linear_combination -hz

end RealRooted.Applications.OEIS.A176331
