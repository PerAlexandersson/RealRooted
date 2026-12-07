/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.CubicLaurentLogarithm
public import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# The corrected quadratic generating function for A093127

We construct both normalized algebraic branches and prove their relation with
the essential constant correction `+x`. This is equations (1), (3), and (6) of
RealRooted issue #2242. Division by `t²` is expressed by a cleared identity,
so the equation makes sense directly in `ℝ[x][[t]]`, including at `x = 0`.
-/

@[expose] public noncomputable section

namespace RealRooted.A093127

open PowerSeries

/-- The normalized linear coefficient of the row quadratic. -/
def quadraticLinear : PowerSeries (Polynomial ℝ) :=
  1 - X - 2 * C Polynomial.X * X ^ 2 - C Polynomial.X * X ^ 3 +
    C Polynomial.X ^ 2 * X ^ 4

/-- The selected algebraic generating function of the rows. -/
def generatingFunction : PowerSeries (Polynomial ℝ) :=
  quadraticCatalan quadraticLinear (C Polynomial.X * X ^ 4) 1

/-- The auxiliary branch `S = 1+tS+xt²(S-1)S`. -/
def auxiliarySeries : PowerSeries (Polynomial ℝ) :=
  quadraticCatalan (1 - X + C Polynomial.X * X ^ 2) (C Polynomial.X * X ^ 2) 1

/-- The row generating function satisfies the normalized quadratic. -/
theorem generatingFunction_quadratic :
    C Polynomial.X * X ^ 4 * generatingFunction ^ 2 -
      quadraticLinear * generatingFunction + 1 = 0 :=
  quadraticCatalan_eq _ _ _ (by simp [quadraticLinear]) (by simp)

/-- The auxiliary series satisfies the Lagrange-type quadratic. -/
theorem auxiliarySeries_eq :
    auxiliarySeries = 1 + X * auxiliarySeries +
      C Polynomial.X * X ^ 2 * (auxiliarySeries - 1) * auxiliarySeries := by
  have h := quadraticCatalan_eq (1 - X + C Polynomial.X * X ^ 2)
    (C Polynomial.X * X ^ 2) 1 (R := Polynomial ℝ) (by simp) (by simp)
  change C Polynomial.X * X ^ 2 * auxiliarySeries ^ 2 -
    (1 - X + C Polynomial.X * X ^ 2) * auxiliarySeries + 1 = 0 at h
  linear_combination -h

/-- The auxiliary quadratic uniquely determines the branch. -/
theorem eq_auxiliarySeries {S : PowerSeries (Polynomial ℝ)}
    (hS : S = 1 + X * S + C Polynomial.X * X ^ 2 * (S - 1) * S) :
    S = auxiliarySeries := by
  apply eq_of_quadratic_eq_zero (1 - X + C Polynomial.X * X ^ 2)
    (C Polynomial.X * X ^ 2) 1 S auxiliarySeries (by simp) (by simp)
  · linear_combination -hS
  · have h := auxiliarySeries_eq
    linear_combination -h

/-- The row quadratic uniquely determines its power-series branch. -/
theorem eq_generatingFunction {F : PowerSeries (Polynomial ℝ)}
    (hF : C Polynomial.X * X ^ 4 * F ^ 2 - quadraticLinear * F + 1 = 0) :
    F = generatingFunction :=
  eq_of_quadratic_eq_zero _ _ _ _ _ (by simp [quadraticLinear]) (by simp)
    hF generatingFunction_quadratic

/-- The cleared generating-function identity, with the essential correction `+x`. -/
theorem X_sq_mul_generatingFunction :
    X ^ 2 * generatingFunction =
      (1 - C Polynomial.X * X ^ 2) * auxiliarySeries - 1 - X + C Polynomial.X * X ^ 2 := by
  let K : PowerSeries (Polynomial ℝ) := 1 - C Polynomial.X * X ^ 2
  let B := X ^ 2 * generatingFunction + 1 + X - C Polynomial.X * X ^ 2
  let S := B * K.invOfUnit 1
  have hK0 : constantCoeff K = 1 := by simp [K]
  have hK : IsUnit K := isUnit_iff_constantCoeff.mpr (hK0 ▸ isUnit_one)
  have hKS : K * S = B := by
    change K * (B * K.invOfUnit 1) = B
    rw [mul_left_comm, mul_invOfUnit K 1 hK0, mul_one]
  have hSq : C Polynomial.X * X ^ 2 * S ^ 2 -
      (1 - X + C Polynomial.X * X ^ 2) * S + 1 = 0 := by
    apply (hK.pow 2).mul_left_cancel
    rw [mul_zero]
    calc
      K ^ 2 * (C Polynomial.X * X ^ 2 * S ^ 2 -
          (1 - X + C Polynomial.X * X ^ 2) * S + 1) =
          C Polynomial.X * X ^ 2 * B ^ 2 -
            (1 - X + C Polynomial.X * X ^ 2) * B * K + K ^ 2 := by
        rw [← hKS]
        ring
      _ = X ^ 2 * (C Polynomial.X * X ^ 4 * generatingFunction ^ 2 -
          quadraticLinear * generatingFunction + 1) := by
        dsimp only [B, K, quadraticLinear]
        ring
      _ = 0 := by rw [generatingFunction_quadratic, mul_zero]
  have hS : S = auxiliarySeries :=
    eq_of_quadratic_eq_zero _ _ _ _ _ (by simp) (by simp) hSq (by
      have h := auxiliarySeries_eq
      linear_combination -h)
  rw [hS] at hKS
  dsimp only [K, B] at hKS
  linear_combination -hKS

/-- The coefficient rows of the normalized algebraic generating function. -/
def row (n : ℕ) : Polynomial ℝ := coeff n generatingFunction

/-- The series coefficients are the canonical rows. -/
theorem coeff_generatingFunction (n : ℕ) : coeff n generatingFunction = row n := rfl

/-- The constant row is one; this is the exceptional corrected coefficient. -/
@[simp] theorem row_zero : row 0 = 1 := by
  have h : -constantCoeff generatingFunction + 1 = 0 := by
    simpa [quadraticLinear] using congrArg constantCoeff generatingFunction_quadratic
  rw [row, coeff_zero_eq_constantCoeff_apply]
  linear_combination -h

/-- At every positive index, the corrected identity gives the auxiliary coefficient difference. -/
theorem row_eq_auxiliarySeries {n : ℕ} (hn : n ≠ 0) :
    row n = coeff (n + 2) auxiliarySeries - Polynomial.X * coeff n auxiliarySeries := by
  have h := congrArg (coeff (n + 2)) X_sq_mul_generatingFunction
  simp only [sub_mul, one_mul, map_add, map_sub, coeff_X_pow_mul',
    ite_eq_left (by lia : 2 ≤ n + 2), Nat.add_sub_cancel,
    coeff_C_mul, mul_assoc, coeff_one, ite_eq_right (by lia : n + 2 ≠ 0),
    coeff_X, ite_eq_right (by lia : n + 2 ≠ 1), coeff_X_pow,
    ite_eq_right (by lia : n + 2 ≠ 2), mul_zero, sub_zero, add_zero] at h
  exact h

end RealRooted.A093127
