/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import RealRooted.PowerSeries.CubicLaurentLogarithm
import RealRooted.PowerSeries.CubicAlgebraicDifferential
public import RealRooted.Mathlib.RingTheory.PowerSeries.MapDerivation
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# The quadratic generating function and differential identity for A114580

The coefficients and certificate are those of RealRooted issue #2231,
equations (4)--(6), with the signs fixed in the referee report for the
unpublished short proof of A114580.
-/

@[expose] public section

namespace RealRooted.A114580

open PowerSeries

/-- The coefficient of the square in the generating-function equation. -/
noncomputable def quadraticLeading : PowerSeries (Polynomial ℝ) :=
  X ^ 2 * (1 - X + C Polynomial.X * X)

/-- The normalized linear coefficient in the generating-function equation. -/
noncomputable def quadraticLinear : PowerSeries (Polynomial ℝ) :=
  1 - X + C (1 - Polynomial.X) * X ^ 2

/-- The Catalan branch of the A114580 quadratic equation. -/
noncomputable def generatingFunction : PowerSeries (Polynomial ℝ) :=
  quadraticCatalan quadraticLinear quadraticLeading 1

/-- The selected branch satisfies the quadratic equation of issue #2231. -/
theorem generatingFunction_quadratic :
    quadraticLeading * generatingFunction ^ 2 - quadraticLinear * generatingFunction + 1 = 0 :=
  quadraticCatalan_eq _ _ _ (by simp [quadraticLinear]) (by simp [quadraticLeading])

/-- The multiplier of the time derivative in the A114580 certificate, after division by `t`. -/
noncomputable def differentialU : PowerSeries (Polynomial ℝ) :=
  5 - C (10 + 3 * Polynomial.X) * X - C (18 * Polynomial.X) * X ^ 2 +
    C (5 - 4 * Polynomial.X - Polynomial.X ^ 2) * X ^ 3

/-- The multiplier of the series in the A114580 certificate. -/
noncomputable def differentialV : PowerSeries (Polynomial ℝ) :=
  10 - C (20 + Polynomial.X) * X + C (10 - 16 * Polynomial.X) * X ^ 2 +
    C (5 - 4 * Polynomial.X - Polynomial.X ^ 2) * X ^ 3

/-- The multiplier of the parameter derivative in the A114580 certificate. -/
noncomputable def differentialW : PowerSeries (Polynomial ℝ) :=
  C (10 * Polynomial.X + 8 * Polynomial.X ^ 2) * X -
    C (30 * Polynomial.X * (1 - Polynomial.X)) * X ^ 2

/-- The inhomogeneous polynomial recording the initial equations. -/
noncomputable def differentialR : PowerSeries (Polynomial ℝ) :=
  10 - C (5 + Polynomial.X) * X

/-- The algebraic generating function satisfies the differential equation of issue #2231. -/
theorem generatingFunction_differential :
    X * differentialU * derivative generatingFunction +
      differentialW * mapDerivation Polynomial.derivative' generatingFunction +
      differentialV * generatingFunction = differentialR := by
  have ht := congrArg (derivative (R := Polynomial ℝ)) generatingFunction_quadratic
  have hx := congrArg (mapDerivation (Polynomial.derivative' (R := ℝ)))
    generatingFunction_quadratic
  have ht' : derivative quadraticLeading * generatingFunction ^ 2 +
      2 * quadraticLeading * generatingFunction * derivative generatingFunction -
      derivative quadraticLinear * generatingFunction -
      quadraticLinear * derivative generatingFunction = 0 := by
    simp only [map_add, map_sub, Derivation.leibniz, derivative_pow, smul_eq_mul,
      derivative_one, map_zero, add_zero] at ht
    linear_combination ht
  have hx' : mapDerivation Polynomial.derivative' quadraticLeading * generatingFunction ^ 2 +
      2 * quadraticLeading * generatingFunction *
        mapDerivation Polynomial.derivative' generatingFunction -
      mapDerivation Polynomial.derivative' quadraticLinear * generatingFunction -
      quadraticLinear * mapDerivation Polynomial.derivative' generatingFunction = 0 := by
    rw [mapDerivation_add, mapDerivation_sub, mapDerivation_mul,
      show generatingFunction ^ 2 = generatingFunction * generatingFunction by ring,
      mapDerivation_mul, mapDerivation_mul, mapDerivation_one] at hx
    have hz : mapDerivation (Polynomial.derivative' (R := ℝ))
        (0 : PowerSeries (Polynomial ℝ)) = 0 := by ext n; simp
    rw [hz] at hx
    linear_combination hx
  apply Derivation.quadratic_linear_identity quadraticLeading quadraticLinear generatingFunction
    (derivative quadraticLeading) (derivative quadraticLinear) (derivative generatingFunction)
    (mapDerivation Polynomial.derivative' quadraticLeading)
    (mapDerivation Polynomial.derivative' quadraticLinear)
    (mapDerivation Polynomial.derivative' generatingFunction)
    (X * differentialU) differentialV differentialW differentialR
    generatingFunction_quadratic ht' hx'
  · simp only [quadraticLeading, Derivation.leibniz,
      Derivation.map_sub, Derivation.map_add, Derivation.map_one_eq_zero,
      derivative_X, derivative_C, derivative_pow, mapDerivation_mul,
      mapDerivation_sub, mapDerivation_add, mapDerivation_one, mapDerivation_X,
      mapDerivation_C, mapDerivation_X_pow, Polynomial.derivative'_apply,
      Polynomial.derivative_X, smul_eq_mul]
    simp only [differentialU, differentialV, differentialW, differentialR, quadraticLinear,
      map_add, map_sub, map_mul, map_ofNat, map_pow, map_one]
    ring
  · simp only [quadraticLinear, Derivation.leibniz,
      Derivation.map_sub, Derivation.map_add, Derivation.map_one_eq_zero,
      derivative_X, derivative_C, derivative_pow, mapDerivation_mul,
      mapDerivation_sub, mapDerivation_add, mapDerivation_one, mapDerivation_X,
      mapDerivation_C, mapDerivation_X_pow, Polynomial.derivative'_apply,
      Polynomial.derivative_X,
      smul_eq_mul]
    simp only [differentialU, differentialV, differentialW, differentialR, quadraticLeading,
      map_add, map_sub, map_mul, map_ofNat, map_pow, map_one, map_zero]
    ring
  · apply isUnit_iff_constantCoeff.mpr
    have he : constantCoeff
        (2 * quadraticLeading * generatingFunction - quadraticLinear) = -1 := by
      simp [quadraticLeading, quadraticLinear]
    rw [he]
    exact isUnit_one.neg

end RealRooted.A114580
