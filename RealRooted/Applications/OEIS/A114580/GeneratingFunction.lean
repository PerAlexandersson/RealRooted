/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import RealRooted.PowerSeries.CubicLaurentLogarithm
import RealRooted.EulerOperator.QuadraticCertificate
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
  have hf : IsUnit (constantCoeff
      (2 * quadraticLeading * generatingFunction - quadraticLinear)) := by
    simp [quadraticLeading, quadraticLinear]
  refine powerSeries_quadratic_differential_eq_of_certificate Polynomial.derivative'
    quadraticLeading quadraticLinear generatingFunction
    (X * differentialU) differentialV differentialW differentialR
    generatingFunction_quadratic ?_ ?_ hf <;>
    simp only [quadraticLeading, quadraticLinear, Derivation.leibniz,
      map_sub, map_add, Derivation.map_one_eq_zero, derivative_X, derivative_C,
      derivative_pow, mapDerivation_mul, mapDerivation_sub, mapDerivation_add,
      mapDerivation_one, mapDerivation_X, mapDerivation_C, mapDerivation_X_pow,
      Polynomial.derivative'_apply, Polynomial.derivative_X, smul_eq_mul] <;>
    simp only [differentialU, differentialV, differentialW, differentialR,
      map_add, map_sub, map_mul, map_ofNat, map_pow, map_one, map_zero] <;> ring

end RealRooted.A114580
