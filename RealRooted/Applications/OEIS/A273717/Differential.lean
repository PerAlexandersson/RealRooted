/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import RealRooted.Applications.OEIS.A273717.CubicLaurent
public import RealRooted.Mathlib.RingTheory.PowerSeries.MapDerivation
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.EulerOperator.QuadraticCertificate
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.Tactic

/-!
# The quadratic differential certificate for A273717

The Catalan branch of `xt³F²-(1-2t-xt²)F+1=0` satisfies the native
first-order differential equation in RealRooted issue #2235, equation (3).
-/

@[expose] public noncomputable section

namespace RealRooted.A273717

open PowerSeries

local notation "F" => generatingFunction (Polynomial.X : Polynomial ℝ)
local notation "A" => quadraticLeading (Polynomial.X : Polynomial ℝ)
local notation "H" => quadraticLinear (Polynomial.X : Polynomial ℝ)

/-- The multiplier of the Euler time derivative. -/
def differentialU : PowerSeries (Polynomial ℝ) :=
  1 - 8 * X + C (12 - 5 * Polynomial.X) * X ^ 2

/-- The multiplier of the generating function. -/
def differentialV : PowerSeries (Polynomial ℝ) :=
  3 - 8 * X + C (12 - 5 * Polynomial.X) * X ^ 2

/-- The multiplier of the parameter derivative. -/
def differentialW : PowerSeries (Polynomial ℝ) :=
  C (14 * Polynomial.X) * X + C (8 * Polynomial.X ^ 2 - 12 * Polynomial.X) * X ^ 2

/-- The Catalan branch satisfies the differential identity of issue #2235. -/
theorem generatingFunction_differential :
    X * differentialU * derivative F +
      differentialW * mapDerivation Polynomial.derivative' F +
      differentialV * F = 3 := by
  have htwo : mapDerivation (Polynomial.derivative' (R := ℝ))
      (2 : PowerSeries (Polynomial ℝ)) = 0 :=
    (TuranHurwitz.coefficientDerivation (Polynomial.derivative' (R := ℝ))).map_natCast 2
  have hdtwo : derivative (2 : PowerSeries (Polynomial ℝ)) = 0 := by
    change derivative (C (2 : Polynomial ℝ)) = 0
    exact derivative_C
  have hf : IsUnit (constantCoeff (2 * A * F - H)) := by
    simp [quadraticLeading, quadraticLinear]
  refine powerSeries_quadratic_differential_eq_of_certificate Polynomial.derivative'
    A H F (X * differentialU) differentialV differentialW 3
    (generatingFunction_quadratic (Polynomial.X : Polynomial ℝ)) ?_ ?_ hf <;>
    simp only [quadraticLeading, quadraticLinear, htwo, hdtwo, Derivation.leibniz,
      map_sub, Derivation.map_one_eq_zero, derivative_X, derivative_C, derivative_pow,
      mapDerivation_mul, mapDerivation_sub, mapDerivation_one, mapDerivation_X,
      mapDerivation_C, mapDerivation_X_pow, Polynomial.derivative'_apply,
      Polynomial.derivative_X, smul_eq_mul] <;>
    simp only [differentialU, differentialV, differentialW,
      map_sub, map_mul, map_ofNat, map_pow, map_one] <;> ring

end RealRooted.A273717
