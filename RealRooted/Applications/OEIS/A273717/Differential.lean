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
import RealRooted.PowerSeries.CubicAlgebraicDifferential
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
      (2 : PowerSeries (Polynomial ℝ)) = 0 := by
    rw [show (2 : PowerSeries (Polynomial ℝ)) = 1 + 1 by ring,
      mapDerivation_add, mapDerivation_one, add_zero]
  have hdtwo : derivative (2 : PowerSeries (Polynomial ℝ)) = 0 := by
    rw [show (2 : PowerSeries (Polynomial ℝ)) = 1 + 1 by ring,
      map_add, derivative_one, add_zero]
  have ht := congrArg (derivative (R := Polynomial ℝ))
    (generatingFunction_quadratic (Polynomial.X : Polynomial ℝ))
  have hx := congrArg (mapDerivation (Polynomial.derivative' (R := ℝ)))
    (generatingFunction_quadratic (Polynomial.X : Polynomial ℝ))
  have ht' : derivative A * F ^ 2 +
      2 * A * F * derivative F -
      derivative H * F -
      H * derivative F = 0 := by
    simp only [map_add, map_sub, Derivation.leibniz, derivative_pow, smul_eq_mul,
      derivative_one, map_zero, add_zero] at ht
    linear_combination ht
  have hx' : mapDerivation Polynomial.derivative' A * F ^ 2 +
      2 * A * F *
        mapDerivation Polynomial.derivative' F -
      mapDerivation Polynomial.derivative' H * F -
      H * mapDerivation Polynomial.derivative' F = 0 := by
    rw [mapDerivation_add, mapDerivation_sub, mapDerivation_mul,
      show F ^ 2 = F * F by ring,
      mapDerivation_mul, mapDerivation_mul, mapDerivation_one] at hx
    have hz : mapDerivation (Polynomial.derivative' (R := ℝ))
        (0 : PowerSeries (Polynomial ℝ)) = 0 := by ext n; simp
    rw [hz] at hx
    linear_combination hx
  apply Derivation.quadratic_linear_identity A H F
    (derivative A) (derivative H) (derivative F)
    (mapDerivation Polynomial.derivative' A)
    (mapDerivation Polynomial.derivative' H)
    (mapDerivation Polynomial.derivative' F)
    (X * differentialU) differentialV differentialW 3
    (generatingFunction_quadratic (Polynomial.X : Polynomial ℝ)) ht' hx'
  · simp only [quadraticLeading, Derivation.leibniz,
      derivative_X, derivative_C, derivative_pow, mapDerivation_mul,
      mapDerivation_C, mapDerivation_X_pow, Polynomial.derivative'_apply,
      Polynomial.derivative_X, smul_eq_mul]
    simp only [differentialU, differentialV, differentialW, quadraticLinear,
      map_sub, map_mul, map_ofNat, map_pow, map_one]
    ring
  · simp only [quadraticLinear, htwo, hdtwo, Derivation.leibniz,
      Derivation.map_sub, Derivation.map_one_eq_zero,
      derivative_X, derivative_C, derivative_pow, mapDerivation_mul,
      mapDerivation_sub, mapDerivation_one, mapDerivation_X,
      mapDerivation_C, mapDerivation_X_pow, Polynomial.derivative'_apply,
      Polynomial.derivative_X,
      smul_eq_mul]
    simp only [differentialU, differentialV, differentialW, quadraticLeading,
      map_sub, map_mul, map_ofNat, map_pow, map_one]
    ring
  · apply isUnit_iff_constantCoeff.mpr
    have he : constantCoeff
        (2 * A * F - H) = -1 := by
      simp [quadraticLeading, quadraticLinear]
    rw [he]
    exact isUnit_one.neg

end RealRooted.A273717
