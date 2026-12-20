/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A176331.GeneratingFunction
public import RealRooted.Mathlib.RingTheory.PowerSeries.MapDerivation
import RealRooted.EulerOperator.QuadraticCertificate
import RealRooted.TuranHurwitz.CoefficientDerivation
public import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic

/-!
# The four-lag differential certificate for A176331

We apply the general nonsingular-quadratic certificate to the generating
function of the literal binomial model. The multipliers are the table in
RealRooted issue #2238, and the inhomogeneous term has degree two.
-/

@[expose] public noncomputable section

namespace RealRooted.Applications.OEIS.A176331

open PowerSeries

/-- The multiplier of the Euler time derivative. -/
def differentialU : PowerSeries (Polynomial ℝ) :=
  6 + C (30 - 10 * Polynomial.X) * X +
    C (33 + 10 * Polynomial.X + Polynomial.X ^ 2) * X ^ 2 +
    C (-36 - Polynomial.X ^ 3) * X ^ 3 + C (7 + Polynomial.X ^ 3) * X ^ 4

/-- The multiplier of the generating function. -/
def differentialV : PowerSeries (Polynomial ℝ) :=
  C (-7 - 7 * Polynomial.X) * X +
    C (-8 + 36 * Polynomial.X + 6 * Polynomial.X ^ 2) * X ^ 2 +
    C (-47 + 13 * Polynomial.X - 5 * Polynomial.X ^ 2 - Polynomial.X ^ 3) * X ^ 3 +
    C (16 - 4 * Polynomial.X - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) * X ^ 4

/-- The multiplier of the parameter derivative. -/
def differentialW : PowerSeries (Polynomial ℝ) :=
  C (-29 - 78 * Polynomial.X - Polynomial.X ^ 2) * X +
    C (38 - 50 * Polynomial.X + 13 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3) * X ^ 2 +
    C (-9 + 14 * Polynomial.X + 13 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3) * X ^ 3 +
    C (2 * Polynomial.X - 2 * Polynomial.X ^ 3) * X ^ 4

/-- The inhomogeneous term recording the first three coefficient equations. -/
def differentialR : PowerSeries (Polynomial ℝ) :=
  -(1 + C Polynomial.X) * X - 2 * X ^ 2

/-- The generating function of the binomial model solves the native differential equation. -/
theorem generatingFunction_differential :
    X * differentialU * derivative generatingFunction +
      differentialW * mapDerivation Polynomial.derivative' generatingFunction +
      differentialV * generatingFunction = differentialR := by
  let a := -denominator * discriminant
  let c := -discriminant
  have hq : a * generatingFunction ^ 2 - c * generatingFunction + 1 = 0 := by
    dsimp only [a, c]; linear_combination -generatingFunction_quadratic
  let dx := TuranHurwitz.coefficientDerivation (Polynomial.derivative' (R := ℝ))
  have hneg : ∀ f, mapDerivation (Polynomial.derivative' (R := ℝ)) (-f) =
      -mapDerivation _ f := dx.map_neg
  have htwo : mapDerivation (Polynomial.derivative' (R := ℝ)) 2 = 0 := dx.map_natCast 2
  have hdtwo : derivative (2 : PowerSeries (Polynomial ℝ)) = 0 := derivative_C (r := 2)
  have hf : IsUnit (constantCoeff (2 * a * generatingFunction - c)) := by
    have hF : constantCoeff generatingFunction = 1 := by
      simp [← coeff_zero_eq_constantCoeff_apply, coeff_generatingFunction, polynomial, coefficient]
    rw [show constantCoeff (2 * a * generatingFunction - c) = Polynomial.C (-3) by
      norm_num [a, c, denominator, discriminant, hF, map_ofNat]]
    exact (isUnit_iff_ne_zero.mpr (by norm_num)).map _
  refine powerSeries_quadratic_differential_eq_of_certificate Polynomial.derivative'
    a c generatingFunction (X * differentialU) differentialV differentialW differentialR
    hq ?_ ?_ hf <;>
    simp only [a, c, denominator, discriminant, differentialU, differentialV, differentialW,
      differentialR, pow_two, hneg, htwo, hdtwo, Derivation.leibniz, map_neg, map_sub, map_add,
      Derivation.map_one_eq_zero, derivative_X, derivative_C, mapDerivation_mul, map_mul,
      mapDerivation_sub, mapDerivation_add, mapDerivation_one, mapDerivation_X, map_ofNat,
      mapDerivation_C, Polynomial.derivative'_apply, Polynomial.derivative_X, smul_eq_mul,
      map_pow, map_one] <;> ring

end RealRooted.Applications.OEIS.A176331
