/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A093127.GeneratingFunction
public import RealRooted.EulerOperator.QuadraticCertificate
public import RealRooted.Mathlib.RingTheory.PowerSeries.Sqrt
import Mathlib.Tactic

/-!
# The second-order Euler equation for A093127

We verify the discriminant and the two polynomial certificates of issue #2242,
then apply the domain-valued square-numerator theorem. All identities hold
inside `ℝ[x][[t]]`; no localization or exception at `x = 0` is involved.
-/

@[expose] public noncomputable section

namespace RealRooted.A093127

open PowerSeries

/-- The discriminant after removing the square factor `(1-xt²)²`. -/
def discriminant : PowerSeries (Polynomial ℝ) :=
  1 - 2 * X + C (1 - 2 * Polynomial.X) * X ^ 2 -
    2 * C Polynomial.X * X ^ 3 + C Polynomial.X ^ 2 * X ^ 4

/-- The square factor of the quadratic discriminant. -/
def squareFactor : PowerSeries (Polynomial ℝ) := 1 - C Polynomial.X * X ^ 2

/-- The eigenvector denominator of the square-root expression. -/
def numeratorDenominator : PowerSeries (Polynomial ℝ) := 2 * C Polynomial.X * X ^ 4

/-- The first-order multiplier `3Δ + θΔ/2`, written integrally. -/
def differentialV : PowerSeries (Polynomial ℝ) :=
  3 - 7 * X + C (4 - 8 * Polynomial.X) * X ^ 2 -
    9 * C Polynomial.X * X ^ 3 + 5 * C Polynomial.X ^ 2 * X ^ 4

/-- The zeroth-order multiplier in the Euler equation. -/
def differentialW : PowerSeries (Polynomial ℝ) :=
  -4 + C (3 - 12 * Polynomial.X) * X ^ 2 - 4 * C Polynomial.X * X ^ 3

/-- The auxiliary polynomial certificate for the square-root numerator. -/
def squareCertificate : PowerSeries (Polynomial ℝ) :=
  2 * discriminant * (powerSeriesEulerDerivation squareFactor - 4 * squareFactor) +
    squareFactor * powerSeriesEulerDerivation discriminant

/-- The factorization of the discriminant of the row quadratic. -/
theorem quadraticLinear_sq_sub :
    quadraticLinear ^ 2 - 4 * C Polynomial.X * X ^ 4 = squareFactor ^ 2 * discriminant := by
  simp only [quadraticLinear, squareFactor, discriminant, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- The quadratic branch selects the normalized square root of the discriminant. -/
theorem numeratorDenominator_mul_generatingFunction :
    numeratorDenominator * generatingFunction =
      quadraticLinear - squareFactor * sqrt discriminant := by
  have hd : constantCoeff discriminant = 1 := by simp [discriminant]
  have hk : constantCoeff squareFactor = 1 := by simp [squareFactor]
  have hsq : (quadraticLinear - numeratorDenominator * generatingFunction) ^ 2 =
      squareFactor ^ 2 * discriminant := by
    rw [← quadraticLinear_sq_sub]
    dsimp only [numeratorDenominator]
    linear_combination (4 * C Polynomial.X * X ^ 4) * generatingFunction_quadratic
  have h := eq_sqrt_of_sq_eq (by simp [hk, hd])
    (by simp [quadraticLinear, numeratorDenominator]) hsq
  rw [sqrt_mul (by simp [hk]) hd, sqrt_sq_of_constantCoeff hk] at h
  linear_combination -h

/-- The integral form of `2V = 6Δ + θΔ`. -/
theorem two_mul_differentialV :
    2 * differentialV = 6 * discriminant + powerSeriesEulerDerivation discriminant := by
  simp only [differentialV, discriminant, map_add, map_sub,
    ← map_pow (PowerSeries.C (R := Polynomial ℝ)), Derivation.leibniz,
    smul_eq_mul, powerSeriesEulerDerivation_C, powerSeriesEulerDerivation_X_pow,
    powerSeriesEulerDerivation_X,
    powerSeriesEulerDerivation_ofNat, Derivation.map_one_eq_zero, mul_zero, add_zero]
  simp only [map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The rational numerator satisfies the inhomogeneous polynomial certificate. -/
theorem quadraticLinear_differential :
    discriminant * ((fun f ↦ powerSeriesEulerDerivation f - 4 * f)^[2]) quadraticLinear +
      differentialV * (powerSeriesEulerDerivation quadraticLinear - 4 * quadraticLinear) +
      differentialW * quadraticLinear + 4 * numeratorDenominator = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    quadraticLinear, discriminant, differentialV, differentialW, numeratorDenominator,
    map_add, map_sub, map_zero, Derivation.map_natCast,
    ← map_pow (PowerSeries.C (R := Polynomial ℝ)), Derivation.leibniz, smul_eq_mul,
    powerSeriesEulerDerivation_C,
    powerSeriesEulerDerivation_X_pow, powerSeriesEulerDerivation_X,
    powerSeriesEulerDerivation_ofNat, Derivation.map_one_eq_zero,
    mul_zero, add_zero]
  simp only [map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The square-root numerator satisfies its homogeneous polynomial certificate. -/
theorem squareCertificate_differential :
    powerSeriesEulerDerivation squareCertificate - squareCertificate +
      2 * differentialW * squareFactor = 0 := by
  simp only [squareCertificate, squareFactor, discriminant, differentialW,
    map_add, map_sub, map_zero, Derivation.map_natCast,
    ← map_pow (PowerSeries.C (R := Polynomial ℝ)), Derivation.leibniz, smul_eq_mul,
    powerSeriesEulerDerivation_C,
    powerSeriesEulerDerivation_X_pow, powerSeriesEulerDerivation_X,
    powerSeriesEulerDerivation_ofNat, Derivation.map_one_eq_zero,
    mul_zero, add_zero]
  simp only [map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The second-order Euler equation of the normalized A093127 generating function. -/
theorem generatingFunction_differential :
    discriminant * (powerSeriesEuler^[2]) generatingFunction +
      differentialV * powerSeriesEuler generatingFunction + differentialW * generatingFunction =
        -4 := by
  let : Algebra (Polynomial ℝ) (PowerSeries (Polynomial ℝ)) := MvPowerSeries.instAlgebra
  let : CharZero (PowerSeries (Polynomial ℝ)) := ⟨fun m n h ↦ by
    have he := congrArg constantCoeff h
    simp only [map_natCast] at he
    exact Nat.cast_injective he⟩
  have hd : constantCoeff discriminant = 1 := by simp [discriminant]
  have hx : (C Polynomial.X : PowerSeries (Polynomial ℝ)) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    simp only [constantCoeff_C, map_zero] at he
    exact Polynomial.X_ne_zero he
  have htwo : (2 : PowerSeries (Polynomial ℝ)) ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    norm_num only [map_ofNat, map_zero] at he
  have hM : numeratorDenominator ≠ 0 := by
    change (2 : PowerSeries (Polynomial ℝ)) * C Polynomial.X * X ^ 4 ≠ 0
    exact mul_ne_zero (mul_ne_zero htwo hx) (pow_ne_zero _ X_ne_zero)
  have h := secondOrder_differential_eq_of_square_numerator_shift
    (R := Polynomial ℝ) (A := PowerSeries (Polynomial ℝ))
    powerSeriesEulerDerivation (4 : Polynomial ℝ)
    (F := generatingFunction) (H := quadraticLinear) (K := squareFactor)
    (M := numeratorDenominator) (s := sqrt discriminant) (delta := discriminant)
    (V := differentialV) (W := differentialW) (B := squareCertificate) (q := 4) hM
    (show powerSeriesEulerDerivation numeratorDenominator =
        algebraMap (Polynomial ℝ) (PowerSeries (Polynomial ℝ)) 4 * numeratorDenominator by
      simp only [numeratorDenominator, Derivation.leibniz, smul_eq_mul,
        powerSeriesEulerDerivation_ofNat, powerSeriesEulerDerivation_C,
        powerSeriesEulerDerivation_X_pow,
        mul_zero, add_zero, map_ofNat]
      ring)
    numeratorDenominator_mul_generatingFunction
    (show sqrt discriminant * sqrt discriminant = discriminant by rw [← sq, sqrt_sq hd])
    (by
      have he : (2 * (4 : PowerSeries (Polynomial ℝ)) - 2) = 6 := by ring
      simpa only [map_ofNat, he] using two_mul_differentialV)
    (show squareCertificate = _ by simp only [squareCertificate, map_ofNat])
    (by simpa only [map_ofNat] using quadraticLinear_differential)
    squareCertificate_differential
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    powerSeriesEulerDerivation_apply] using h

end RealRooted.A093127
