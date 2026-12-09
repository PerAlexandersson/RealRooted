/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.EulerOperator.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import RealRooted.Mathlib.RingTheory.PowerSeries.MapDerivation
import RealRooted.PowerSeries.CubicAlgebraicDifferential
import RealRooted.TuranHurwitz.CoefficientDerivation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Differential certificates for quadratic branches

First-order certificates combine time and coefficient derivations. The
square-numerator certificate works over a domain with an arbitrary shift,
so both constructions stay directly in the power-series ring.
-/

@[expose] public noncomputable section

namespace RealRooted

/-- The Euler operator as a derivation over the coefficient ring. -/
def powerSeriesEulerDerivation {R : Type*} [CommRing R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  (PowerSeries.X (R := R)) • (PowerSeries.derivative (R := R))

/-- The derivation form of the Euler operator has the same underlying function. -/
theorem powerSeriesEulerDerivation_apply {R : Type*} [CommRing R] (f : PowerSeries R) :
    powerSeriesEulerDerivation f = powerSeriesEuler f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_powerSeriesEuler]
  change PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- The Euler derivation annihilates coefficient constants. -/
@[simp] theorem powerSeriesEulerDerivation_C {R : Type*} [CommRing R] (r : R) :
    powerSeriesEulerDerivation (PowerSeries.C r) = 0 := by
  change PowerSeries.X * PowerSeries.derivative (PowerSeries.C r) = 0
  rw [PowerSeries.derivative_C, mul_zero]

/-- The Euler derivation annihilates numerals. -/
theorem powerSeriesEulerDerivation_ofNat {R : Type*} [CommRing R]
    (n : ℕ) [Nat.AtLeastTwo n] :
    powerSeriesEulerDerivation (ofNat(n) : PowerSeries R) = 0 :=
  powerSeriesEulerDerivation.map_natCast n

/-- The series variable is an eigenvector of the Euler derivation. -/
@[simp] theorem powerSeriesEulerDerivation_X {R : Type*} [CommRing R] :
    powerSeriesEulerDerivation (PowerSeries.X : PowerSeries R) = PowerSeries.X := by
  change (PowerSeries.X : PowerSeries R) * PowerSeries.derivative PowerSeries.X = _
  rw [PowerSeries.derivative_X, mul_one]

/-- Powers of the series variable are eigenvectors of the Euler derivation. -/
theorem powerSeriesEulerDerivation_X_pow {R : Type*} [CommRing R] (k : ℕ) :
    powerSeriesEulerDerivation ((PowerSeries.X : PowerSeries R) ^ k) =
      (k : PowerSeries R) * PowerSeries.X ^ k := by
  apply PowerSeries.ext
  intro n
  rw [powerSeriesEulerDerivation_apply, coeff_powerSeriesEuler,
    PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow]
  by_cases h : n = k
  · subst n
    rw [ite_eq_left rfl]
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-- The two partial derivatives of a power-series quadratic satisfy a differential
certificate whenever its derivative in the algebraic variable has unit constant term. -/
theorem powerSeries_quadratic_differential_eq_of_certificate
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (dx : Derivation R A A) (a c f u v w r : PowerSeries A)
    (hq : a * f ^ 2 - c * f + 1 = 0)
    (ha : -u * PowerSeries.derivative a - w * PowerSeries.mapDerivation dx a +
      2 * a * v = a * r * c)
    (hc : u * PowerSeries.derivative c + w * PowerSeries.mapDerivation dx c -
      v * c - 2 * a * r = -r * c ^ 2)
    (hf : IsUnit (PowerSeries.constantCoeff (2 * a * f - c))) :
    u * PowerSeries.derivative f + w * PowerSeries.mapDerivation dx f + v * f = r := by
  let : Algebra A (PowerSeries A) := MvPowerSeries.instAlgebra
  exact Derivation.quadratic_derivative_eq_of_certificate
    (R := A) (S := R) (A := PowerSeries A) PowerSeries.derivative
    (TuranHurwitz.coefficientDerivation dx) a c f u v w r hq ha hc
    (PowerSeries.isUnit_iff_constantCoeff.mpr hf)

/-- A square numerator satisfies a second-order certificate with an arbitrary
shift. Neither a square-root division nor a fraction field is needed. -/
theorem secondOrder_derivationShift_eq_zero_of_square
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsDomain A] [CharZero A]
    (D : Derivation R A A) (c : R) {s delta K V W B : A}
    (hsq : s * s = delta)
    (hV : 2 * V = (2 * algebraMap R A c - 2) * delta + D delta)
    (hB : B = 2 * delta * (fun f ↦ D f - algebraMap R A c * f) K + K * D delta)
    (hhom : D B - B + 2 * W * K = 0) :
    delta * (((fun f ↦ D f - algebraMap R A c * f))^[2]) (K * s) +
      V * (fun f ↦ D f - algebraMap R A c * f) (K * s) + W * (K * s) = 0 := by
  let Q := (fun f ↦ D f - algebraMap R A c * f) (K * s)
  have hDs : 2 * s * D s = D delta := by
    have h := congrArg D hsq
    simp only [D.leibniz, smul_eq_mul] at h
    linear_combination h
  have hQ : 2 * s * Q = B := by
    rw [hB]
    dsimp only [Q]
    simp only [D.leibniz, smul_eq_mul]
    rw [← hDs, ← hsq]
    ring
  have hDQ : 2 * s * D Q + 2 * Q * D s = D B := by
    have h := congrArg D hQ
    have hD2 : D (2 : A) = 0 := D.map_natCast 2
    simp only [D.leibniz, smul_eq_mul, hD2, mul_zero, add_zero] at h
    linear_combination h
  have hhom' : 2 * s * D Q + 2 * Q * D s - 2 * s * Q + 2 * W * K = 0 := by
    rw [hDQ, hQ]
    exact hhom
  change delta * (fun f ↦ D f - algebraMap R A c * f) Q + V * Q + W * (K * s) = 0
  have htwo : 2 * (delta * (D Q - algebraMap R A c * Q) +
      V * Q + W * (K * s)) = 0 := by
    linear_combination s * hhom' + Q * hV - Q * hDs - 2 * (D Q - Q) * hsq
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- A square-numerator certificate for a quotient over a domain, with an
arbitrary eigenvalue for its denominator. -/
theorem secondOrder_differential_eq_of_square_numerator_shift
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsDomain A] [CharZero A]
    (D : Derivation R A A) (c : R) {F H K M s delta V W B q : A}
    (hM0 : M ≠ 0) (hM : D M = algebraMap R A c * M) (hF : M * F = H - K * s)
    (hsq : s * s = delta)
    (hV : 2 * V = (2 * algebraMap R A c - 2) * delta + D delta)
    (hB : B = 2 * delta * (fun f ↦ D f - algebraMap R A c * f) K + K * D delta)
    (hH : delta * (((fun f ↦ D f - algebraMap R A c * f))^[2]) H +
      V * (fun f ↦ D f - algebraMap R A c * f) H + W * H + q * M = 0)
    (hhom : D B - B + 2 * W * K = 0) :
    delta * (D^[2]) F + V * D F + W * F = -q := by
  have hs := secondOrder_derivationShift_eq_zero_of_square D c hsq hV hB hhom
  have hD1 := congrArg D hF
  have hD2 := congrArg D hD1
  have hc : D (algebraMap R A c) = 0 := D.map_algebraMap c
  simp only [D.leibniz, D.map_sub, smul_eq_mul, hM] at hD1
  simp only [D.leibniz, D.map_add, D.map_sub, smul_eq_mul, hM, hc,
    mul_zero, add_zero] at hD2
  apply mul_left_cancel₀ hM0
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hH hs ⊢
  simp only [D.map_sub, D.map_add, D.leibniz, smul_eq_mul, hc, mul_zero, add_zero] at hH hs
  linear_combination hH - hs + delta * hD2 +
    (V - 2 * algebraMap R A c * delta) * hD1 +
    (algebraMap R A c ^ 2 * delta - algebraMap R A c * V + W) * hF

end RealRooted
