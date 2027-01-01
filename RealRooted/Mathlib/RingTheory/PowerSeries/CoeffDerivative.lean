/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Coefficientwise derivative of power series over polynomial rings

For a power series `f = ∑ₙ pₙ(x) tⁿ` over `R[x]`, `PowerSeries.coeffDerivative f` is the power
series `∑ₙ pₙ'(x) tⁿ`, obtained by differentiating each coefficient with respect to `x`.  It is
a derivation of `PowerSeries R[X]` that commutes with the `t`-derivative
`PowerSeries.derivative` and kills every series with coefficients in the constants.
-/

public section

open Polynomial

namespace PowerSeries

variable {R : Type*} [CommSemiring R]

/-- Coefficientwise derivative in `x` of a power series in `t` over `R[x]`. -/
noncomputable def coeffDerivative (f : PowerSeries R[X]) : PowerSeries R[X] :=
  mk fun n => Polynomial.derivative (coeff n f)

/-- The `n`th coefficient of `coeffDerivative f` is the derivative of the `n`th coefficient. -/
@[simp]
theorem coeff_coeffDerivative (f : PowerSeries R[X]) (n : ℕ) :
    coeff n (coeffDerivative f) = Polynomial.derivative (coeff n f) :=
  coeff_mk _ _

theorem coeffDerivative_add (f g : PowerSeries R[X]) :
    coeffDerivative (f + g) = coeffDerivative f + coeffDerivative g := by
  refine PowerSeries.ext fun n => ?_
  simp

/-- The Leibniz rule for `coeffDerivative`. -/
theorem coeffDerivative_mul (f g : PowerSeries R[X]) :
    coeffDerivative (f * g) = coeffDerivative f * g + f * coeffDerivative g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDerivative, map_add, coeff_mul, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem coeffDerivative_C (p : R[X]) :
    coeffDerivative (PowerSeries.C p) = PowerSeries.C (Polynomial.derivative p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDerivative, coeff_C]
  split_ifs <;> simp

theorem coeffDerivative_X_pow (k : ℕ) :
    coeffDerivative (X ^ k : PowerSeries R[X]) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDerivative, coeff_X_pow, map_zero]
  split_ifs <;> simp

theorem coeffDerivative_X : coeffDerivative (X : PowerSeries R[X]) = 0 := by
  simpa using coeffDerivative_X_pow (R := R) 1

theorem coeffDerivative_pow (f : PowerSeries R[X]) (k : ℕ) :
    coeffDerivative (f ^ (k + 1)) =
      PowerSeries.C (Polynomial.C ((k : R) + 1)) * f ^ k * coeffDerivative f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeffDerivative_mul, ih]
    push_cast
    simp only [map_add, map_one]
    ring

/-- Series with coefficients in the constants are killed by `coeffDerivative`. -/
theorem coeffDerivative_map_C (A : PowerSeries R) :
    coeffDerivative (map (Polynomial.C : R →+* R[X]) A) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_map]

/-- Coefficientwise `x`-differentiation commutes with `t`-differentiation. -/
theorem coeffDerivative_derivative (f : PowerSeries R[X]) :
    coeffDerivative (PowerSeries.derivative f) = PowerSeries.derivative (coeffDerivative f) := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_derivative, Polynomial.derivative_mul]

theorem coeff_iterate_coeffDerivative (f : PowerSeries R[X]) (k n : ℕ) :
    coeff n (coeffDerivative^[k] f) = Polynomial.derivative^[k] (coeff n f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_coeffDerivative, ih]

section CommRing

variable {R : Type*} [CommRing R]

theorem coeffDerivative_sub (f g : PowerSeries R[X]) :
    coeffDerivative (f - g) = coeffDerivative f - coeffDerivative g := by
  refine PowerSeries.ext fun n => ?_
  simp

theorem coeffDerivative_neg (f : PowerSeries R[X]) :
    coeffDerivative (-f) = -coeffDerivative f := by
  refine PowerSeries.ext fun n => ?_
  simp

end CommRing

end PowerSeries
