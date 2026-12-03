/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic denominator identities and coefficient recurrences

These coefficient identities are shared by the contracting-cofactor proofs for
A272471 and the A275442 numerator interval. They hold over every commutative ring.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- A series with a quadratic denominator and linear numerator has the corresponding
second-order coefficient recurrence. -/
theorem coeff_isSolution_of_quadratic_mul_eq_linear {F : PowerSeries R} {a b α β : R}
    (hF : (1 + C a * X + C b * X ^ 2) * F = C α + C β * X) :
    (LinearRecurrence.quadratic (-a) (-b)).IsSolution (fun n ↦ coeff n F) := by
  rw [LinearRecurrence.quadratic_isSolution_iff]
  intro n
  have h := congrArg (coeff (n + 2)) hF
  simp [add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul] at h
  linear_combination h

/-- The constant and linear coefficients are determined by the numerator. -/
theorem coeff_zero_one_of_quadratic_mul_eq_linear {F : PowerSeries R} {a b α β : R}
    (hF : (1 + C a * X + C b * X ^ 2) * F = C α + C β * X) :
    coeff 0 F = α ∧ coeff 1 F = β - a * α := by
  have h0 : constantCoeff F = α := by
    simpa using congrArg constantCoeff hF
  have h1 : coeff 1 F + a * α = β := by
    simpa [add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul, h0] using
      congrArg (coeff 1) hF
  exact ⟨by simpa only [coeff_zero_eq_constantCoeff_apply] using h0, by linear_combination h1⟩

end PowerSeries
