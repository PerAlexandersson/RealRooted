/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! Differential equations imply the finite coefficient recurrence used in
the weighted Hessenberg determinant identity. -/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- Multiplication by the variable turns formal differentiation into
multiplication of coefficient number `n` by `n`. -/
theorem coeff_X_mul_derivative (f : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show X * derivative f = X ^ 1 * derivative f by rw [pow_one],
      coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

/-- A formal negative-power differential equation annihilates the
coefficient vector of its solution under the weighted derivative kernel.
The conclusion includes the final coefficient, so no subtraction or division
is needed. -/
theorem sum_coeff_eq_zero_of_negPower_ode
    (κ : R) (H q : PowerSeries R)
    (hode : H * derivative q + C κ * derivative H * q = 0)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2),
      ((j : R) + κ * (n + 1 - j : ℕ)) * coeff (n + 1 - j) H * coeff j q = 0 := by
  have hc := congrArg (coeff (n + 1))
    (show X * derivative q * H + C κ * (q * (X * derivative H)) = 0 by linear_combination X * hode)
  rw [map_add, coeff_C_mul, coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [coeff_X_mul_derivative, map_zero] at hc
  rw [← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The normalized formal negative-power equation yields the usual finite
coefficient recurrence. This works over every commutative coefficient ring. -/
theorem coeff_recurrence_of_negPower_ode
    (κ : R) (H q : PowerSeries R) (hH : coeff 0 H = 1)
    (hode : H * derivative q + C κ * derivative H * q = 0)
    (n : ℕ) :
    (n + 1 : R) * coeff (n + 1) q =
      -∑ j ∈ Finset.range (n + 1),
        ((j : R) + κ * (n + 1 - j : ℕ)) *
          coeff (n + 1 - j) H * coeff j q := by
  have hsum := sum_coeff_eq_zero_of_negPower_ode κ H q hode n
  rw [show n + 2 = (n + 1) + 1 by lia, Finset.sum_range_succ] at hsum
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, hH, mul_one,
    Nat.cast_add, Nat.cast_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

end PowerSeries
