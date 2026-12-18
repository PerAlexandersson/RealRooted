module

import RealRooted.Favard.Affine.Basic
import RealRooted.ScalarNormalization
import RealRooted.SequenceClosure
public import RealRooted.Basic.ProperPosition

/-!
# Scalar-normalized affine Favard recurrences

This module owns affine Favard theorem APIs whose displayed recurrences have a
nonzero scalar constant-polynomial denominator.
-/

public section

open Polynomial

namespace RealRooted

/-- Positive-slope parameterized affine Favard wrapper with a scalar left
denominator in the displayed recurrence. -/
theorem favardInterlacing_affine_param_coeff_den
    {P : Nat → ℝ[X]} {s α β d : Nat → ℝ}
    (hs : ∀ n : Nat, 0 < s n)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (hP0 : P 0 = 1)
    (hP1 : P 1 = C (s 0) * X - C (α 0))
    (hden : ∀ n : Nat, d n ≠ 0)
    (hraw : ∀ n : Nat,
      C (d n) * P (n + 2) =
        C (d n) *
          ((C (s (n + 1)) * X - C (α (n + 1))) * P (n + 1) -
            C (β (n + 1)) * P n)) :
    ∀ n : Nat, StrictInterl (P n) (P (n + 1)) :=
  favardInterlacing_affine_param_coeff hs hβ hP0 hP1 <|
    fun n => eq_of_C_mul_eq_C_mul (hden n) (hraw n)

/-- Consecutive interlacing for the raw-affine scalar-denominator Favard
wrapper. -/
theorem interlaces_of_favard_affine_param_coeff_den_raw
    {P : Nat → ℝ[X]} {s α β d araw braw craw : Nat → ℝ}
    (hs : ∀ n : Nat, 0 < s n)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (hP0 : P 0 = 1)
    (hP1 : P 1 = C (s 0) * X - C (α 0))
    (hden : ∀ n : Nat, d n ≠ 0)
    (hs_coeff : ∀ n : Nat, (d n)⁻¹ * araw n = s (n + 1))
    (hα_coeff : ∀ n : Nat, -((d n)⁻¹ * braw n) = α (n + 1))
    (hβ_coeff : ∀ n : Nat, -((d n)⁻¹ * craw n) = β (n + 1))
    (hraw : ∀ n : Nat,
      C (d n) * P (n + 2) =
        (C (araw n) * X + C (braw n)) * P (n + 1) + C (craw n) * P n) :
    ∀ n : Nat, Interlaces (P n) (P (n + 1)) :=
  interlaces_of_favard_affine_param_coeff hs hβ hP0 hP1 <| by
    intro n
    rw [← hs_coeff n, ← hα_coeff n, ← hβ_coeff n, eq_C_inv_mul_of_C_mul_eq (hden n) (hraw n)]
    simp [C_mul, C_neg, sub_eq_add_neg]
    ring

end RealRooted
