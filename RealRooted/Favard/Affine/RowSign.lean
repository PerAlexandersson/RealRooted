module

import RealRooted.Favard.Affine.Basic
import RealRooted.ScalarNormalization
import RealRooted.SequenceClosure
public import RealRooted.Basic.ProperPosition

/-!
# Row-sign normalized affine Favard recurrences

This module owns the affine Favard APIs transported through
`Q n = (-1)^n P n`, including their scalar-denominator variants.
-/

public section

open Polynomial

namespace RealRooted

/-- Positive-slope parameterized affine Favard wrapper after row-sign
normalization.  This packages
`P_{n+2}=-(s_{n+1}X-α_{n+1})P_{n+1}-β_{n+1}P_n`, with positive slopes and
positive lags, by applying Favard to `Q_n=(-1)^n P_n`. -/
theorem favardInterlacing_affine_param_coeff_rowSign
    {P : Nat → ℝ[X]} {s α β : Nat → ℝ}
    (hs : ∀ n : Nat, 0 < s n)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (hP0 : P 0 = 1)
    (hP1 : P 1 = -(C (s 0) * X - C (α 0)))
    (hstep : ∀ n : Nat,
      P (n + 2) =
        -(C (s (n + 1)) * X - C (α (n + 1))) * P (n + 1) -
          C (β (n + 1)) * P n) :
    ∀ n : Nat, StrictInterl (P n) (P (n + 1)) := by
  let Q : Nat → ℝ[X] := fun n => C ((-1 : ℝ) ^ n) * P n
  have hQP (m : Nat) : C ((-1 : ℝ) ^ m) * Q m = P m := by
    simp only [Q, ← mul_assoc, ← C_mul, ← mul_pow]
    simp
  have hQstep (n : Nat) :
      Q (n + 2) = (C (s (n + 1)) * X - C (α (n + 1))) * Q (n + 1) -
        C (β (n + 1)) * Q n := by
    simp only [Q, hstep n, pow_succ, C_mul, C_neg, C_1]
    ring
  intro n
  have h := ((favardInterlacing_affine_param_coeff hs hβ (by simp [Q, hP0])
    (by simp [Q, hP1]) hQstep n).C_mul_left (a := (-1 : ℝ) ^ n) (by simp)).C_mul_right
    (a := (-1 : ℝ) ^ (n + 1)) (by simp)
  rwa [hQP, hQP] at h

/-- Positive-slope affine Favard wrapper after row-sign normalization.  This
packages the Chebyshev-like shape
`P_{n+2}=-(sX-α)P_{n+1}-βP_n`, with `s > 0` and `β > 0`, by applying Favard
to `Q_n=(-1)^n P_n`. -/
theorem favardInterlacing_affine_const_coeff_rowSign
    {P : Nat → ℝ[X]} {s α β : ℝ}
    (hs : 0 < s)
    (hβ : 0 < β)
    (hP0 : P 0 = 1)
    (hP1 : P 1 = -(C s * X - C α))
    (hstep : ∀ n : Nat,
      P (n + 2) = -(C s * X - C α) * P (n + 1) - C β * P n) :
    ∀ n : Nat, StrictInterl (P n) (P (n + 1)) :=
  favardInterlacing_affine_param_coeff_rowSign (s := fun _ => s) (α := fun _ => α)
    (β := fun _ => β) (fun _ => hs) (fun _ => hβ) hP0 hP1 hstep

/-- Real-rootedness consequence of parameterized row-sign affine Favard. -/
theorem isRealRooted_of_favard_affine_param_coeff_rowSign
    {P : Nat → ℝ[X]} {s α β : Nat → ℝ}
    (hs : ∀ n : Nat, 0 < s n)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (hP0 : P 0 = 1)
    (hP1 : P 1 = -(C (s 0) * X - C (α 0)))
    (hstep : ∀ n : Nat,
      P (n + 2) =
        -(C (s (n + 1)) * X - C (α (n + 1))) * P (n + 1) -
          C (β (n + 1)) * P n) :
    ∀ n : Nat, P n ≠ 0 ∧ (P n).Splits :=
  isRealRooted_of_strictInterl_chain_from_step <|
    favardInterlacing_affine_param_coeff_rowSign hs hβ hP0 hP1 hstep

/-- Row-sign parameterized affine Favard wrapper with a scalar left
denominator in the displayed recurrence. -/
theorem favardInterlacing_affine_param_coeff_rowSign_den
    {P : Nat → ℝ[X]} {s α β d : Nat → ℝ}
    (hs : ∀ n : Nat, 0 < s n)
    (hβ : ∀ n : Nat, 0 < β (n + 1))
    (hP0 : P 0 = 1)
    (hP1 : P 1 = -(C (s 0) * X - C (α 0)))
    (hden : ∀ n : Nat, d n ≠ 0)
    (hraw : ∀ n : Nat,
      C (d n) * P (n + 2) =
        C (d n) *
          (-(C (s (n + 1)) * X - C (α (n + 1))) * P (n + 1) -
            C (β (n + 1)) * P n)) :
    ∀ n : Nat, StrictInterl (P n) (P (n + 1)) :=
  favardInterlacing_affine_param_coeff_rowSign hs hβ hP0 hP1 <|
    fun n => eq_of_C_mul_eq_C_mul (hden n) (hraw n)

end RealRooted
