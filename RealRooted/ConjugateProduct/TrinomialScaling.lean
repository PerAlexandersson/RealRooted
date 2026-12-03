/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.UnitTrinomial
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit scaling for the dominance trinomial

We formalize the normalization used by `dominance/trinomial.rs` in Polytool:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372069995.
For `D = -(-1)^(d*m) B` and `d*u + (d-m)*v = 1`, the scale is exactly
`σ = C^u D^v`, with integer powers. This gives both required powers of `σ`
and the polynomial identity, without choosing an unspecified complex root.
-/

public section

namespace Polynomial

/-- The integer-power scale associated to a Bézout identity has the prescribed powers. -/
theorem trinomial_scale_powers {d k : ℕ} {c D : ℂ} (hd : d ≠ 0) (hc : c ≠ 0)
    (hD : D ^ d = c ^ k) {u v : ℤ} (huv : (d : ℤ) * u + (k : ℤ) * v = 1) :
    let σ := c ^ u * D ^ v
    σ ≠ 0 ∧ σ ^ d = c ∧ σ ^ k = D := by
  have hD0 : D ≠ 0 := by
    intro h
    exact pow_ne_zero k hc (by simpa [h, hd] using hD.symm)
  have hd : (c ^ u * D ^ v) ^ d = c := by
    rw [mul_pow, ← zpow_natCast (c ^ u) d, zpow_comm, zpow_natCast,
      ← zpow_natCast (D ^ v) d, zpow_comm, zpow_natCast, hD,
      ← zpow_natCast c d, ← zpow_mul, ← zpow_natCast c k, ← zpow_mul,
      ← zpow_add₀ hc, huv, zpow_one]
  have hk : (c ^ u * D ^ v) ^ k = D := by
    rw [mul_pow, ← zpow_natCast (c ^ u) k, zpow_comm, zpow_natCast, ← hD,
      ← zpow_natCast (D ^ v) k, zpow_comm, zpow_natCast,
      ← zpow_natCast D d, ← zpow_mul, ← zpow_natCast D k, ← zpow_mul,
      ← zpow_add₀ hD0, huv, zpow_one]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hD0), hd, hk⟩

/-- The coefficient equation in the certificate is exactly the compatibility
condition for the two prescribed powers of the scale. -/
theorem trinomial_coefficient_power {d m : ℕ} {b c : ℂ}
    (hbc : b ^ d = (-1 : ℂ) ^ (d * (m + 1)) * c ^ (d - m)) :
    (-(-1 : ℂ) ^ (d * m) * b) ^ d = c ^ (d - m) := by
  have hs : (-(-1 : ℂ) ^ (d * m)) ^ d * (-1 : ℂ) ^ (d * (m + 1)) = 1 := by
    rw [neg_pow, Nat.mul_add, Nat.mul_one, pow_add]
    have hp : ((-1 : ℂ) ^ (d * m)) ^ d = (((-1 : ℂ) ^ d) ^ d) ^ m := by
      rw [pow_mul, pow_right_comm]
    rw [hp, pow_mul]
    rcases neg_one_pow_eq_or ℂ d with hd | hd
    · simp [hd]
    · simp only [hd]
      have hm : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
        rw [← pow_add, ← mul_two, mul_comm m 2, pow_mul]
        simp
      calc
        -1 * (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * -1) =
            (-1 : ℂ) ^ m * (-1 : ℂ) ^ m := by ring
        _ = 1 := hm
  rw [mul_pow, hbc, ← mul_assoc, hs, one_mul]

/-- Scaling by the two prescribed powers gives precisely the code's reference
polynomial, with leading and constant coefficients one. -/
theorem trinomial_comp_scale {d m : ℕ} (hmd : m ≤ d) {b c σ : ℂ}
    (hd : σ ^ d = c) (hk : σ ^ (d - m) = -(-1 : ℂ) ^ (d * m) * b) :
    (trinomial 0 m d c b 1).comp (C σ * X) =
      C c * trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1 := by
  have hs : (-1 : ℂ) ^ (d * m) * (-1 : ℂ) ^ (d * m) = 1 := by
    rcases neg_one_pow_eq_or ℂ (d * m) with h | h <;> simp [h]
  have he : c = -(-1 : ℂ) ^ (d * m) * b * σ ^ m := by
    rw [← hd, ← hk, ← pow_add, Nat.sub_add_cancel hmd]
  have hb : b * σ ^ m = -(-1 : ℂ) ^ (d * m) * c := by
    calc
      b * σ ^ m = ((-1 : ℂ) ^ (d * m) * (-1 : ℂ) ^ (d * m)) * (b * σ ^ m) := by
        rw [hs, one_mul]
      _ = -(-1 : ℂ) ^ (d * m) * c := by rw [he]; ring
  simp only [trinomial_def, add_comp, mul_comp, C_comp, pow_comp, X_comp,
    pow_zero, mul_one, C_1, one_mul, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, hd, hb]
  simp only [map_neg, map_mul]
  ring

/-- The normalization as a scalar evaluation identity in the code's monomial order. -/
theorem trinomial_eval_scale {d m : ℕ} (hmd : m ≤ d) {b c σ : ℂ}
    (hd : σ ^ d = c) (hk : σ ^ (d - m) = -(-1 : ℂ) ^ (d * m) * b) (s : ℂ) :
    (σ * s) ^ d + b * (σ * s) ^ m + c =
      c * (s ^ d - (-1 : ℂ) ^ (d * m) * s ^ m + 1) := by
  have he := congrArg (eval s) (trinomial_comp_scale hmd hd hk)
  simpa only [eval_comp, trinomial_def, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, pow_zero, mul_one, one_mul, neg_mul, sub_eq_add_neg, add_comm,
    add_left_comm, add_assoc] using he

/-- The complete explicit normalization of a specialized certificate. The scale
uses exactly the integer Bézout coefficients stored by the Rust certificate. -/
theorem trinomial_certificate_scale {d m : ℕ} (hd : d ≠ 0) (hmd : m ≤ d)
    {b c : ℂ} (hc : c ≠ 0)
    (hbc : b ^ d = (-1 : ℂ) ^ (d * (m + 1)) * c ^ (d - m))
    {u v : ℤ} (huv : (d : ℤ) * u + ((d - m : ℕ) : ℤ) * v = 1) :
    let σ := c ^ u * (-(-1 : ℂ) ^ (d * m) * b) ^ v
    σ ≠ 0 ∧ σ ^ d = c ∧ σ ^ (d - m) = -(-1 : ℂ) ^ (d * m) * b ∧
      (trinomial 0 m d c b 1).comp (C σ * X) =
        C c * trinomial 0 m d 1 (-(-1 : ℂ) ^ (d * m)) 1 := by
  obtain ⟨hσ, hσd, hσk⟩ := trinomial_scale_powers hd hc (trinomial_coefficient_power hbc) huv
  exact ⟨hσ, hσd, hσk, trinomial_comp_scale hmd hσd hσk⟩

end Polynomial
