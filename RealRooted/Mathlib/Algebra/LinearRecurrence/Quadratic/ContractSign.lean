/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Chebyshev.Trigonometric
import Mathlib.Tactic.Linarith

/-!
# Signs of an oscillatory recurrence with a contracting perturbation

Theorem 1 of the unpublished manuscript «A272471 — a short proof for every row»
(refereed version, December 2026) applies to arbitrary second-order real recurrences.
The perturbation coefficients may have either sign, and the oscillatory solution's
second initial value is unrestricted.
-/

public section

namespace LinearRecurrence

/-- An absolutely contracting quadratic recurrence stays in the closed interval
prescribed by its first two values. -/
theorem abs_le_of_quadratic_of_abs_add_le_one {u v A : ℝ} {S : ℕ → ℝ}
    (hS : (quadratic u v).IsSolution S) (huv : |u| + |v| ≤ 1)
    (h0 : |S 0| ≤ A) (h1 : |S 1| ≤ A) (k : ℕ) : |S k| ≤ A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more k hk hk1 =>
    rw [quadratic_isSolution_iff u v S |>.mp hS k]
    calc
      |u * S (k + 1) + v * S k| ≤ |u * S (k + 1)| + |v * S k| := abs_add_le _ _
      _ = |u| * |S (k + 1)| + |v| * |S k| := by rw [abs_mul, abs_mul]
      _ ≤ |u| * A + |v| * A := add_le_add
        (mul_le_mul_of_nonneg_left hk1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hk (abs_nonneg _))
      _ = (|u| + |v|) * A := by ring
      _ ≤ A := by nlinarith

/-- A strictly contracting quadratic recurrence lies strictly inside the initial
bound from its third term onward, including the case of zero recurrence coefficients. -/
theorem abs_lt_of_quadratic_of_abs_add_lt_one {u v A : ℝ} {S : ℕ → ℝ}
    (hS : (quadratic u v).IsSolution S) (huv : |u| + |v| < 1)
    (hA : 0 < A) (h0 : |S 0| ≤ A) (h1 : |S 1| ≤ A)
    {N : ℕ} (hN : 2 ≤ N) : |S N| < A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 2 k, quadratic_isSolution_iff u v S |>.mp hS k]
  calc
    |u * S (k + 1) + v * S k| ≤ |u * S (k + 1)| + |v * S k| := abs_add_le _ _
    _ = |u| * |S (k + 1)| + |v| * |S k| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * A + |v| * A := add_le_add
      (mul_le_mul_of_nonneg_left
        (abs_le_of_quadratic_of_abs_add_le_one hS huv.le h0 h1 _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left
        (abs_le_of_quadratic_of_abs_add_le_one hS huv.le h0 h1 _) (abs_nonneg _))
    _ = (|u| + |v|) * A := by ring
    _ < A := by nlinarith

/-- At an interior multiple-of-pi node, a normalized quadratic recurrence has
value `(-1)^j` times its first value; its second value is arbitrary. -/
theorem eq_neg_one_pow_mul_of_quadratic_cos {θ : ℝ} {D : ℕ → ℝ}
    (hD : (quadratic (2 * Real.cos θ) (-1)).IsSolution D)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) {N j : ℕ}
    (hnode : (N : ℝ) * θ = j * Real.pi) : D N = (-1 : ℝ) ^ j * D 0 := by
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have heq := isSolution_mul_sin_eq_cos hD N
  rw [hnode, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, add_zero] at heq
  exact mul_right_cancel₀ hsin (by simpa only [mul_comm (D 0)] using heq)

/-- Theorem 1: a normalized oscillatory quadratic solution plus an arbitrary
absolutely contracting quadratic solution has its expected strict sign at every
interior multiple-of-pi node of index at least two. -/
theorem sign_add_pos_of_quadratic_cos_of_contract
    {θ u v : ℝ} {D S : ℕ → ℝ}
    (hD : (quadratic (2 * Real.cos θ) (-1)).IsSolution D)
    (hS : (quadratic u v).IsSolution S)
    (hA : 0 < D 0) (h0 : |S 0| ≤ D 0) (h1 : |S 1| ≤ D 0)
    (huv : |u| + |v| < 1) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {N j : ℕ} (hN : 2 ≤ N) (hnode : (N : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (D N + S N) := by
  have hbound := abs_lt_of_quadratic_of_abs_add_lt_one hS huv hA h0 h1 hN
  have hval := eq_neg_one_pow_mul_of_quadratic_cos hD hθ0 hθπ hnode
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsmall : |(-1 : ℝ) ^ j * S N| < D 0 := by
    simpa only [abs_mul, abs_neg_one_pow, one_mul] using hbound
  rw [hval, mul_add, ← mul_assoc, hsq, one_mul]
  linarith [(abs_lt.mp hsmall).1]

/-- Integer-node form of Theorem 1, with exactly the integer indexing in the manuscript. -/
theorem sign_add_pos_of_quadratic_cos_of_contract_int
    {θ u v : ℝ} {D S : ℕ → ℝ}
    (hD : (quadratic (2 * Real.cos θ) (-1)).IsSolution D)
    (hS : (quadratic u v).IsSolution S)
    (hA : 0 < D 0) (h0 : |S 0| ≤ D 0) (h1 : |S 1| ≤ D 0)
    (huv : |u| + |v| < 1) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {N : ℕ} {j : ℤ} (hN : 2 ≤ N) (hnode : (N : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (D N + S N) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by lia)
  have hjR : (0 : ℝ) < j := by nlinarith [mul_pos hNR hθ0, Real.pi_pos]
  have hj : 0 ≤ j := by exact_mod_cast hjR.le
  have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  rw [← hjn] at hnode ⊢
  simp only [Int.cast_natCast, zpow_natCast] at hnode ⊢
  exact sign_add_pos_of_quadratic_cos_of_contract hD hS hA h0 h1 huv hθ0 hθπ hN hnode

end LinearRecurrence
