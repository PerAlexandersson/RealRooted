/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.ContractSign
import Mathlib.Tactic

/-!
# Contracting recurrences on arithmetic subsequences

Lemma 1 of the unpublished refereed manuscript «A275442 · SHORT-ROUTE-FOUND»
(December 2026) extends the quadratic contraction sign theorem to any positive gap.
-/

public section

namespace LinearRecurrence

/-- A quadratic recurrence contracts on each residue class modulo any nonzero gap. -/
theorem abs_lt_of_gap_recurrence_of_contract {S : ℕ → ℝ} {s : ℕ} {u v A : ℝ}
    (hs : s ≠ 0) (hS : ∀ k, S (k + 2 * s) = u * S (k + s) + v * S k)
    (huv : |u| + |v| < 1) (hA : 0 < A) (hseed : ∀ i < 2 * s, |S i| ≤ A)
    {N : ℕ} (hN : 2 * s ≤ N) : |S N| < A := by
  let E : ℕ → ℝ := fun k ↦ S (N % s + k * s)
  have hs0 : 0 < s := Nat.pos_of_ne_zero hs
  have hE : (quadratic u v).IsSolution E := by
    rw [quadratic_isSolution_iff]
    intro k
    convert hS (N % s + k * s) using 1 <;> dsimp [E] <;> congr 1 <;> ring
  have h0 : |E 0| ≤ A := by
    dsimp [E]
    simp only [zero_mul, add_zero]
    exact hseed _ (by have := Nat.mod_lt N hs0; lia)
  have h1 : |E 1| ≤ A := by
    dsimp [E]
    simp only [one_mul]
    exact hseed _ (by have := Nat.mod_lt N hs0; lia)
  have hdiv : 2 ≤ N / s := (Nat.le_div_iff_mul_le hs0).mpr hN
  have hbound := abs_lt_of_quadratic_of_abs_add_lt_one hE huv hA h0 h1 hdiv
  have hmod : N % s + N / s * s = N := by
    simpa only [Nat.mul_comm] using Nat.mod_add_div N s
  change |S (N % s + N / s * s)| < A at hbound
  rwa [hmod] at hbound

/-- A normalized oscillatory solution plus a perturbation contracting on residue
classes has the expected strict sign at every interior integer-pi node. -/
theorem sign_add_pos_of_quadratic_cos_of_gap_contract
    {θ u v : ℝ} {D S : ℕ → ℝ} {s : ℕ}
    (hD : (quadratic (2 * Real.cos θ) (-1)).IsSolution D)
    (hs : s ≠ 0) (hS : ∀ k, S (k + 2 * s) = u * S (k + s) + v * S k)
    (hA : 0 < D 0) (hseed : ∀ i < 2 * s, |S i| ≤ D 0)
    (huv : |u| + |v| < 1) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {N j : ℕ} (hN : 2 * s ≤ N) (hnode : (N : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (D N + S N) := by
  have hb := abs_lt_of_gap_recurrence_of_contract hs hS huv hA hseed hN
  rw [eq_neg_one_pow_mul_of_quadratic_cos hD hθ0 hθπ hnode]
  rcases neg_one_pow_eq_or ℝ j with h | h <;>
    simp only [h, one_mul, neg_mul] <;> linarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]

/-- Integer-node form of the arbitrary-gap contraction sign theorem. -/
theorem sign_add_pos_of_quadratic_cos_of_gap_contract_int
    {θ u v : ℝ} {D S : ℕ → ℝ} {s : ℕ}
    (hD : (quadratic (2 * Real.cos θ) (-1)).IsSolution D)
    (hs : s ≠ 0) (hS : ∀ k, S (k + 2 * s) = u * S (k + s) + v * S k)
    (hA : 0 < D 0) (hseed : ∀ i < 2 * s, |S i| ≤ D 0)
    (huv : |u| + |v| < 1) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {N : ℕ} {j : ℤ} (hN : 2 * s ≤ N) (hnode : (N : ℝ) * θ = j * Real.pi) :
    0 < (-1 : ℝ) ^ j * (D N + S N) := by
  have hs0 : 0 < s := Nat.pos_of_ne_zero hs
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by lia)
  have hjR : (0 : ℝ) < j := by nlinarith [mul_pos hNR hθ0, Real.pi_pos]
  have hj : 0 ≤ j := by exact_mod_cast hjR.le
  have hjn : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  rw [← hjn] at hnode ⊢
  simp only [Int.cast_natCast, zpow_natCast] at hnode ⊢
  exact sign_add_pos_of_quadratic_cos_of_gap_contract hD hs hS hA hseed huv hθ0 hθπ hN hnode

/-- Every second term of a quadratic solution satisfies another quadratic recurrence. -/
theorem quadratic_gap_two {p q : ℝ} {S : ℕ → ℝ}
    (hS : (quadratic p q).IsSolution S) (n : ℕ) :
    S (n + 4) = (p ^ 2 + 2 * q) * S (n + 2) - q ^ 2 * S n := by
  have h := quadratic_isSolution_iff p q S |>.mp hS
  have h2 := h n
  have h3 := h (n + 1)
  have h4 := h (n + 2)
  linear_combination h4 + p * h3 - q * h2

end LinearRecurrence
