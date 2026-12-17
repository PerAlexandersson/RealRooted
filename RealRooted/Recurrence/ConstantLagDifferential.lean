module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Differential identities of recurrences with constant coefficients

Let `P (n + k + 1) = ∑ j ≤ k, A j * P (n + j)`, where the polynomials `A j` do not depend on `n`.
An identity `(n + σ) P (n + 1) = (n S + K) P n + D (P n)'` holds for all `n` if it holds for
`n ≤ k` and the coefficients satisfy `k + 1` identities, obtained by differentiating the recurrence.

Ported from `RowConstantLagEndpoint` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs), where a tactic proves the induction step
for each recurrence.
-/

public section

open Polynomial Finset

namespace RealRooted

/-- A first-order differential identity propagates along a recurrence with coefficients that do not
depend on the index. -/
theorem differential_identity_of_constant_recurrence {k : ℕ} {A P : ℕ → ℝ[X]} {S K D : ℝ[X]}
    {σ : ℝ} (hrec : ∀ n, P (n + (k + 1)) = ∑ j ∈ range (k + 1), A j * P (n + j))
    (hfirst : A k * A 0 = C ((k : ℝ) + 1) * S * A 0 + D * derivative (A 0))
    (hnext : ∀ j < k, C ((k : ℝ) + 1 - j) * A j + A k * A (j + 1) =
      C ((k : ℝ) - j) * S * A (j + 1) + D * derivative (A (j + 1)))
    (hseed : ∀ j < k + 1, C ((j : ℝ) + σ) * P (j + 1) =
      (C (j : ℝ) * S + K) * P j + D * derivative (P j)) (n : ℕ) :
    C ((n : ℝ) + σ) * P (n + 1) = (C (n : ℝ) * S + K) * P n + D * derivative (P n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n < k + 1
  · exact hseed n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hn)
  have hshift : P (m + (k + 1) + 1) = ∑ j ∈ range (k + 1), A j * P (m + j + 1) := by
    rw [show m + (k + 1) + 1 = m + 1 + (k + 1) by lia, hrec]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show m + 1 + j = m + j + 1 by lia]
  have hprevious : ∑ j ∈ range (k + 1), A j * (C ((m : ℝ) + j + σ) * P (m + j + 1)) =
      ∑ j ∈ range (k + 1), A j * ((C ((m : ℝ) + j) * S + K) * P (m + j) +
        D * derivative (P (m + j))) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have h := ih (m + j) (by have := mem_range.mp hj; lia)
    push_cast at h
    rw [h]
  have hderivative : derivative (P (m + (k + 1))) =
      ∑ j ∈ range (k + 1), (derivative (A j) * P (m + j) + A j * derivative (P (m + j))) := by
    rw [hrec, derivative_sum]
    exact sum_congr rfl fun j _ ↦ derivative_mul
  have hkey : ∑ j ∈ range (k + 1), C ((k : ℝ) + 1 - j) * A j * P (m + j + 1) =
      ∑ j ∈ range (k + 1),
        (C ((k : ℝ) + 1 - j) * S * A j + D * derivative (A j)) * P (m + j) := by
    have hlast : C ((k : ℝ) + 1 - k) * A k * P (m + k + 1) =
        ∑ j ∈ range (k + 1), A k * A j * P (m + j) := by
      rw [show m + k + 1 = m + (k + 1) by lia, hrec, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [show (k : ℝ) + 1 - k = 1 by ring, map_one]
      ring
    rw [sum_range_succ, hlast, sum_range_succ' _ k, sum_range_succ' _ k, ← add_assoc,
      ← sum_add_distrib]
    refine congr_arg₂ _ (sum_congr rfl fun j hj ↦ ?_) ?_
    · have h := hnext j (mem_range.mp hj)
      have hcast : (k : ℝ) + 1 - ((j + 1 : ℕ) : ℝ) = k - j := by push_cast; ring
      rw [hcast, show m + (j + 1) = m + j + 1 by lia]
      linear_combination P (m + j + 1) * h
    · simp only [Nat.cast_zero, sub_zero]
      rw [hfirst]
  have hleft : C (((m + (k + 1) : ℕ) : ℝ) + σ) * P (m + (k + 1) + 1) =
      ∑ j ∈ range (k + 1), A j * (C ((m : ℝ) + j + σ) * P (m + j + 1)) +
        ∑ j ∈ range (k + 1), C ((k : ℝ) + 1 - j) * A j * P (m + j + 1) := by
    rw [hshift, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    simp only [map_add, map_sub]
    ring
  rw [hleft, hprevious, hkey, hderivative, hrec, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast
  simp only [map_add, map_sub]
  ring

end RealRooted
