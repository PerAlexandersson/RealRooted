/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.CombinatorialExamples.ZigzagEulerian.WordRecurrence
import RealRooted.CenteredEulerian.Riccati
public import Mathlib.Tactic
public import RealRooted.CombinatorialExamples.ZigzagEulerian.GeneratingSeries
public import RealRooted.CenteredEulerian.Basis

/-!
# Odd evaluations of the centered zig-zag polynomials

Appendix A.1. The first-maximum recurrence gives a Möbius recurrence for the
word generating series; the reusable Riccati uniqueness theorem identifies it
with the centered Eulerian series.
-/

@[expose] public section

open PowerSeries
open RealRooted.CenteredEulerian

noncomputable section
namespace RealRooted.ZigzagEulerian

/-- `F_k(2s) = ∑ 2ⁿ Ω_n(k) sⁿ`. -/
noncomputable def weakUpDownWordSeries (k : ℕ) : ℝ⟦X⟧ :=
  mk (fun n => (2 : ℝ) ^ n * weakUpDownWordCount n k)

/-- The empty alphabet contributes only the constant term to the word series. -/
lemma weakUpDownWordSeries_zero : weakUpDownWordSeries 0 = 1 := by
  ext n
  rw [weakUpDownWordSeries, coeff_mk, coeff_one]
  rcases n with _ | n
  · simp [weakUpDownWordCount_zero]
  · rw [weakUpDownWordCount_zero_alphabet _ (by lia)]; simp

/-- The first-maximum recurrence yields the Möbius relation for the word series. -/
lemma weakUpDownWordSeries_step (k : ℕ) :
    weakUpDownWordSeries (k + 1) *
        (1 - 2 * X ^ 2 - X * weakUpDownWordSeries k) =
      weakUpDownWordSeries k + X := by
  ext n
  have hA := congrArg (Nat.cast : ℕ → ℝ) (weakUpDownWordCount_recurrence n k)
  push_cast at hA
  have e1 : weakUpDownWordSeries (k + 1) * (1 - 2 * X ^ 2 - X * weakUpDownWordSeries k) =
      weakUpDownWordSeries (k + 1) - C (2 : ℝ) * (X ^ 2 * weakUpDownWordSeries (k + 1)) -
        X * (weakUpDownWordSeries k * weakUpDownWordSeries (k + 1)) := by
    rw [map_ofNat]; ring
  rw [e1, map_sub, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul', coeff_X,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [weakUpDownWordSeries, coeff_mk]
  rcases n with _ | n
  · simp [weakUpDownWordCount_zero]
  · simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, show 1 ≤ n + 1 by lia, ite_true] at hA ⊢
    have hconv : ∑ p ∈ Finset.range (n + 1), (2 : ℝ) ^ p * weakUpDownWordCount p k *
        (2 ^ (n - p) * weakUpDownWordCount (n - p) (k + 1)) = 2 ^ n * ∑ p ∈ Finset.range (n + 1),
        (weakUpDownWordCount p k : ℝ) * weakUpDownWordCount (n - p) (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← pow_mul_pow_sub (2 : ℝ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]
      ring
    rw [hconv]
    rcases n with _ | n
    · simp at hA ⊢; linarith
    · simp only [show ¬ (n + 1 + 1 = 1) by lia, ite_false, show 2 ≤ n + 1 + 1 by lia, ite_true,
        show n + 1 + 1 - 2 = n by lia, add_zero] at hA ⊢
      linear_combination (2 : ℝ) ^ n * 2 * hA

/-- (A.3): `p_n(2k+1) = 2ⁿ Ω_n(k)` for `n ≥ 2`. -/
theorem polynomial_eval_odd_weakWordCount {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (polynomial n).eval (2 * (k : ℝ) + 1) =
      2 ^ n * weakUpDownWordCount n k := by
  have h := eq_gSeries_of_mobius (fun k => weakUpDownWordSeries k + X) (by
    show weakUpDownWordSeries 0 + X = 1 + X; rw [weakUpDownWordSeries_zero])
    (fun k => by linear_combination weakUpDownWordSeries_step k) k
  have hc := congrArg (coeff n) h
  rw [coeff_gSeries, map_add, coeff_X, ite_eq_right (by lia), add_zero,
    weakUpDownWordSeries, coeff_mk] at hc
  exact hc.symm

end RealRooted.ZigzagEulerian
