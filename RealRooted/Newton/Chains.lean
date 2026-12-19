/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Tactic
import RealRooted.Maclaurin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-concave chains with endpoint signs

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source file: `SymmetricSlice.lean` for Shuqi Hu, Changyu Ren and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary
symmetric functions*, arXiv:2410.13913.

The endpoint guard repairs Corollaries 3 and 6. Interior nonnegativity alone
allows two negative endpoints and does not imply the cross-product inequality.
-/

public section

namespace RealRooted.Newton

/-- Cross-product comparison when all terms are positive. -/
private lemma ratio_chain_pos {M : ℕ → ℝ} {l k : ℕ} (hlk : l < k)
    (hpos : ∀ q, l - 1 ≤ q → q ≤ k → 0 < M q)
    (hlog : ∀ q, l ≤ q → q < k → M (q - 1) * M (q + 1) ≤ M q ^ 2) :
    M (l - 1) * M k ≤ M l * M (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = l + 1 + d := ⟨k - (l + 1), by lia⟩
  induction d with
  | zero =>
    simpa [sq, add_zero, Nat.add_sub_cancel] using hlog l le_rfl (Nat.lt_succ_self l)
  | succ d ih =>
    have hprev := ih (by lia) (fun q hq1 hq2 ↦ hpos q hq1 (by lia))
      (fun q hq1 hq2 ↦ hlog q hq1 (by lia))
    have hstep := hlog (l + 1 + d) (by lia) (by lia)
    rw [show l + 1 + d - 1 = l + d by lia, show l + 1 + d + 1 = l + 1 + (d + 1) by lia,
      sq] at hstep
    have hpos_mid : 0 < M (l + 1 + d) := hpos (l + 1 + d) (by lia) (by lia)
    have hpos_prev : 0 < M (l + d) := hpos (l + d) (by lia) (by lia)
    have h1 : M (l - 1) * (M (l + d) * M (l + 1 + (d + 1))) ≤
        M (l - 1) * (M (l + 1 + d) * M (l + 1 + d)) :=
      mul_le_mul_of_nonneg_left hstep (hpos (l - 1) le_rfl (by lia)).le
    have h2 : (M (l - 1) * M (l + 1 + d)) * M (l + 1 + d) ≤
        (M l * M (l + d)) * M (l + 1 + d) :=
      mul_le_mul_of_nonneg_right
        (by simpa [show l + 1 + d - 1 = l + d by lia] using hprev) hpos_mid.le
    have h3 : M (l + d) * (M (l - 1) * M (l + 1 + (d + 1))) ≤
        M (l + d) * (M l * M (l + 1 + d)) := by linarith
    simpa [show l + 1 + (d + 1) - 1 = l + 1 + d by lia] using
      le_of_mul_le_mul_left h3 hpos_prev

/-- Hardy-Littlewood-Pólya cross-product comparison for any log-concave sequence `M : ℕ → ℝ`
satisfying the impossible-gap condition and endpoint nonnegativity guard
`k = l + 1 ∨ 0 ≤ M (l - 1) ∨ 0 ≤ M k`. -/
theorem mul_le_of_logConcave {M : ℕ → ℝ} {l k : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ M q)
    (hlog : ∀ q, l ≤ q → q < k → M (q - 1) * M (q + 1) ≤ M q ^ 2)
    (hgap : ∀ q, l ≤ q → q + 1 ≤ k → M (q - 1) ≠ 0 → M q = 0 → M (q + 1) = 0 → M k = 0)
    (hend : k = l + 1 ∨ 0 ≤ M (l - 1) ∨ 0 ≤ M k) :
    M (l - 1) * M k ≤ M l * M (k - 1) := by
  rcases eq_or_ne k (l + 1) with rfl | hkne
  · simpa [sq] using hlog l le_rfl (Nat.lt_succ_self l)
  by_cases hab : M (l - 1) * M k ≤ 0
  · exact hab.trans (mul_nonneg (hnonneg l le_rfl hlk) (hnonneg (k - 1) (by lia) (by lia)))
  push Not at hab
  have hpos : 0 < M (l - 1) ∧ 0 < M k := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := pos_and_pos_or_neg_and_neg_of_mul_pos hab
    · exact ⟨h1, h2⟩
    · rcases hend.resolve_left hkne with h | h <;> linarith
  have hall : ∀ m, m ≤ k + 1 - l → 0 < M (l - 1 + m) := by
    intro m
    induction m with
    | zero => exact fun _ => by simpa using hpos.1
    | succ m ih =>
      intro hm
      have hprev := ih (by lia)
      rcases eq_or_ne (l + m) k with h | h
      · rw [show l - 1 + (m + 1) = k by lia]
        exact hpos.2
      · rcases (hnonneg (l + m) (by lia) (by lia)).lt_or_eq with hq | hz
        · rwa [show l - 1 + (m + 1) = l + m by lia]
        · have hlm := hlog (l + m) (by lia) (by lia)
          rw [show l + m - 1 = l - 1 + m by lia, ← hz, zero_pow (by norm_num)] at hlm
          have hnext : M (l + m + 1) = 0 := le_antisymm
            (nonpos_of_mul_nonpos_right hlm hprev)
            (if hk : l + m + 1 = k then hk ▸ hpos.2.le else hnonneg _ (by lia) (by lia))
          have := hgap (l + m) (by lia) (by lia)
            (by rw [show l + m - 1 = l - 1 + m by lia]; exact hprev.ne') hz.symm hnext
          linarith [hpos.2]
  exact ratio_chain_pos hlk (fun q h1 h2 => by
    simpa [show l - 1 + (q - (l - 1)) = q by lia] using hall (q - (l - 1)) (by lia)) hlog

/-- Maclaurin power-mean chain `M j ^ (1 / j) ≤ M i ^ (1 / i)` (`1 ≤ i ≤ j ≤ k`) for any
nonnegative sequence `M : ℕ → ℝ` with `M 0 = 1`, log-concavity `M (m - 1) * M (m + 1) ≤ M m ^ 2`
for `1 ≤ m < k`, and adjacent-zero propagation from positive predecessors. -/
theorem rpow_inv_le_of_logConcave {M : ℕ → ℝ} {k : ℕ} (hm0 : M 0 = 1)
    (hnonneg : ∀ m, 1 ≤ m → m ≤ k → 0 ≤ M m)
    (hlog : ∀ m, 1 ≤ m → m < k → M (m - 1) * M (m + 1) ≤ M m ^ 2)
    (hgap : ∀ q, 1 ≤ q → q + 1 ≤ k → M (q - 1) ≠ 0 → M q = 0 → M (q + 1) = 0 →
      ∀ r, q ≤ r → r ≤ k → M r = 0) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ k →
      M j ^ (1 / (j : ℝ)) ≤ M i ^ (1 / (i : ℝ)) := by
  have hnn (m : ℕ) (hm : m ≤ k) : 0 ≤ M m := by
    rcases m with _ | m
    · rw [hm0]; exact zero_le_one
    · exact hnonneg _ (by lia) hm
  have habs (m : ℕ) (hm : m ≤ k) : |M m| = M m := abs_of_nonneg (hnn m hm)
  have hpos (m : ℕ) (hm : m < k) (hmpos : 0 < M (m + 1)) : 0 < M m := by
    by_cases hm0' : m = 0
    · simpa only [hm0', hm0] using zero_lt_one (α := ℝ)
    have hcross := mul_le_of_logConcave (M := M) (l := 1) (k := m + 1)
      le_rfl (by lia) (fun q hq hq' ↦ hnonneg q hq (by lia))
      (fun q hq hq' ↦ hlog q hq (by lia))
      (fun q hq hq' hp h0 h1 ↦ hgap q hq (by lia) hp h0 h1 (m + 1) (by lia) hm)
      (Or.inr (Or.inl (by rw [Nat.sub_self, hm0]; exact zero_le_one)))
    simp only [Nat.sub_self, hm0, one_mul, Nat.add_sub_cancel] at hcross
    exact pos_of_mul_pos_right (hmpos.trans_le hcross) (hnn 1 (by lia))
  have hstep (m : ℕ) (hm : 1 ≤ m) (hmk : m < k) :
      M (m + 1) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ M m ^ (1 / (m : ℝ)) := by
    have h := Maclaurin.rpow_inv_succ_le_of_logConcave (E := fun q ↦ |M q|) (n := k)
      (by rw [hm0, abs_one]) (fun _ ↦ abs_nonneg _)
      (fun q hq hp ↦ by
        rw [habs _ (by lia)] at hp
        rw [habs _ hq.le]
        exact hpos q hq hp)
      (fun q hq hq' ↦ by
        simpa only [habs _ (by lia : q - 1 ≤ k), habs _ (by lia : q + 1 ≤ k),
          habs _ hq'.le] using hlog q hq hq') hm hmk
    simpa only [habs _ hmk, habs _ hmk.le, Nat.cast_add, Nat.cast_one] using h
  intro i j hi1 hij hjk
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by lia⟩
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hstep (i + d) (by lia) (by lia)).trans (ih (by lia) (by lia))

end RealRooted.Newton
