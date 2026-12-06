/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.Newton.Means
import RealRooted.Newton.Corollaries
import RealRooted.Newton.Gaps
import RealRooted.Newton.Polynomial
import RealRooted.Newton.Chains
import Mathlib.Tactic

/-!
# Lower-index inequalities for binomial combinations

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source file: `BinomialInequalities.lean` for Shuqi Hu, Changyu Ren and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary
symmetric functions*, arXiv:2410.13913.

Instead of expanding a double sum, we induct on the number of linear factors.
The convolution step needs three adjacent cross-product inequalities.
-/

public section

namespace RealRooted.Newton

/-- A nonnegative prefix of elementary means gives a nonnegative binomial prefix. -/
theorem binomialMean_nonneg (t : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    (hE : ∀ r, 1 ≤ r → r ≤ N → 0 ≤ elementaryMean t r) (s : ℕ) {k : ℕ} (hk : k ≤ N) :
    0 ≤ binomialMean t a s k := by
  rw [binomialMean_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg ha _)) ?_
  by_cases hki : k - i = 0
  · simp [hki]
  · exact hE _ (by lia) (by lia)

/-- Positive parameters force strict positivity through the binomial order. -/
theorem binomialMean_pos (t : Multiset ℝ) {a : ℝ} (ha : 0 < a) {N : ℕ}
    (hE : ∀ r, 1 ≤ r → r ≤ N → 0 ≤ elementaryMean t r) {s k : ℕ}
    (hk : k ≤ N) (hks : k ≤ s) : 0 < binomialMean t a s k := by
  rw [binomialMean_eq_sum]
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg ha.le _)) ?_) ⟨k, Finset.mem_range.mpr (by lia), ?_⟩
  · by_cases hki : k - i = 0
    · simp [hki]
    · exact hE _ (by lia) (by lia)
  · simp only [Nat.sub_self, elementaryMean_zero, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hks)) (pow_pos ha _)

/-- A linear convolution preserves log-concavity when the middle cross-product
comparison and the neighboring Newton inequalities are available. -/
private theorem linear_convolution_mul_le_sq {a A B C D : ℝ} (ha : 0 ≤ a)
    (h1 : A * C ≤ B ^ 2) (h2 : B * D ≤ C ^ 2) (h3 : A * D ≤ B * C) :
    (B + a * A) * (D + a * C) ≤ (C + a * B) ^ 2 := by
  have h4 := mul_nonneg ha (sub_nonneg.mpr h3)
  have h5 := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h1)
  nlinarith

/-- Double-zero propagation below the binomial order uses positivity; above
that order it uses the real splitting polynomial witness. -/
theorem binomialMean_eq_zero_of_adj_eq_zero (t : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a)
    {N s q r : ℕ} (hE : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ elementaryMean t j)
    (hq : 0 < q) (hqN : q ≤ N) (hp : binomialMean t a s (q - 1) ≠ 0)
    (h0 : binomialMean t a s q = 0) (h1 : binomialMean t a s (q + 1) = 0)
    (hqr : q ≤ r) (hr : r ≤ t.card) : binomialMean t a s r = 0 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp only [binomialMean_zero_param] at hp h0 h1 ⊢
    exact elementaryMean_eq_zero_of_adj_eq_zero t hq hp h0 h1 hqr
  · by_cases hqs : q ≤ s
    · exact False.elim ((binomialMean_pos t ha hE hqN hqs).ne' h0)
    · exact weightedMean_eq_zero_of_adj_eq_zero t (List.replicate s a)
        (by simpa using Nat.lt_of_not_ge hqs) hp h0 h1 hqr hr

/-- The order-independent induction step for lower-index binomial inequalities. -/
private theorem binomialMean_prefix_mul_le_sq (t : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a)
    {N : ℕ} (hE : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ elementaryMean t j) (s : ℕ) :
    ∀ k, 0 < k → k ≤ N → k < t.card →
      binomialMean t a s (k - 1) * binomialMean t a s (k + 1) ≤
        binomialMean t a s k ^ 2 := by
  induction s with
  | zero =>
    intro k hk _ _
    exact elementaryMean_mul_le_sq t hk
  | succ s ih =>
    intro k hk hkN hkn
    by_cases hk1 : k = 1
    · subst k
      have h := ih 1 (by lia) hkN hkn
      simp only [Nat.sub_self, binomialMean_zero, one_mul] at h
      rw [binomialMean_succ t a s (by lia : 2 ≠ 0),
        binomialMean_succ t a s (by lia : 1 ≠ 0)]
      simp only [Nat.sub_self, binomialMean_zero, one_mul, Nat.reduceSub,
        mul_one]
      have hn := binomialMean_nonneg t ha hE s hkN
      nlinarith [mul_nonneg ha hn, sq_nonneg a]
    · have hcross : binomialMean t a s (k - 2) * binomialMean t a s (k + 1) ≤
          binomialMean t a s (k - 1) * binomialMean t a s k := by
        have h := mul_le_of_logConcave (M := binomialMean t a s)
          (l := k - 1) (k := k + 1) (by lia) (by lia)
          (fun q _ hq ↦ binomialMean_nonneg t ha hE s (by lia))
          (fun q hq hq' ↦ ih q (by lia) (by lia) (by lia))
          (fun q hq hq' hp h0 h1 ↦ binomialMean_eq_zero_of_adj_eq_zero t ha hE
            (by lia) (by lia) hp h0 h1 (by lia) (by lia))
          (Or.inr (Or.inl (binomialMean_nonneg t ha hE s (k := k - 1 - 1) (by lia))))
        simpa only [Nat.sub_sub, Nat.add_sub_cancel, show 1 + 1 = 2 by rfl] using h
      rw [binomialMean_succ t a s (by lia : k - 1 ≠ 0),
        binomialMean_succ t a s (by lia : k + 1 ≠ 0),
        binomialMean_succ t a s (by lia : k ≠ 0), Nat.add_sub_cancel,
        show k - 1 - 1 = k - 2 by lia]
      exact linear_convolution_mul_le_sq ha
        (by simpa only [show k - 1 - 1 = k - 2 by lia,
          Nat.sub_add_cancel (by lia : 1 ≤ k)] using ih (k - 1) (by lia) (by lia) (by lia))
        (ih k hk hkN hkn) hcross

/-- Under the paper's prefix sign assumptions, the lower-index binomial
inequalities hold as well as the unrestricted inequalities above the order. -/
theorem binomialMean_low_mul_le_sq (t : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a) {s k : ℕ}
    (hE : ∀ j, 1 ≤ j → j ≤ s → 0 ≤ elementaryMean t j)
    (hk : 0 < k) (hks : k ≤ s) (hkn : k < t.card) :
    binomialMean t a s (k - 1) * binomialMean t a s (k + 1) ≤
      binomialMean t a s k ^ 2 :=
  binomialMean_prefix_mul_le_sq t ha hE s k hk hks hkn

/-- Lower-index three-term inequalities under the first two elementary sign assumptions. -/
theorem threeTermMean_low_mul_le_sq (t : Multiset ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hE1 : 0 ≤ elementaryMean t 1) (hE2 : 0 ≤ elementaryMean t 2) {k : ℕ}
    (hk : 0 < k) (hk2 : k ≤ 2) (hkn : k < t.card) :
    threeTermMean t a b (k - 1) * threeTermMean t a b (k + 1) ≤
      threeTermMean t a b k ^ 2 := by
  have hE (j : ℕ) (hj : 1 ≤ j) (hj2 : j ≤ 2) : 0 ≤ elementaryMean t j := by
    rcases (show j = 1 ∨ j = 2 by lia) with rfl | rfl
    · exact hE1
    · exact hE2
  let M := binomialMean t b 1
  have hlog j (hj : 0 < j) (hj2 : j ≤ 2) (hjn : j < t.card) :
      M (j - 1) * M (j + 1) ≤ M j ^ 2 :=
    binomialMean_prefix_mul_le_sq t hb hE 1 j hj hj2 hjn
  rcases (show k = 1 ∨ k = 2 by lia) with rfl | rfl
  · have h := hlog 1 (by lia) (by lia) hkn
    have hn : 0 ≤ M 1 := binomialMean_nonneg t hb hE 1 (by lia)
    simp only [Nat.sub_self] at h
    simp only [Nat.sub_self, threeTermMean_zero]
    change 1 * (M 2 + a * M 1) ≤ (M 1 + a * M 0) ^ 2
    simp only [M, binomialMean_zero, mul_one, one_mul] at h hn ⊢
    nlinarith [mul_nonneg ha hn, sq_nonneg a]
  · have hcross : M 0 * M 3 ≤ M 1 * M 2 := by
      have h := mul_le_of_logConcave (M := M) (l := 1) (k := 3) (by lia) (by lia)
        (fun q _ hq ↦ binomialMean_nonneg t hb hE 1 (by lia))
        (fun q hq hq' ↦ hlog q (by lia) (by lia) (by lia))
        (fun q hq hq' hp h0 h1 ↦ binomialMean_eq_zero_of_adj_eq_zero t hb hE
          (by lia) (by lia) hp h0 h1 (by lia) (by lia))
        (Or.inr (Or.inl (by simp [M])))
      exact h
    change (M 1 + a * M 0) * (M 3 + a * M 2) ≤ (M 2 + a * M 1) ^ 2
    exact linear_convolution_mul_le_sq ha (hlog 1 (by lia) (by lia) (by lia))
      (hlog 2 (by lia) (by lia) hkn) hcross

end RealRooted.Newton
