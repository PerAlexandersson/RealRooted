/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.Newton.Means
import RealRooted.Newton.Gaps
import RealRooted.Newton.Polynomial
import RealRooted.Newton.Chains
import RealRooted.Maclaurin
import Mathlib.Tactic

/-!
# Newton inequalities and their cross-product consequences

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source file: `SymmetricSlice.lean`, `ThreeTermInequalities.lean` and
`BinomialInequalities.lean` for Shuqi Hu, Changyu Ren and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary
symmetric functions*, arXiv:2410.13913.

The cross-product corollaries retain the corrected endpoint sign guard.
-/

public section

namespace RealRooted.Newton

/-- Means beyond the number of entries vanish. -/
theorem elementaryMean_eq_zero_of_card_lt (t : Multiset ℝ) {k : ℕ} (hk : t.card < k) :
    elementaryMean t k = 0 := by
  simp [elementaryMean, Nat.choose_eq_zero_of_lt hk]

/-- The existing normalized Newton inequality, with the vanishing endpoint included. -/
theorem elementaryMean_mul_le_sq (t : Multiset ℝ) {k : ℕ} (hk : 0 < k) :
    elementaryMean t (k - 1) * elementaryMean t (k + 1) ≤ elementaryMean t k ^ 2 := by
  by_cases hkn : k < t.card
  · exact Maclaurin.newton_normalized t rfl hk hkn
  · rw [elementaryMean_eq_zero_of_card_lt t (by lia : t.card < k + 1), mul_zero]
    positivity

/-- Double-zero propagation for normalized elementary means. -/
theorem elementaryMean_eq_zero_of_adj_eq_zero (t : Multiset ℝ) {q r : ℕ} (hq : 0 < q)
    (hprev : elementaryMean t (q - 1) ≠ 0) (h0 : elementaryMean t q = 0)
    (h1 : elementaryMean t (q + 1) = 0) (hqr : q ≤ r) : elementaryMean t r = 0 := by
  by_cases hr : r ≤ t.card
  · exact weightedMean_eq_zero_of_adj_eq_zero t [] hq hprev h0 h1 hqr hr
  · exact elementaryMean_eq_zero_of_card_lt t (by lia)

/-- A nonnegative prefix of the elementary means satisfies cross-product comparison. -/
theorem elementaryMean_mul_le_of_nonneg (t : Multiset ℝ) {a c s : ℕ} (ha : 1 ≤ a)
    (hac : a ≤ c) (hcs : c ≤ s)
    (hnonneg : ∀ r, 1 ≤ r → r ≤ s → 0 ≤ elementaryMean t r) :
    elementaryMean t (a - 1) * elementaryMean t (c + 1) ≤
      elementaryMean t a * elementaryMean t c := by
  have hprev : 0 ≤ elementaryMean t (a - 1) := by
    rcases eq_or_lt_of_le ha with rfl | hgt
    · simp
    · exact hnonneg _ (by lia) (by lia)
  exact mul_le_of_logConcave ha (Nat.lt_succ_of_le hac)
    (fun q hq1 hq2 ↦ hnonneg q (by lia) (by lia))
    (fun q hq1 _ ↦ elementaryMean_mul_le_sq t (by lia))
    (fun q hq1 _ hp h0 h1 ↦ elementaryMean_eq_zero_of_adj_eq_zero t (by lia) hp h0 h1 (by lia))
    (Or.inr (Or.inl hprev))

/-- Cross-product comparison for arbitrary real-rooted parameter combinations. -/
theorem weightedMean_mul_le_of_nonneg (t : Multiset ℝ) (as : List ℝ) {l k : ℕ}
    (hl : as.length < l) (hlk : l < k) (hkn : k ≤ t.card)
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ weightedMean t as q)
    (hend : k = l + 1 ∨ 0 ≤ weightedMean t as (l - 1) ∨ 0 ≤ weightedMean t as k) :
    weightedMean t as (l - 1) * weightedMean t as k ≤
      weightedMean t as l * weightedMean t as (k - 1) :=
  mul_le_of_logConcave (by lia) hlk hnonneg
    (fun q hql hqk ↦ weightedMean_mul_le_sq t as (by lia) (by lia))
    (fun q hql hqk hp h0 h1 ↦ weightedMean_eq_zero_of_adj_eq_zero t as
      (by lia) hp h0 h1 (by lia) hkn) hend

/-- Corrected Corollary 3: interior nonnegativity and the endpoint sign guard. -/
theorem threeTermMean_mul_le_of_nonneg (t : Multiset ℝ) (a b : ℝ) {l k : ℕ}
    (hl : 3 ≤ l) (hlk : l < k) (hkn : k ≤ t.card)
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ threeTermMean t a b q)
    (hend : k = l + 1 ∨ 0 ≤ threeTermMean t a b (l - 1) ∨ 0 ≤ threeTermMean t a b k) :
    threeTermMean t a b (l - 1) * threeTermMean t a b k ≤
      threeTermMean t a b l * threeTermMean t a b (k - 1) :=
  weightedMean_mul_le_of_nonneg t [a, b] (by change 2 < l; lia) hlk hkn hnonneg hend

/-- Corrected Corollary 6, including order zero as the classical case. -/
theorem binomialMean_mul_le_of_nonneg (t : Multiset ℝ) (a : ℝ) {s l k : ℕ}
    (hsl : s < l) (hlk : l < k) (hkn : k ≤ t.card)
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ binomialMean t a s q)
    (hend : k = l + 1 ∨ 0 ≤ binomialMean t a s (l - 1) ∨ 0 ≤ binomialMean t a s k) :
    binomialMean t a s (l - 1) * binomialMean t a s k ≤
      binomialMean t a s l * binomialMean t a s (k - 1) :=
  weightedMean_mul_le_of_nonneg t (List.replicate s a) (by simpa using hsl)
    hlk hkn hnonneg hend

end RealRooted.Newton
