/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.Newton.Means
import RealRooted.Newton.Lower
import RealRooted.Newton.Polynomial
import RealRooted.Newton.Gaps
import RealRooted.Newton.Corollaries
import RealRooted.Newton.Chains
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Maclaurin chains for weighted elementary symmetric means

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `ThreeTermInequalities.lean` and `BinomialInequalities.lean` for
Shuqi Hu, Changyu Ren and Ziyi Wang, *Newton-Maclaurin type inequalities
for linear combinations of elementary symmetric functions*, arXiv:2410.13913.

The weak sign assumptions include zero parameters and zero means. Explicit
adjacent-zero propagation is needed to justify the power-mean chain in these cases.
-/

public section

namespace RealRooted.Newton

/-- The binomial Maclaurin chain with the paper's elementary-prefix and upper-mean
sign assumptions, including zero parameters and repeated roots. -/
theorem binomialMean_rpow_le (t : Multiset ℝ) {a : ℝ} (ha : 0 ≤ a) {s k i j : ℕ}
    (hkn : k ≤ t.card) (hE : ∀ r, 1 ≤ r → r ≤ s → 0 ≤ elementaryMean t r)
    (hM : ∀ m, s < m → m ≤ k → 0 ≤ binomialMean t a s m)
    (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    binomialMean t a s j ^ (1 / (j : ℝ)) ≤ binomialMean t a s i ^ (1 / (i : ℝ)) := by
  apply rpow_inv_le_of_logConcave (M := binomialMean t a s)
    (binomialMean_zero t a s) _ _ _ i j hi hij hjk
  · intro m _ hmk
    by_cases hms : m ≤ s
    · exact binomialMean_nonneg t ha hE s hms
    · exact hM m (by lia) hmk
  · intro m hm hmk
    by_cases hms : m ≤ s
    · exact binomialMean_low_mul_le_sq t ha hE hm hms (by lia)
    · exact binomialMean_mul_le_sq t a (by lia) (by lia)
  · intro q hq hqk hp h0 h1 r hqr hrk
    by_cases hqs : q ≤ s
    · exact binomialMean_eq_zero_of_adj_eq_zero t ha hE hq hqs hp h0 h1 hqr (hrk.trans hkn)
    · exact weightedMean_eq_zero_of_adj_eq_zero t (List.replicate s a)
        (by simpa using Nat.lt_of_not_ge hqs) hp h0 h1 hqr (hrk.trans hkn)

/-- Low-index double-zero propagation for the three-term combination. -/
private theorem threeTermMean_low_eq_zero_of_adj_eq_zero (t : Multiset ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE1 : 0 ≤ elementaryMean t 1) (hE2 : 0 ≤ elementaryMean t 2)
    {q r : ℕ} (hq : 0 < q) (hq2 : q ≤ 2)
    (h0 : threeTermMean t a b q = 0) (h1 : threeTermMean t a b (q + 1) = 0)
    (hqr : q ≤ r) : threeTermMean t a b r = 0 := by
  rcases (show q = 1 ∨ q = 2 by lia) with rfl | rfl
  · rw [threeTermMean_one] at h0
    have he : elementaryMean t 1 = 0 := by linarith
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst a; subst b
    simp only [threeTermMean_zero_zero] at h1 ⊢
    exact elementaryMean_eq_zero_of_adj_eq_zero t (by lia) (by simp) he h1 hqr
  · rw [threeTermMean_eq t a b (by lia : 2 ≤ 2)] at h0
    simp only [Nat.reduceSub, elementaryMean_zero, mul_one] at h0
    have he2 : elementaryMean t 2 = 0 := by nlinarith
    have hab1 : (a + b) * elementaryMean t 1 = 0 := by nlinarith
    have hab0 : a * b = 0 := by nlinarith
    rw [threeTermMean_eq t a b (by lia : 2 ≤ 2 + 1)] at h1
    simp only [he2, hab0, mul_zero, zero_mul, add_zero] at h1
    have he (m : ℕ) (hm : 2 ≤ m) : elementaryMean t m = 0 := by
      by_cases he1 : elementaryMean t 1 = 0
      · exact elementaryMean_eq_zero_of_adj_eq_zero t (by lia) (by simp) he1 he2 (by lia)
      · exact elementaryMean_eq_zero_of_adj_eq_zero t (by lia) he1 he2 h1 hm
    by_cases hr2 : r = 2
    · subst r
      rw [threeTermMean_eq t a b (by lia : 2 ≤ 2)]
      simp only [Nat.reduceSub, elementaryMean_zero, mul_one, he2, hab1, hab0, add_zero]
    · rw [threeTermMean_eq t a b (by lia), he r (by lia), he (r - 1) (by lia), hab0]
      simp

/-- The three-term Maclaurin chain under the first two elementary sign assumptions. -/
theorem threeTermMean_rpow_le (t : Multiset ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {k i j : ℕ} (hkn : k ≤ t.card)
    (hE1 : 0 ≤ elementaryMean t 1) (hE2 : 0 ≤ elementaryMean t 2)
    (hM : ∀ m, 3 ≤ m → m ≤ k → 0 ≤ threeTermMean t a b m)
    (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    threeTermMean t a b j ^ (1 / (j : ℝ)) ≤ threeTermMean t a b i ^ (1 / (i : ℝ)) := by
  apply rpow_inv_le_of_logConcave (M := threeTermMean t a b)
    (threeTermMean_zero t a b) _ _ _ i j hi hij hjk
  · intro m hm hmk
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by lia) with rfl | rfl | hm3
    · exact threeTermMean_one t a b ▸ add_nonneg hE1 (add_nonneg ha hb)
    · exact threeTermMean_eq t a b le_rfl ▸ add_nonneg (add_nonneg hE2
        (mul_nonneg (add_nonneg ha hb) hE1)) (mul_nonneg (mul_nonneg ha hb) (by simp))
    · exact hM m hm3 hmk
  · exact fun m hm hmk => if hm3 : 3 ≤ m then threeTermMean_mul_le_sq t a b hm3 (by lia)
      else threeTermMean_low_mul_le_sq t ha hb hE1 hE2 hm (by lia) (by lia)
  · exact fun q hq hqk hp h0 h1 r hqr hrk => if hq3 : 3 ≤ q then
      weightedMean_eq_zero_of_adj_eq_zero t [a, b] hq3 hp h0 h1 hqr (hrk.trans hkn)
      else threeTermMean_low_eq_zero_of_adj_eq_zero t ha hb hE1 hE2 hq (by lia) h0 h1 hqr

end RealRooted.Newton
