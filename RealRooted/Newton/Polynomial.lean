/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RealRooted.Newton.Means
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Newton.Polar
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# Polynomial witnesses for weighted means

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source file: `SymmetricSlice.lean` for Shuqi Hu, Changyu Ren and Ziyi Wang,
*Newton-Maclaurin type inequalities for linear combinations of elementary
symmetric functions*, arXiv:2410.13913.

Successive normalized polar derivatives realize the weighted means as normalized
coefficients of a real splitting polynomial. We retain degree bounds rather
than assume the leading coefficient is nonzero.
-/

public section

open Polynomial

namespace RealRooted.Newton

/-- The generating polynomial of the elementary means, reflected from the
usual Vieta product to put `e_k` at coefficient `k`. -/
private theorem exists_elementaryMean_polynomial (t : Multiset ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ t.card ∧ p.Splits ∧
      ∀ k ≤ t.card, p.coeff k / (t.card.choose k : ℝ) = elementaryMean t k := by
  let g : ℝ[X] := (t.map fun a ↦ X + C a).prod
  have hg : g.natDegree = t.card := by
    simp [g, natDegree_multiset_prod, X_add_C_ne_zero]
  have hs : g.Splits := by
    apply Polynomial.Splits.multisetProd
    intro p hp
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
    exact Polynomial.Splits.X_add_C a
  refine ⟨reflect t.card g, natDegree_reflect_le.trans (max_le le_rfl hg.le),
    hs.reflect hg.le, ?_⟩
  intro k hk
  rw [coeff_reflect, revAt_le hk]
  change (t.map fun a ↦ (X : ℝ[X]) + C a).prod.coeff (t.card - k) /
      (t.card.choose k : ℝ) = elementaryMean t k
  rw [Multiset.prod_X_add_C_coeff t (Nat.sub_le _ _), Nat.sub_sub_self hk]
  rfl

/-- Every parameter list has a real splitting polynomial witness at the reduced degree. -/
theorem exists_weightedMean_polynomial (t : Multiset ℝ) (as : List ℝ)
    (ha : as.length ≤ t.card) :
    ∃ p : ℝ[X], p.natDegree ≤ t.card - as.length ∧ p.Splits ∧
      ∀ k ≤ t.card - as.length,
        p.coeff k / ((t.card - as.length).choose k : ℝ) = weightedMean t as (k + as.length) := by
  induction as with
  | nil => simpa using exists_elementaryMean_polynomial t
  | cons a as ih =>
    have hlen : as.length < t.card := by simpa using ha
    obtain ⟨p, hp, hs, hc⟩ := ih (by lia)
    refine ⟨meanPolarStep (t.card - as.length) a p, ?_, splits_meanPolarStep hp hs a, ?_⟩
    · simpa [List.length_cons, Nat.sub_sub] using natDegree_meanPolarStep_le hp a
    · intro k hk
      have hk' : k < t.card - as.length := by simp only [List.length_cons] at hk; lia
      rw [List.length_cons, ← Nat.sub_sub, coeff_meanPolarStep_div_choose (by lia) hk',
        hc (k + 1) (by lia), hc k (by lia), weightedMean_cons t a as (by lia)]
      congr 2
      lia

/-- Weighted Newton inequality for a coefficient polynomial with arbitrary real roots.
The three-term and repeated-parameter inequalities are special cases. -/
theorem weightedMean_mul_le_sq (t : Multiset ℝ) (as : List ℝ) {k : ℕ}
    (hk : as.length < k) (hkn : k < t.card) :
    weightedMean t as (k - 1) * weightedMean t as (k + 1) ≤ weightedMean t as k ^ 2 := by
  obtain ⟨p, hp, hs, hc⟩ := exists_weightedMean_polynomial t as (by lia)
  have h := normalized_coeff_mul_le_sq hp hs (j := k - as.length) (by lia) (by lia)
  rw [hc _ (by lia), hc _ (by lia), hc _ (by lia)] at h
  simpa only [show k - as.length - 1 + as.length = k - 1 by lia,
    show k - as.length + 1 + as.length = k + 1 by lia,
    Nat.sub_add_cancel hk.le] using h

/-- The three-term Newton inequality holds for all real entries and real parameters. -/
theorem threeTermMean_mul_le_sq (t : Multiset ℝ) (a b : ℝ) {k : ℕ}
    (hk : 3 ≤ k) (hkn : k < t.card) :
    threeTermMean t a b (k - 1) * threeTermMean t a b (k + 1) ≤
      threeTermMean t a b k ^ 2 :=
  weightedMean_mul_le_sq t [a, b] (by change 2 < k; lia) hkn

/-- The binomial Newton inequality, allowing any real parameter and real entries. -/
theorem binomialMean_mul_le_sq (t : Multiset ℝ) (a : ℝ) {s k : ℕ}
    (hsk : s < k) (hkn : k < t.card) :
    binomialMean t a s (k - 1) * binomialMean t a s (k + 1) ≤
      binomialMean t a s k ^ 2 :=
  weightedMean_mul_le_sq t (List.replicate s a) (by simpa using hsk) hkn

end RealRooted.Newton
