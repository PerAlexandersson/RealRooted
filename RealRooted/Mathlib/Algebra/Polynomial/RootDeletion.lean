/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted root deletion

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
Source: `PaperLib/Analysis/Interlacing/DifferentialRecurrence.lean`.
-/

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Given parameters `r : Fin n → R` and a deleted index set `I : Finset (Fin n)`, the
root-deletion polynomial `∏ i ∈ Iᶜ, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R[X] :=
  ∏ i ∈ Iᶜ, (1 + C (r i) * X)

/-- Given parameters `r : Fin n → R` and an index set `I : Finset (Fin n)`, the complementary
factor polynomial `∏ i ∈ I, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R[X] :=
  ∏ i ∈ I, (1 + C (r i) * X)

/-- Given parameters `r : Fin n → R` and a deleted index set `I : Finset (Fin n)`, the
root-deletion weight `∏ i ∈ I, (1 + r i)`. -/
def rootDeletionWeight {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R :=
  ∏ i ∈ I, (1 + r i)

/-- Fisk's `j`-th weighted root-deletion sum
`∑_{|I| = j} C (∏ i ∈ I, (1 + r i)) * ∏ i ∈ Iᶜ, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionSum {n : ℕ} (r : Fin n → R) (j : ℕ) : R[X] :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    C (rootDeletionWeight r I) * rootDeletionPoly r I

/-- Definitional unfolding lemma for `rootDeletionPoly`. -/
theorem rootDeletionPoly_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionPoly r I = ∏ i ∈ Iᶜ, (1 + C (r i) * X) := by rfl

/-- Definitional unfolding lemma for `rootDeletionFactor`. -/
theorem rootDeletionFactor_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionFactor r I = ∏ i ∈ I, (1 + C (r i) * X) := by rfl

/-- Definitional unfolding lemma for `rootDeletionWeight`. -/
theorem rootDeletionWeight_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionWeight r I = ∏ i ∈ I, (1 + r i) := by rfl

/-- Definitional unfolding lemma for `rootDeletionSum`. -/
theorem rootDeletionSum_def {n : ℕ} (r : Fin n → R) (j : ℕ) :
    rootDeletionSum r j =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        C (rootDeletionWeight r I) * rootDeletionPoly r I := by rfl

/-- Deleting no indices yields the full product `∏ i, (1 + C (r i) * X)`. -/
@[simp]
theorem rootDeletionPoly_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionPoly r ∅ = ∏ i : Fin n, (1 + C (r i) * X) := by
  simp [rootDeletionPoly_def]

/-- Deleting all indices yields the constant polynomial `1`. -/
@[simp]
theorem rootDeletionPoly_univ {n : ℕ} (r : Fin n → R) :
    rootDeletionPoly r Finset.univ = 1 := by
  simp [rootDeletionPoly_def]

/-- The empty root-deletion factor is `1`. -/
@[simp]
theorem rootDeletionFactor_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionFactor r ∅ = 1 := by
  simp [rootDeletionFactor_def]

/-- The full root-deletion factor is `∏ i, (1 + C (r i) * X)`. -/
@[simp]
theorem rootDeletionFactor_univ {n : ℕ} (r : Fin n → R) :
    rootDeletionFactor r Finset.univ = ∏ i : Fin n, (1 + C (r i) * X) := by
  simp [rootDeletionFactor_def]

/-- The empty root-deletion weight is `1`. -/
@[simp]
theorem rootDeletionWeight_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionWeight r ∅ = 1 := by
  simp [rootDeletionWeight_def]

/-- The `0`-th root-deletion sum is the full polynomial `rootDeletionPoly r ∅`. -/
@[simp]
theorem rootDeletionSum_zero {n : ℕ} (r : Fin n → R) :
    rootDeletionSum r 0 = rootDeletionPoly r ∅ := by
  simp [rootDeletionSum_def]

/-- For `j > n`, the `j`-th root-deletion sum vanishes. -/
@[simp]
theorem rootDeletionSum_of_gt {n : ℕ} (r : Fin n → R) {j : ℕ} (hj : n < j) :
    rootDeletionSum r j = 0 := by
  rw [rootDeletionSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hj),
    Finset.sum_empty]

/-- Every root-deletion polynomial evaluates to `1` at `0`. -/
@[simp]
theorem eval_zero_rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionPoly r I).eval 0 = 1 := by
  simp [rootDeletionPoly_def, eval_prod]

/-- Every root-deletion factor evaluates to `1` at `0`. -/
@[simp]
theorem eval_zero_rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionFactor r I).eval 0 = 1 := by
  simp [rootDeletionFactor_def, eval_prod]

/-- Multiplying the root-deletion polynomial by its complementary factor recovers the full
product `rootDeletionPoly r ∅`. -/
theorem rootDeletionPoly_mul_rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionPoly r I * rootDeletionFactor r I = rootDeletionPoly r ∅ := by
  have hunion : Iᶜ ∪ I = Finset.univ := by
    ext x
    simp
  rw [rootDeletionPoly_def, rootDeletionFactor_def, rootDeletionPoly_empty,
    ← Finset.prod_union disjoint_compl_left, hunion]

/-- For nested index sets `I ⊆ U`, the polynomial `rootDeletionPoly r I` factors as
`rootDeletionPoly r U * rootDeletionFactor r (U \ I)`. -/
theorem rootDeletionPoly_eq_mul_of_subset {n : ℕ} (r : Fin n → R) {I U : Finset (Fin n)}
    (hIU : I ⊆ U) :
    rootDeletionPoly r I = rootDeletionPoly r U * rootDeletionFactor r (U \ I) := by
  rw [rootDeletionPoly_def, rootDeletionPoly_def, rootDeletionFactor_def]
  have hdisj : Disjoint Uᶜ (U \ I) :=
    Finset.disjoint_left.mpr fun x hxU hxUI ↦ (Finset.mem_compl.mp hxU) (Finset.mem_sdiff.mp hxUI).1
  have hunion : Uᶜ ∪ (U \ I) = Iᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    constructor
    · rintro (hxU | ⟨_, hxI⟩)
      · exact fun hxI ↦ hxU (hIU hxI)
      · exact hxI
    · intro hxI
      by_cases hxU : x ∈ U
      · exact Or.inr ⟨hxU, hxI⟩
      · exact Or.inl hxU
  rw [← Finset.prod_union hdisj, hunion]

/-- Insertion formula for `rootDeletionFactor`. -/
theorem rootDeletionFactor_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionFactor r (insert i I) = (1 + C (r i) * X) * rootDeletionFactor r I := by
  rw [rootDeletionFactor_def, rootDeletionFactor_def, Finset.prod_insert hi]

/-- Insertion formula for `rootDeletionWeight`. -/
theorem rootDeletionWeight_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionWeight r (insert i I) = (1 + r i) * rootDeletionWeight r I := by
  rw [rootDeletionWeight_def, rootDeletionWeight_def, Finset.prod_insert hi]

/-- Splitting off a single factor `(1 + C (r i) * X)` from `rootDeletionPoly r I` when
`i ∉ I`. -/
theorem rootDeletionPoly_eq_mul_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionPoly r I = (1 + C (r i) * X) * rootDeletionPoly r (insert i I) := by
  have hsub : I ⊆ insert i I := Finset.subset_insert i I
  rw [rootDeletionPoly_eq_mul_of_subset r hsub, mul_comm]
  congr 1
  have hsdiff : insert i I \ I = {i} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxI, hnot⟩
      · rfl
      · exact absurd hxI hnot
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩
  rw [hsdiff, rootDeletionFactor_def, Finset.prod_singleton]

private lemma derivative_prod_one_add_C_mul_X {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → R) :
    (∏ i ∈ s, (1 + C (r i) * X)).derivative =
      ∑ i ∈ s, C (r i) * ∏ k ∈ s.erase i, (1 + C (r k) * X) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih]
    have hd : (1 + C (r a) * X).derivative = C (r a) := by simp
    rw [hd, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have hna : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hna]
    ring

private lemma derivative_rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionPoly r I).derivative =
      ∑ i ∈ Iᶜ, C (r i) * rootDeletionPoly r (insert i I) := by
  rw [rootDeletionPoly_def, derivative_prod_one_add_C_mul_X]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [rootDeletionPoly_def]
  congr 1
  ext k
  simp [Finset.mem_erase, Finset.mem_compl]

private lemma sum_powersetCard_insert {M : Type*} [AddCommMonoid M] {n : ℕ}
    (j : ℕ) (F : Finset (Fin n) → M) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ i ∈ Iᶜ, F (insert i I) =
      (j + 1) • ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), F J := by
  have hlhs : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ i ∈ Iᶜ, F (insert i I) =
      ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).sigma (fun I ↦ Iᶜ),
        F (insert p.2 p.1) := by
    rw [Finset.sum_sigma']
  have hrhs : (j + 1) • ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), F J =
      ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).sigma (fun J ↦ J), F q.1 := by
    rw [Finset.sum_sigma, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hcard : J.card = j + 1 := (Finset.mem_powersetCard.mp hJ).2
    dsimp only
    rw [Finset.sum_const, hcard]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self p.2 p.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp₁ hp₂
    cases p₁ with | mk I₁ i₁ =>
    cases p₂ with | mk I₂ i₂ =>
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hins, rfl⟩
    have hI : I₁ = I₂ := by
      have := congr_arg (fun s : Finset (Fin n) ↦ s.erase i₁) hins
      simpa [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] using this
    subst hI
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hq
    refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_compl, Finset.mem_erase, not_and]
      exact ⟨by rw [Finset.card_erase_of_mem hq.2, hq.1]; lia, fun h _ ↦ h rfl⟩
    · simp [Finset.insert_erase hq.2]

/-- Fisk's iterated root-deletion differential recurrence over any commutative ring `R`: for all
`j : ℕ`,
`((j + 1 : ℕ) : R) * G_{j+1}(X) = ((n - j : ℕ) : R) * G_j(X) + (1 - X) * G_j'(X)`
(where both sides vanish identically whenever `j > n`). -/
theorem rootDeletionSum_succ_eq {n : ℕ} (r : Fin n → R) (j : ℕ) :
    C ((j + 1 : ℕ) : R) * rootDeletionSum r (j + 1) =
      C ((n - j : ℕ) : R) * rootDeletionSum r j + (1 - X) * (rootDeletionSum r j).derivative := by
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      C ((n - j : ℕ) : R) * (C (rootDeletionWeight r I) * rootDeletionPoly r I) +
        (1 - X) * (C (rootDeletionWeight r I) * rootDeletionPoly r I).derivative =
      ∑ i ∈ Iᶜ, C (rootDeletionWeight r (insert i I)) * rootDeletionPoly r (insert i I) := by
    intro I hI
    have hcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
    have hcompl_card : Iᶜ.card = n - j := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hsum_const : C ((n - j : ℕ) : R) * (C (rootDeletionWeight r I) * rootDeletionPoly r I) =
        ∑ _i ∈ Iᶜ, C (rootDeletionWeight r I) * rootDeletionPoly r I := by
      rw [Finset.sum_const, hcompl_card, nsmul_eq_mul, C_eq_natCast]
    have hderiv_term :
        (1 - X) * (C (rootDeletionWeight r I) * rootDeletionPoly r I).derivative =
          ∑ i ∈ Iᶜ, (1 - X) * (C (rootDeletionWeight r I) *
            (C (r i) * rootDeletionPoly r (insert i I))) := by
      rw [derivative_C_mul, derivative_rootDeletionPoly, Finset.mul_sum, Finset.mul_sum]
    rw [hsum_const, hderiv_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ I := Finset.mem_compl.mp hi
    rw [rootDeletionPoly_eq_mul_insert r hni, rootDeletionWeight_insert r hni, map_mul, map_add,
      map_one]
    ring
  have hsum : C ((n - j : ℕ) : R) * rootDeletionSum r j +
      (1 - X) * (rootDeletionSum r j).derivative =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ i ∈ Iᶜ, C (rootDeletionWeight r (insert i I)) * rootDeletionPoly r (insert i I) := by
    rw [rootDeletionSum_def, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum, sum_powersetCard_insert j (fun J ↦ C (rootDeletionWeight r J) * rootDeletionPoly r J),
    nsmul_eq_mul, C_eq_natCast, rootDeletionSum_def]

/-- First-step specialization (`j = 0`) of Fisk's root-deletion recurrence. -/
theorem rootDeletionSum_one_eq {n : ℕ} (r : Fin n → R) :
    rootDeletionSum r 1 =
      C (n : R) * rootDeletionPoly r ∅ + (1 - X) * (rootDeletionPoly r ∅).derivative := by
  simpa using rootDeletionSum_succ_eq r 0

/-- Second-step specialization (`j = 1`) of Fisk's root-deletion recurrence, valid for all `n`. -/
theorem two_mul_rootDeletionSum_two_eq {n : ℕ} (r : Fin n → R) :
    C (2 : R) * rootDeletionSum r 2 =
      C ((n - 1 : ℕ) : R) * rootDeletionSum r 1 + (1 - X) * (rootDeletionSum r 1).derivative := by
  have h := rootDeletionSum_succ_eq r 1
  simpa [Nat.cast_ofNat] using h


end Polynomial
