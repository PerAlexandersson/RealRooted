/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.TotalPositivity.Mao.CoefficientMinors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted local coefficient minors

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
Source: `Papers/arxiv_2608_29224/LocalCoefficients.lean`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace RealRooted.Mao

section Helpers

private theorem coeff_one_add_C_mul_X_of_ge_two (a : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    (1 + Polynomial.C a * Polynomial.X).coeff j = 0 := by
  have hj0 : j ≠ 0 := by lia
  have hj1 : 1 ≠ j := by lia
  simp [Polynomial.coeff_one, Polynomial.coeff_X, hj0, hj1]

private theorem coeff_one_add_C_mul_X_at (a : ℝ) :
    (1 + Polynomial.C a * Polynomial.X).coeff 0 = 1 ∧
      (1 + Polynomial.C a * Polynomial.X).coeff 1 = a ∧
      (1 + Polynomial.C a * Polynomial.X).coeff 2 = 0 ∧
      (1 + Polynomial.C a * Polynomial.X).coeff 3 = 0 :=
  ⟨by simp, by simp [Polynomial.coeff_one],
    coeff_one_add_C_mul_X_of_ge_two a (by lia),
    coeff_one_add_C_mul_X_of_ge_two a (by lia)⟩

private theorem coeff_rootDeletionFactor_eq_zero_of_lt {n : ℕ} (r : Fin n → ℝ)
    (S : Finset (Fin n)) {j : ℕ} (hj : S.card < j) :
    (rootDeletionFactor r S).coeff j = 0 := by
  classical
  induction S using Finset.induction generalizing j with
  | empty =>
    rw [rootDeletionFactor_empty]
    have hj0 : j ≠ 0 := by simp only [Finset.card_empty] at hj; lia
    simp [Polynomial.coeff_one, hj0]
  | insert a S ha ih =>
    rw [rootDeletionFactor_insert r ha, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
    by_cases hx1 : 2 ≤ x.1
    · rw [coeff_one_add_C_mul_X_of_ge_two (r a) hx1, zero_mul]
    · have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
      rw [ih (by lia), mul_zero]

private theorem rootDeletionFactor_singleton {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    rootDeletionFactor r {i} = 1 + Polynomial.C (r i) * Polynomial.X := by
  change rootDeletionFactor r (insert i ∅) = _
  rw [rootDeletionFactor_insert r (Finset.notMem_empty i),
    rootDeletionFactor_empty, mul_one]

private theorem rootDeletionFactor_pair {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    rootDeletionFactor r {i, j} =
      (1 + Polynomial.C (r i) * Polynomial.X) * (1 + Polynomial.C (r j) * Polynomial.X) := by
  rw [rootDeletionFactor_insert r (by simpa using hij), rootDeletionFactor_singleton]

private theorem rootDeletionFactor_triple {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootDeletionFactor r {i, j, k} =
      (1 + Polynomial.C (r i) * Polynomial.X) *
        ((1 + Polynomial.C (r j) * Polynomial.X) * (1 + Polynomial.C (r k) * Polynomial.X)) := by
  rw [rootDeletionFactor_insert r (by simp [hij, hik]), rootDeletionFactor_pair r hjk]

private theorem rootDeletionWeight_singleton {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    rootDeletionWeight r {i} = 1 + r i := by
  change rootDeletionWeight r (insert i ∅) = _
  rw [rootDeletionWeight_insert r (Finset.notMem_empty i),
    rootDeletionWeight_empty, mul_one]

private theorem rootDeletionWeight_pair {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    rootDeletionWeight r {i, j} = (1 + r i) * (1 + r j) := by
  rw [rootDeletionWeight_insert r (by simpa using hij), rootDeletionWeight_singleton]

private theorem coeff_one_mul_lin (a : ℝ) (p : ℝ[X]) :
    ((1 + Polynomial.C a * Polynomial.X) * p).coeff 0 = p.coeff 0 ∧
      ((1 + Polynomial.C a * Polynomial.X) * p).coeff 1 = p.coeff 1 + a * p.coeff 0 ∧
      ((1 + Polynomial.C a * Polynomial.X) * p).coeff 2 = p.coeff 2 + a * p.coeff 1 ∧
      ((1 + Polynomial.C a * Polynomial.X) * p).coeff 3 = p.coeff 3 + a * p.coeff 2 :=
  ⟨by simp [add_mul],
    by rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]; simp,
    by rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]; simp,
    by rw [add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]; simp⟩

private theorem coeff_rdf_empty {n : ℕ} (r : Fin n → ℝ) :
    (rootDeletionFactor r ∅).coeff 0 = 1 ∧
      (rootDeletionFactor r ∅).coeff 1 = 0 ∧
      (rootDeletionFactor r ∅).coeff 2 = 0 ∧
      (rootDeletionFactor r ∅).coeff 3 = 0 := by
  rw [rootDeletionFactor_empty]; simp [Polynomial.coeff_one]

private theorem coeff_rdf_singleton {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    (rootDeletionFactor r {i}).coeff 0 = 1 ∧
      (rootDeletionFactor r {i}).coeff 1 = r i ∧
      (rootDeletionFactor r {i}).coeff 2 = 0 ∧
      (rootDeletionFactor r {i}).coeff 3 = 0 := by
  rw [rootDeletionFactor_singleton]; exact coeff_one_add_C_mul_X_at (r i)

private theorem coeff_rdf_pair {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    (rootDeletionFactor r {i, j}).coeff 0 = 1 ∧
      (rootDeletionFactor r {i, j}).coeff 1 = r i + r j ∧
      (rootDeletionFactor r {i, j}).coeff 2 = r i * r j ∧
      (rootDeletionFactor r {i, j}).coeff 3 = 0 := by
  rw [rootDeletionFactor_pair r hij]
  have h := coeff_one_mul_lin (r i) (1 + Polynomial.C (r j) * Polynomial.X)
  have hj := coeff_one_add_C_mul_X_at (r j)
  refine ⟨by rw [h.1, hj.1], by rw [h.2.1, hj.1, hj.2.1]; ring,
    by rw [h.2.2.1, hj.2.1, hj.2.2.1]; ring, by rw [h.2.2.2, hj.2.2.1, hj.2.2.2]; ring⟩

private theorem coeff_rdf_triple {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (rootDeletionFactor r {i, j, k}).coeff 0 = 1 ∧
      (rootDeletionFactor r {i, j, k}).coeff 1 = r i + r j + r k ∧
      (rootDeletionFactor r {i, j, k}).coeff 2 = r i * r j + r i * r k + r j * r k ∧
      (rootDeletionFactor r {i, j, k}).coeff 3 = r i * r j * r k := by
  rw [rootDeletionFactor_triple r hij hik hjk]
  have h := coeff_one_mul_lin (r i)
    ((1 + Polynomial.C (r j) * Polynomial.X) * (1 + Polynomial.C (r k) * Polynomial.X))
  have hjk' := coeff_rdf_pair r hjk
  rw [rootDeletionFactor_pair r hjk] at hjk'
  refine ⟨by rw [h.1, hjk'.1], by rw [h.2.1, hjk'.1, hjk'.2.1]; ring,
    by rw [h.2.2.1, hjk'.2.1, hjk'.2.2.1]; ring,
    by rw [h.2.2.2, hjk'.2.2.1, hjk'.2.2.2]; ring⟩

private theorem coeffMinor_three_eval (p₀ p₁ p₂ : ℝ[X]) (k₀ k₁ k₂ : ℕ) :
    coeffMinor ![p₀, p₁, p₂] ![k₀, k₁, k₂] =
      p₀.coeff k₀ * p₁.coeff k₁ * p₂.coeff k₂ - p₀.coeff k₀ * p₁.coeff k₂ * p₂.coeff k₁ -
      p₀.coeff k₁ * p₁.coeff k₀ * p₂.coeff k₂ + p₀.coeff k₁ * p₁.coeff k₂ * p₂.coeff k₀ +
      p₀.coeff k₂ * p₁.coeff k₀ * p₂.coeff k₁ - p₀.coeff k₂ * p₁.coeff k₁ * p₂.coeff k₀ := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]

private theorem coeffMinor_shifted_012 (p₀ p₁ p₂ : ℝ[X]) :
    coeffMinor ![p₀, Polynomial.X * p₁, Polynomial.X ^ 2 * p₂] ![0, 1, 2] =
      p₀.coeff 0 * p₁.coeff 0 * p₂.coeff 0 := by
  rw [coeffMinor_three_eval]; simp [Polynomial.coeff_X_pow_mul']

private theorem coeffMinor_shifted_013 (p₀ p₁ p₂ : ℝ[X]) :
    coeffMinor ![p₀, Polynomial.X * p₁, Polynomial.X ^ 2 * p₂] ![0, 1, 3] =
      p₀.coeff 0 * p₁.coeff 0 * p₂.coeff 1 := by
  rw [coeffMinor_three_eval]; simp [Polynomial.coeff_X_pow_mul']

private theorem coeffMinor_shifted_023 (p₀ p₁ p₂ : ℝ[X]) :
    coeffMinor ![p₀, Polynomial.X * p₁, Polynomial.X ^ 2 * p₂] ![0, 2, 3] =
      p₀.coeff 0 * (p₁.coeff 1 * p₂.coeff 1 - p₁.coeff 2 * p₂.coeff 0) := by
  rw [coeffMinor_three_eval]; simp [Polynomial.coeff_X_pow_mul']; ring

private theorem coeffMinor_shifted_123 (p₀ p₁ p₂ : ℝ[X]) :
    coeffMinor ![p₀, Polynomial.X * p₁, Polynomial.X ^ 2 * p₂] ![1, 2, 3] =
      p₀.coeff 1 * (p₁.coeff 1 * p₂.coeff 1 - p₁.coeff 2 * p₂.coeff 0) -
      p₁.coeff 0 * (p₀.coeff 2 * p₂.coeff 1 - p₀.coeff 3 * p₂.coeff 0) := by
  rw [coeffMinor_three_eval]; simp [Polynomial.coeff_X_pow_mul']; ring

private theorem orderEmb_fin_three_eq_castLE (L : Fin 3 ↪o Fin 3) :
    L = Fin.castLEOrderEmb (le_refl 3) := by
  ext a
  have h01 : (L 0).1 < (L 1).1 := L.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (L 1).1 < (L 2).1 := L.strictMono (by decide : (1 : Fin 3) < 2)
  have h2 : (L 2).1 < 3 := (L 2).2
  fin_cases a <;> simp <;> lia

private theorem orderEmb_fin_three_fin_four_cases (L : Fin 3 ↪o Fin 4) :
    (fun a ↦ (L a).1) = ![0, 1, 2] ∨ (fun a ↦ (L a).1) = ![0, 1, 3] ∨
      (fun a ↦ (L a).1) = ![0, 2, 3] ∨ (fun a ↦ (L a).1) = ![1, 2, 3] := by
  have h01 : (L 0).1 < (L 1).1 := L.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : (L 1).1 < (L 2).1 := L.strictMono (by decide : (1 : Fin 3) < 2)
  have h2 : (L 2).1 < 4 := (L 2).2
  have hcases :
      ((L 0).1 = 0 ∧ (L 1).1 = 1 ∧ (L 2).1 = 2) ∨ ((L 0).1 = 0 ∧ (L 1).1 = 1 ∧ (L 2).1 = 3) ∨
      ((L 0).1 = 0 ∧ (L 1).1 = 2 ∧ (L 2).1 = 3) ∨ ((L 0).1 = 1 ∧ (L 1).1 = 2 ∧ (L 2).1 = 3) := by
    lia
  rcases hcases with ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩
  · left; funext a; fin_cases a <;> simp [h0, h1, h2']
  · right; left; funext a; fin_cases a <;> simp [h0, h1, h2']
  · right; right; left; funext a; fin_cases a <;> simp [h0, h1, h2']
  · right; right; right; funext a; fin_cases a <;> simp [h0, h1, h2']

private theorem strictMono_012 : StrictMono (![0, 1, 2] : Fin 3 → ℕ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

private theorem strictMono_consec_three (k : ℕ) : StrictMono (![k, k + 1, k + 2] : Fin 3 → ℕ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

end Helpers

/-! ### 1. First Summand Expansion (`D_K(f, x G_1, x f)`) -/

section FirstSummand

private theorem rootDeletionSum_one_eq_sum {n : ℕ} (r : Fin n → ℝ) :
    rootDeletionSum r 1 =
      ∑ i : Fin n, Polynomial.C (1 + r i) * rootDeletionPoly r {i} := by
  rw [rootDeletionSum_def]
  symm
  refine Finset.sum_bij (fun i _ ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩
  · intro _ _ _ _ h; exact Finset.singleton_injective h
  · intro I hI
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hI).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · intro i _; rw [rootDeletionWeight_singleton]

private theorem coeffMinor_first_local (a : ℝ) :
    coeffMinor ![1 + Polynomial.C a * Polynomial.X,
      Polynomial.C (1 + a) * Polynomial.X,
      Polynomial.X * (1 + Polynomial.C a * Polynomial.X)] ![0, 1, 2] = a * (1 + a) := by
  rw [coeffMinor_three_eval]
  simp [Polynomial.coeff_one]; ring

/-- Expansion of the first summand `D_K(f, x G_1, x f)` into a positive linear combination of
`3 × 3` Toeplitz minors of the single-root-deleted polynomials `f_i`. -/
theorem coeffMinor_first_summand_eq {n : ℕ} (r : Fin n → ℝ) (K : Fin 3 → ℕ) :
    coeffMinor ![rootDeletionPoly r ∅,
        Polynomial.X * rootDeletionSum r 1,
        Polynomial.X * rootDeletionPoly r ∅] K =
      ∑ i : Fin n, r i * (1 + r i) *
        ((upperToeplitz (rootDeletionPoly r {i}).coeff).submatrix
          ![0, 1, 2] K).det := by
  rw [rootDeletionSum_one_eq_sum, Finset.mul_sum, coeffMinor_three_sum_snd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfac : rootDeletionPoly r ∅ =
      (1 + Polynomial.C (r i) * Polynomial.X) * rootDeletionPoly r {i} :=
    rootDeletionPoly_eq_mul_insert r (Finset.notMem_empty i)
  let F : Fin 3 → ℝ[X] :=
    ![1 + Polynomial.C (r i) * Polynomial.X, Polynomial.C (1 + r i) * Polynomial.X,
      Polynomial.X * (1 + Polynomial.C (r i) * Polynomial.X)]
  have hvec :
      ![rootDeletionPoly r ∅,
        Polynomial.X * (Polynomial.C (1 + r i) * rootDeletionPoly r {i}),
        Polynomial.X * rootDeletionPoly r ∅] =
      fun a ↦ F a * rootDeletionPoly r {i} := by
    funext a; fin_cases a
    · exact hfac
    · change Polynomial.X * (Polynomial.C (1 + r i) * rootDeletionPoly r {i}) =
        Polynomial.C (1 + r i) * Polynomial.X * rootDeletionPoly r {i}; ring
    · change Polynomial.X * rootDeletionPoly r ∅ =
        Polynomial.X * (1 + Polynomial.C (r i) * Polynomial.X) * rootDeletionPoly r {i}
      rw [hfac]; ring
  have hdeg : ∀ a : Fin 3, ∀ j : ℕ, 3 ≤ j → (F a).coeff j = 0 := by
    intro a j hj; fin_cases a
    · exact coeff_one_add_C_mul_X_of_ge_two (r i) (by lia)
    · change (Polynomial.C (1 + r i) * Polynomial.X).coeff j = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]; simp [show 1 ≠ j by lia]
    · change (Polynomial.X * (1 + Polynomial.C (r i) * Polynomial.X)).coeff j = 0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by lia)
      rw [Polynomial.coeff_X_mul]; exact coeff_one_add_C_mul_X_of_ge_two (r i) (by lia)
  rw [hvec, coeffMinor_mul_eq_sum_fin hdeg (rootDeletionPoly r {i}) K,
    Finset.sum_eq_single (Fin.castLEOrderEmb (le_refl 3))]
  · have hidx : (fun a : Fin 3 ↦ (Fin.castLEOrderEmb (le_refl 3) a).1) = ![0, 1, 2] := by
      funext a; fin_cases a <;> rfl
    rw [hidx, coeffMinor_first_local]
  · intro L _ hL; exact (hL (orderEmb_fin_three_eq_castLE L)).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Nonnegativity of the first summand `D_K(f, x G_1, x f)` whenever all root parameters `r i`
are positive and the column tuple `K` is strictly increasing. -/
theorem coeffMinor_first_summand_nonneg {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {K : Fin 3 → ℕ} (hK : StrictMono K) :
    0 ≤ coeffMinor ![rootDeletionPoly r ∅,
      Polynomial.X * rootDeletionSum r 1,
      Polynomial.X * rootDeletionPoly r ∅] K := by
  rw [coeffMinor_first_summand_eq]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (by have := hr i; positivity) ?_
  exact rootDeletionPoly_upperToeplitz_minor_nonneg hr {i} _ _ strictMono_012 hK

end FirstSummand

/-! ### 2. General Weighted Local Coefficients `localPhi` -/

section LocalPhi

/-- Weight `μ_{|I|}` attached to a deletion subset `I` of cardinality `≤ 1`. -/
def localWeightV (μ₀ μ₁ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then μ₀ else μ₁

/-- Definitional equation for `localWeightV`. -/
theorem localWeightV_def (μ₀ μ₁ : ℝ) :
    localWeightV μ₀ μ₁ = fun k ↦ if k = 0 then μ₀ else μ₁ := by
  ext k; rw [localWeightV]

/-- Pointwise evaluation of `localWeightV`. -/
@[simp, grind =]
theorem localWeightV_apply (μ₀ μ₁ : ℝ) (k : ℕ) :
    localWeightV μ₀ μ₁ k = if k = 0 then μ₀ else μ₁ := by
  rw [localWeightV]

/-- Weight `ν_{|J|}` attached to a deletion subset `J` of cardinality `≤ 2`. -/
def localWeightQ (ν₀ ν₁ ν₂ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then ν₀ else if k = 1 then ν₁ else ν₂

/-- Definitional equation for `localWeightQ`. -/
theorem localWeightQ_def (ν₀ ν₁ ν₂ : ℝ) :
    localWeightQ ν₀ ν₁ ν₂ = fun k ↦ if k = 0 then ν₀ else if k = 1 then ν₁ else ν₂ := by
  ext k; rw [localWeightQ]

/-- Pointwise evaluation of `localWeightQ`. -/
@[simp, grind =]
theorem localWeightQ_apply (ν₀ ν₁ ν₂ : ℝ) (k : ℕ) :
    localWeightQ ν₀ ν₁ ν₂ k = if k = 0 then ν₀ else if k = 1 then ν₁ else ν₂ := by
  rw [localWeightQ]

/-- The weighted local coefficient `Φ_U(L)` aggregating all deletion pairs `(I, J)` with
`|I| ≤ 1`, `|J| ≤ 2`, and `I ∪ J = U`. -/
noncomputable def localPhi (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (U : Finset (Fin n)) (L : Fin 3 → ℕ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
      p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = U),
    localWeightV μ₀ μ₁ p.1.card * localWeightQ ν₀ ν₁ ν₂ p.2.card *
      rootDeletionWeight r p.1 * rootDeletionWeight r p.2 *
      coeffMinor ![rootDeletionFactor r U,
        Polynomial.X * rootDeletionFactor r (U \ p.1),
        Polynomial.X ^ 2 * rootDeletionFactor r (U \ p.2)] L

/-- Definitional equation for `localPhi`. -/
theorem localPhi_def (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (U : Finset (Fin n)) (L : Fin 3 → ℕ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r U L =
      ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
          p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = U),
        localWeightV μ₀ μ₁ p.1.card * localWeightQ ν₀ ν₁ ν₂ p.2.card *
          rootDeletionWeight r p.1 * rootDeletionWeight r p.2 *
          coeffMinor ![rootDeletionFactor r U,
            Polynomial.X * rootDeletionFactor r (U \ p.1),
            Polynomial.X ^ 2 * rootDeletionFactor r (U \ p.2)] L := by
  rw [localPhi]




private theorem fiber_empty {n : ℕ} :
    Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = ∅) =
      {(∅, ∅)} := by
  ext ⟨I, J⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq, Finset.union_eq_empty]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], by simp [h2], h1, h2⟩⟩

private theorem fiber_singleton {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = {i}) =
      {(∅, {i}), ({i}, ∅), ({i}, {i})} := by
  ext ⟨I, J⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨_, _, hU⟩ ↦ ?_, ?_⟩
  · rcases Finset.subset_singleton_iff.mp (hU ▸ Finset.subset_union_left) with rfl | rfl <;>
      rcases Finset.subset_singleton_iff.mp (hU ▸ Finset.subset_union_right) with rfl | rfl <;>
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem fiber_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = {i, j}) =
      {(∅, {i, j}), ({i}, {j}), ({i}, {i, j}), ({j}, {i}), ({j}, {i, j})} := by
  ext ⟨I, J⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hIc, _, hU⟩
    have hIsub : I ⊆ {i, j} := hU ▸ Finset.subset_union_left
    have hJsub : J ⊆ {i, j} := hU ▸ Finset.subset_union_right
    have hIcases : I = ∅ ∨ I = {i} ∨ I = {j} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hIc with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have ha : a ∈ ({i, j} : Finset (Fin n)) := hIsub (Finset.mem_singleton_self a)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> simp
    rcases hIcases with rfl | rfl | rfl
    · left; exact ⟨rfl, by simpa using hU⟩
    · have hjJ : j ∈ J := by
        have h := hU ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        simp only [Finset.mem_union, Finset.mem_singleton] at h; exact h.resolve_left hij.symm
      by_cases hiJ : i ∈ J
      · right; right; left; exact ⟨rfl, by ext x; have := @hJsub x; grind⟩
      · right; left; exact ⟨rfl, by ext x; have := @hJsub x; grind⟩
    · have hiJ : i ∈ J := by
        have h := hU ▸ Finset.mem_insert_self i {j}
        simp only [Finset.mem_union, Finset.mem_singleton] at h; exact h.resolve_left hij
      by_cases hjJ : j ∈ J
      · right; right; right; right; exact ⟨rfl, by ext x; have := @hJsub x; grind⟩
      · right; right; right; left; exact ⟨rfl, by ext x; have := @hJsub x; grind⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [Finset.card_pair hij]
    · simp
    · refine ⟨by simp, by simp [Finset.card_pair hij], by ext x; simp⟩
    · refine ⟨by simp, by simp, by ext x; simp [or_comm]⟩
    · refine ⟨by simp, by simp [Finset.card_pair hij], by ext x; simp⟩

private theorem fiber_triple {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = {i, j, k}) =
      {({i}, {j, k}), ({j}, {i, k}), ({k}, {i, j})} := by
  have hcard3 : ({i, j, k} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  ext ⟨I, J⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hIc, hJc, hU⟩
    have hle : (I ∪ J).card ≤ I.card + J.card := Finset.card_union_le I J
    rw [hU, hcard3] at hle
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show I.card = 1 by lia)
    have hJ2 : J.card = 2 := by lia
    have ha : a ∈ ({i, j, k} : Finset (Fin n)) := by rw [← hU]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha <;> rw [ha] at hU ⊢
    · left
      have hsub : ({j, k} : Finset (Fin n)) ⊆ J := fun x hx ↦ by
        have h : x ∈ ({i} ∪ J : Finset (Fin n)) := by rw [hU]; grind
        grind
      exact ⟨rfl, (Finset.eq_of_subset_of_card_le hsub (by rw [hJ2, Finset.card_pair hjk])).symm⟩
    · right; left
      have hsub : ({i, k} : Finset (Fin n)) ⊆ J := fun x hx ↦ by
        have h : x ∈ ({j} ∪ J : Finset (Fin n)) := by rw [hU]; grind
        grind
      exact ⟨rfl, (Finset.eq_of_subset_of_card_le hsub (by rw [hJ2, Finset.card_pair hik])).symm⟩
    · right; right
      have hsub : ({i, j} : Finset (Fin n)) ⊆ J := fun x hx ↦ by
        have h : x ∈ ({k} ∪ J : Finset (Fin n)) := by rw [hU]; grind
        grind
      exact ⟨rfl, (Finset.eq_of_subset_of_card_le hsub (by rw [hJ2, Finset.card_pair hij])).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨by simp, by simp [Finset.card_pair hjk], by ext x; grind⟩
    · refine ⟨by simp, by simp [Finset.card_pair hik], by ext x; grind⟩
    · refine ⟨by simp, by simp [Finset.card_pair hij], by ext x; grind⟩

private theorem localPhi_empty_eq (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (L : Fin 3 → ℕ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r ∅ L =
      μ₀ * ν₀ * coeffMinor ![rootDeletionFactor r ∅,
        Polynomial.X * rootDeletionFactor r ∅,
        Polynomial.X ^ 2 * rootDeletionFactor r ∅] L := by
  rw [localPhi_def, fiber_empty, Finset.sum_singleton]
  simp [rootDeletionWeight_empty]

private theorem localPhi_singleton_eq (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (i : Fin n) (L : Fin 3 → ℕ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i} L =
      μ₀ * ν₁ * (1 + r i) *
        coeffMinor ![rootDeletionFactor r {i},
          Polynomial.X * rootDeletionFactor r {i},
          Polynomial.X ^ 2 * rootDeletionFactor r ∅] L +
      μ₁ * ν₀ * (1 + r i) *
        coeffMinor ![rootDeletionFactor r {i},
          Polynomial.X * rootDeletionFactor r ∅,
          Polynomial.X ^ 2 * rootDeletionFactor r {i}] L +
      μ₁ * ν₁ * (1 + r i) * (1 + r i) *
        coeffMinor ![rootDeletionFactor r {i},
          Polynomial.X * rootDeletionFactor r ∅,
          Polynomial.X ^ 2 * rootDeletionFactor r ∅] L := by
  rw [localPhi_def, fiber_singleton, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [Finset.card_empty, Finset.card_singleton, localWeightV_apply, localWeightQ_apply,
    rootDeletionWeight_empty, rootDeletionWeight_singleton,
    Finset.sdiff_empty, Finset.sdiff_self]
  norm_num; ring

private theorem localPhi_pair_eq (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (L : Fin 3 → ℕ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j} L =
      μ₀ * ν₂ * ((1 + r i) * (1 + r j)) *
        coeffMinor ![rootDeletionFactor r {i, j},
          Polynomial.X * rootDeletionFactor r {i, j},
          Polynomial.X ^ 2 * rootDeletionFactor r ∅] L +
      μ₁ * ν₁ * (1 + r i) * (1 + r j) *
        coeffMinor ![rootDeletionFactor r {i, j},
          Polynomial.X * rootDeletionFactor r {j},
          Polynomial.X ^ 2 * rootDeletionFactor r {i}] L +
      μ₁ * ν₂ * (1 + r i) * ((1 + r i) * (1 + r j)) *
        coeffMinor ![rootDeletionFactor r {i, j},
          Polynomial.X * rootDeletionFactor r {j},
          Polynomial.X ^ 2 * rootDeletionFactor r ∅] L +
      μ₁ * ν₁ * (1 + r j) * (1 + r i) *
        coeffMinor ![rootDeletionFactor r {i, j},
          Polynomial.X * rootDeletionFactor r {i},
          Polynomial.X ^ 2 * rootDeletionFactor r {j}] L +
      μ₁ * ν₂ * (1 + r j) * ((1 + r i) * (1 + r j)) *
        coeffMinor ![rootDeletionFactor r {i, j},
          Polynomial.X * rootDeletionFactor r {i},
          Polynomial.X ^ 2 * rootDeletionFactor r ∅] L := by
  rw [localPhi_def, fiber_pair hij]
  have hs1 : ({i, j} : Finset (Fin n)) \ {i} = {j} := by ext x; grind
  have hs2 : ({i, j} : Finset (Fin n)) \ {j} = {i} := by ext x; grind
  have hne_ij : ({i} : Finset (Fin n)) ≠ {j} := fun h ↦ hij (Finset.singleton_injective h)
  have hne_j_ij : ({j} : Finset (Fin n)) ≠ {i, j} := by
    intro h; exact hij (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_insert_self i {j}))
  have hne_i_ij : ({i} : Finset (Fin n)) ≠ {i, j} := by
    intro h; exact hij.symm (Finset.mem_singleton.mp (h.symm ▸ by simp))
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hne_ij, hne_j_ij]),
    Finset.sum_insert (by simp [hne_ij]), Finset.sum_insert (by simp [hne_i_ij]),
    Finset.sum_singleton]
  simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hij, localWeightV_apply,
    localWeightQ_apply, rootDeletionWeight_empty, rootDeletionWeight_singleton,
    rootDeletionWeight_pair r hij, Finset.sdiff_empty, Finset.sdiff_self, hs1, hs2]
  norm_num; ring

private theorem localPhi_triple_eq (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (L : Fin 3 → ℕ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j, k} L =
      μ₁ * ν₂ * (1 + r i) * ((1 + r j) * (1 + r k)) *
        coeffMinor ![rootDeletionFactor r {i, j, k},
          Polynomial.X * rootDeletionFactor r {j, k},
          Polynomial.X ^ 2 * rootDeletionFactor r {i}] L +
      μ₁ * ν₂ * (1 + r j) * ((1 + r i) * (1 + r k)) *
        coeffMinor ![rootDeletionFactor r {i, j, k},
          Polynomial.X * rootDeletionFactor r {i, k},
          Polynomial.X ^ 2 * rootDeletionFactor r {j}] L +
      μ₁ * ν₂ * (1 + r k) * ((1 + r i) * (1 + r j)) *
        coeffMinor ![rootDeletionFactor r {i, j, k},
          Polynomial.X * rootDeletionFactor r {i, j},
          Polynomial.X ^ 2 * rootDeletionFactor r {k}] L := by
  rw [localPhi_def, fiber_triple hij hik hjk]
  have hne_ij : ({i} : Finset (Fin n)) ≠ {j} := fun h ↦ hij (Finset.singleton_injective h)
  have hne_ik : ({i} : Finset (Fin n)) ≠ {k} := fun h ↦ hik (Finset.singleton_injective h)
  have hne_jk : ({j} : Finset (Fin n)) ≠ {k} := fun h ↦ hjk (Finset.singleton_injective h)
  have hs_i : ({i, j, k} : Finset (Fin n)) \ {i} = {j, k} := by ext x; grind
  have hs_j : ({i, j, k} : Finset (Fin n)) \ {j} = {i, k} := by ext x; grind
  have hs_k : ({i, j, k} : Finset (Fin n)) \ {k} = {i, j} := by ext x; grind
  have hs_jk : ({i, j, k} : Finset (Fin n)) \ {j, k} = {i} := by ext x; grind
  have hs_ik : ({i, j, k} : Finset (Fin n)) \ {i, k} = {j} := by ext x; grind
  have hs_ij : ({i, j, k} : Finset (Fin n)) \ {i, j} = {k} := by ext x; grind
  rw [Finset.sum_insert (by simp [hne_ij, hne_ik]), Finset.sum_insert (by simp [hne_jk]),
    Finset.sum_singleton]
  simp only [Finset.card_singleton, Finset.card_pair hjk, Finset.card_pair hik,
    Finset.card_pair hij, localWeightV_apply, localWeightQ_apply, rootDeletionWeight_singleton,
    rootDeletionWeight_pair r hjk, rootDeletionWeight_pair r hik, rootDeletionWeight_pair r hij,
    hs_i, hs_j, hs_k, hs_jk, hs_ik, hs_ij]
  norm_num; ring

/-! #### Sixteen exact closed-form entries for `localPhi` -/

/-- Local coefficient `Φ_∅({0, 1, 2}) = μ₀ ν₀`. -/
theorem localPhi_empty_012 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r ∅ ![0, 1, 2] = μ₀ * ν₀ := by
  rw [localPhi_empty_eq, coeffMinor_shifted_012, (coeff_rdf_empty r).1]; ring

/-- Local coefficient `Φ_∅({0, 1, 3}) = 0`. -/
theorem localPhi_empty_013 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r ∅ ![0, 1, 3] = 0 := by
  rw [localPhi_empty_eq, coeffMinor_shifted_013, (coeff_rdf_empty r).1, (coeff_rdf_empty r).2.1]
  ring

/-- Local coefficient `Φ_∅({0, 2, 3}) = 0`. -/
theorem localPhi_empty_023 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r ∅ ![0, 2, 3] = 0 := by
  have h := coeff_rdf_empty r
  rw [localPhi_empty_eq, coeffMinor_shifted_023, h.1, h.2.1, h.2.2.1]; ring

/-- Local coefficient `Φ_∅({1, 2, 3}) = 0`. -/
theorem localPhi_empty_123 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r ∅ ![1, 2, 3] = 0 := by
  have h := coeff_rdf_empty r
  rw [localPhi_empty_eq, coeffMinor_shifted_123, h.1, h.2.1, h.2.2.1, h.2.2.2]; ring

/-- Local coefficient `Φ_{i}({0, 1, 2}) = (1 + r_i)(μ₀ ν₁ + μ₁ ν₀ + μ₁ ν₁ (1 + r_i))`. -/
theorem localPhi_singleton_012 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i} ![0, 1, 2] =
      (1 + r i) * (μ₀ * ν₁ + μ₁ * ν₀ + μ₁ * ν₁ * (1 + r i)) := by
  simp only [localPhi_singleton_eq, coeffMinor_shifted_012, coeff_rdf_empty, coeff_rdf_singleton]
  ring

/-- Local coefficient `Φ_{i}({0, 1, 3}) = μ₁ ν₀ r_i (1 + r_i)`. -/
theorem localPhi_singleton_013 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i} ![0, 1, 3] = μ₁ * ν₀ * r i * (1 + r i) := by
  simp only [localPhi_singleton_eq, coeffMinor_shifted_013, coeff_rdf_empty, coeff_rdf_singleton]
  ring

/-- Local coefficient `Φ_{i}({0, 2, 3}) = 0`. -/
theorem localPhi_singleton_023 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i} ![0, 2, 3] = 0 := by
  simp only [localPhi_singleton_eq, coeffMinor_shifted_023, coeff_rdf_empty, coeff_rdf_singleton]
  ring

/-- Local coefficient `Φ_{i}({1, 2, 3}) = 0`. -/
theorem localPhi_singleton_123 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i} ![1, 2, 3] = 0 := by
  simp only [localPhi_singleton_eq, coeffMinor_shifted_123, coeff_rdf_empty, coeff_rdf_singleton]
  ring

/-- Local coefficient
`Φ_{i, j}({0, 1, 2}) = (1 + r_i)(1 + r_j)(μ₀ ν₂ + 2 μ₁ ν₁ + μ₁ ν₂ (2 + r_i + r_j))`. -/
theorem localPhi_pair_012 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j} ![0, 1, 2] =
      (1 + r i) * (1 + r j) * (μ₀ * ν₂ + 2 * μ₁ * ν₁ + μ₁ * ν₂ * (2 + r i + r j)) := by
  simp only [localPhi_pair_eq _ _ _ _ _ r hij, coeffMinor_shifted_012, coeff_rdf_empty,
    coeff_rdf_singleton, coeff_rdf_pair r hij]
  ring

/-- Local coefficient `Φ_{i, j}({0, 1, 3}) = μ₁ ν₁ (1 + r_i)(1 + r_j)(r_i + r_j)`. -/
theorem localPhi_pair_013 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j} ![0, 1, 3] =
      μ₁ * ν₁ * (1 + r i) * (1 + r j) * (r i + r j) := by
  simp only [localPhi_pair_eq _ _ _ _ _ r hij, coeffMinor_shifted_013, coeff_rdf_empty,
    coeff_rdf_singleton, coeff_rdf_pair r hij]
  ring

/-- Local coefficient `Φ_{i, j}({0, 2, 3}) = (2 μ₁ ν₁ - μ₀ ν₂) r_i r_j (1 + r_i)(1 + r_j)`. -/
theorem localPhi_pair_023 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j} ![0, 2, 3] =
      (2 * μ₁ * ν₁ - μ₀ * ν₂) * r i * r j * (1 + r i) * (1 + r j) := by
  simp only [localPhi_pair_eq _ _ _ _ _ r hij, coeffMinor_shifted_023, coeff_rdf_empty,
    coeff_rdf_singleton, coeff_rdf_pair r hij]
  ring

/-- Local coefficient
`Φ_{i, j}({1, 2, 3}) = (μ₁ ν₁ - μ₀ ν₂) r_i r_j (r_i + r_j)(1 + r_i)(1 + r_j)`. -/
theorem localPhi_pair_123 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j} ![1, 2, 3] =
      (μ₁ * ν₁ - μ₀ * ν₂) * r i * r j * (r i + r j) * (1 + r i) * (1 + r j) := by
  simp only [localPhi_pair_eq _ _ _ _ _ r hij, coeffMinor_shifted_123, coeff_rdf_empty,
    coeff_rdf_singleton, coeff_rdf_pair r hij]
  ring

/-- Local coefficient `Φ_{i, j, k}({0, 1, 2}) = 3 μ₁ ν₂ (1 + r_i)(1 + r_j)(1 + r_k)`. -/
theorem localPhi_triple_012 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j, k} ![0, 1, 2] =
      3 * μ₁ * ν₂ * (1 + r i) * (1 + r j) * (1 + r k) := by
  simp only [localPhi_triple_eq _ _ _ _ _ r hij hik hjk, coeffMinor_shifted_012,
    coeff_rdf_singleton, coeff_rdf_pair r hjk, coeff_rdf_pair r hik, coeff_rdf_pair r hij,
    coeff_rdf_triple r hij hik hjk]
  ring

/-- Local coefficient
`Φ_{i, j, k}({0, 1, 3}) = μ₁ ν₂ (1 + r_i)(1 + r_j)(1 + r_k)(r_i + r_j + r_k)`. -/
theorem localPhi_triple_013 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j, k} ![0, 1, 3] =
      μ₁ * ν₂ * (1 + r i) * (1 + r j) * (1 + r k) * (r i + r j + r k) := by
  simp only [localPhi_triple_eq _ _ _ _ _ r hij hik hjk, coeffMinor_shifted_013,
    coeff_rdf_singleton, coeff_rdf_pair r hjk, coeff_rdf_pair r hik, coeff_rdf_pair r hij,
    coeff_rdf_triple r hij hik hjk]
  ring

/-- Local coefficient
`Φ_{i, j, k}({0, 2, 3}) = μ₁ ν₂ (1 + r_i)(1 + r_j)(1 + r_k)(r_i r_j + r_i r_k + r_j r_k)`. -/
theorem localPhi_triple_023 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j, k} ![0, 2, 3] =
      μ₁ * ν₂ * (1 + r i) * (1 + r j) * (1 + r k) * (r i * r j + r i * r k + r j * r k) := by
  simp only [localPhi_triple_eq _ _ _ _ _ r hij hik hjk, coeffMinor_shifted_023,
    coeff_rdf_singleton, coeff_rdf_pair r hjk, coeff_rdf_pair r hik, coeff_rdf_pair r hij,
    coeff_rdf_triple r hij hik hjk]
  ring

/-- Local coefficient `Φ_{i, j, k}({1, 2, 3}) = 3 μ₁ ν₂ (1 + r_i)(1 + r_j)(1 + r_k) r_i r_j r_k`. -/
theorem localPhi_triple_123 (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r {i, j, k} ![1, 2, 3] =
      3 * μ₁ * ν₂ * (1 + r i) * (1 + r j) * (1 + r k) * r i * r j * r k := by
  simp only [localPhi_triple_eq _ _ _ _ _ r hij hik hjk, coeffMinor_shifted_123,
    coeff_rdf_singleton, coeff_rdf_pair r hjk, coeff_rdf_pair r hik, coeff_rdf_pair r hij,
    coeff_rdf_triple r hij hik hjk]
  ring

/-! #### Eulerian local coefficient table (Table 1 and Appendix A) -/

































/-- General nonnegativity of all local coefficients `Φ_U(L)` for `|U| ≤ 3` and
`L : Fin 3 ↪o Fin 4` under nonnegativity of the weights and the log-concavity-type condition
`μ₀ ν₂ ≤ μ₁ ν₁`. -/
theorem localPhi_nonneg {μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ} {n : ℕ} {r : Fin n → ℝ}
    {U : Finset (Fin n)} (hU : U.card ≤ 3) (L : Fin 3 ↪o Fin 4)
    (hr : ∀ i, 0 < r i) (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hν₀ : 0 ≤ ν₀) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hlog : μ₀ * ν₂ ≤ μ₁ * ν₁) :
    0 ≤ localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r U (fun a ↦ (L a).1) := by
  have hL := orderEmb_fin_three_fin_four_cases L
  have hcard : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by lia
  rcases hcard with h0 | h1 | h2 | h3
  · obtain rfl := Finset.card_eq_zero.mp h0
    rcases hL with hL | hL | hL | hL <;> rw [hL]
    · rw [localPhi_empty_012]; positivity
    · rw [localPhi_empty_013]
    · rw [localPhi_empty_023]
    · rw [localPhi_empty_123]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hi := hr i
    rcases hL with hL | hL | hL | hL <;> rw [hL]
    · rw [localPhi_singleton_012]; positivity
    · rw [localPhi_singleton_013]; positivity
    · rw [localPhi_singleton_023]
    · rw [localPhi_singleton_123]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    have hi := hr i; have hj := hr j
    have hdiff1 : 0 ≤ μ₁ * ν₁ - μ₀ * ν₂ := sub_nonneg.mpr hlog
    have hdiff2 : 0 ≤ 2 * μ₁ * ν₁ - μ₀ * ν₂ := by nlinarith
    rcases hL with hL | hL | hL | hL <;> rw [hL]
    · rw [localPhi_pair_012 _ _ _ _ _ r hij]; positivity
    · rw [localPhi_pair_013 _ _ _ _ _ r hij]; positivity
    · rw [localPhi_pair_023 _ _ _ _ _ r hij]; positivity
    · rw [localPhi_pair_123 _ _ _ _ _ r hij]; positivity
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp h3
    have hi := hr i; have hj := hr j; have hk := hr k
    rcases hL with hL | hL | hL | hL <;> rw [hL]
    · rw [localPhi_triple_012 _ _ _ _ _ r hij hik hjk]; positivity
    · rw [localPhi_triple_013 _ _ _ _ _ r hij hik hjk]; positivity
    · rw [localPhi_triple_023 _ _ _ _ _ r hij hik hjk]; positivity
    · rw [localPhi_triple_123 _ _ _ _ _ r hij hik hjk]; positivity

end LocalPhi

/-! ### 3. General Cauchy–Binet Grouping and Strict Positivity -/

section SecondSummand

private theorem weightedV_eq_sum (μ₀ μ₁ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    Polynomial.C μ₀ * rootDeletionPoly r ∅ +
        Polynomial.C μ₁ * rootDeletionSum r 1 =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card ≤ 1),
        Polynomial.C (localWeightV μ₀ μ₁ I.card * rootDeletionWeight r I) *
          rootDeletionPoly r I := by
  have hsplit :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card ≤ 1) =
        (Finset.univ : Finset (Fin n)).powersetCard 0 ∪
          (Finset.univ : Finset (Fin n)).powersetCard 1 := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    lia
  have hdisj : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard 0)
      ((Finset.univ : Finset (Fin n)).powersetCard 1) :=
    Finset.disjoint_left.mpr fun I h0 h1 ↦ by
      have := (Finset.mem_powersetCard.mp h0).2; have := (Finset.mem_powersetCard.mp h1).2; lia
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.powersetCard_zero, Finset.sum_singleton]; simp [rootDeletionWeight_empty]
  · rw [rootDeletionSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    simp [(Finset.mem_powersetCard.mp hI).2, map_mul, mul_assoc]

private theorem weightedQ_eq_sum (ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    Polynomial.C ν₀ * rootDeletionPoly r ∅ +
        Polynomial.C ν₁ * rootDeletionSum r 1 +
        Polynomial.C ν₂ * rootDeletionSum r 2 =
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ J.card ≤ 2),
        Polynomial.C (localWeightQ ν₀ ν₁ ν₂ J.card * rootDeletionWeight r J) *
          rootDeletionPoly r J := by
  have hsplit :
      (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ J.card ≤ 2) =
        ((Finset.univ : Finset (Fin n)).powersetCard 0 ∪
          (Finset.univ : Finset (Fin n)).powersetCard 1) ∪
          (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    lia
  have hdisj01 : Disjoint ((Finset.univ : Finset (Fin n)).powersetCard 0)
      ((Finset.univ : Finset (Fin n)).powersetCard 1) :=
    Finset.disjoint_left.mpr fun J h0 h1 ↦ by
      have := (Finset.mem_powersetCard.mp h0).2; have := (Finset.mem_powersetCard.mp h1).2; lia
  have hdisj012 : Disjoint
      ((Finset.univ : Finset (Fin n)).powersetCard 0 ∪
        (Finset.univ : Finset (Fin n)).powersetCard 1)
      ((Finset.univ : Finset (Fin n)).powersetCard 2) :=
    Finset.disjoint_left.mpr fun J h01 h2 ↦ by
      have := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_powersetCard.mp h0).2; lia
      · have := (Finset.mem_powersetCard.mp h1).2; lia
  rw [hsplit, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  congr 1
  · congr 1
    · rw [Finset.powersetCard_zero, Finset.sum_singleton]
      simp [rootDeletionWeight_empty]
    · rw [rootDeletionSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      simp [(Finset.mem_powersetCard.mp hJ).2, map_mul, mul_assoc]
  · rw [rootDeletionSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    simp [(Finset.mem_powersetCard.mp hJ).2, map_mul, mul_assoc]

private theorem coeffMinor_pair_cauchy_binet {n : ℕ} (r : Fin n → ℝ)
    {I J : Finset (Fin n)} (hI : I.card ≤ 1) (hJ : J.card ≤ 2) (K : Fin 3 → ℕ) :
    coeffMinor ![rootDeletionPoly r ∅,
        Polynomial.X * rootDeletionPoly r I,
        Polynomial.X ^ 2 * rootDeletionPoly r J] K =
      ∑ L : Fin 3 ↪o Fin 4,
        coeffMinor ![rootDeletionFactor r (I ∪ J),
          Polynomial.X * rootDeletionFactor r ((I ∪ J) \ I),
          Polynomial.X ^ 2 * rootDeletionFactor r ((I ∪ J) \ J)]
          (fun a ↦ (L a).1) *
        ((upperToeplitz (rootDeletionPoly r (I ∪ J)).coeff).submatrix
          (fun a ↦ (L a).1) K).det := by
  let U := I ∪ J
  let F : Fin 3 → ℝ[X] :=
    ![rootDeletionFactor r U,
      Polynomial.X * rootDeletionFactor r (U \ I),
      Polynomial.X ^ 2 * rootDeletionFactor r (U \ J)]
  have hvec :
      ![rootDeletionPoly r ∅,
        Polynomial.X * rootDeletionPoly r I,
        Polynomial.X ^ 2 * rootDeletionPoly r J] =
      fun a ↦ F a * rootDeletionPoly r U := by
    funext a; fin_cases a
    · change rootDeletionPoly r ∅ =
        rootDeletionFactor r U * rootDeletionPoly r U
      rw [mul_comm, rootDeletionPoly_mul_rootDeletionFactor]
    · change Polynomial.X * rootDeletionPoly r I =
        Polynomial.X * rootDeletionFactor r (U \ I) * rootDeletionPoly r U
      rw [rootDeletionPoly_eq_mul_of_subset r (U := U) Finset.subset_union_left]; ring
    · change Polynomial.X ^ 2 * rootDeletionPoly r J =
        Polynomial.X ^ 2 * rootDeletionFactor r (U \ J) *
          rootDeletionPoly r U
      rw [rootDeletionPoly_eq_mul_of_subset r (U := U) Finset.subset_union_right]; ring
  have hdeg : ∀ a : Fin 3, ∀ j : ℕ, 4 ≤ j → (F a).coeff j = 0 := by
    intro a j hj; fin_cases a
    · have hUc : U.card ≤ 3 := le_trans (Finset.card_union_le I J) (by lia)
      exact coeff_rootDeletionFactor_eq_zero_of_lt r U (by lia)
    · change (Polynomial.X * rootDeletionFactor r (U \ I)).coeff j = 0
      have hc : (U \ I).card ≤ 2 :=
        le_trans (Finset.card_le_card fun x hx ↦ by grind) hJ
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by lia)
      rw [Polynomial.coeff_X_mul]; exact coeff_rootDeletionFactor_eq_zero_of_lt r (U \ I) (by lia)
    · change (Polynomial.X ^ 2 * rootDeletionFactor r (U \ J)).coeff j = 0
      have hc : (U \ J).card ≤ 1 :=
        le_trans (Finset.card_le_card fun x hx ↦ by grind) hI
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by lia)
      rw [Polynomial.coeff_X_pow_mul]
      exact coeff_rootDeletionFactor_eq_zero_of_lt r (U \ J) (by lia)
  rw [hvec, coeffMinor_mul_eq_sum_fin hdeg (rootDeletionPoly r U) K]

/-- General Cauchy–Binet grouping of `D_K(f, x V, x^2 Q)` into local coefficients `Φ_U(L)` times
`3 × 3` Toeplitz minors `det T_{f_U}(L, K)`. -/
theorem coeffMinor_second_summand_eq (μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ) {n : ℕ} (r : Fin n → ℝ)
    (K : Fin 3 → ℕ) :
    coeffMinor ![rootDeletionPoly r ∅,
        Polynomial.X * (Polynomial.C μ₀ * rootDeletionPoly r ∅ +
          Polynomial.C μ₁ * rootDeletionSum r 1),
        Polynomial.X ^ 2 * (Polynomial.C ν₀ * rootDeletionPoly r ∅ +
          Polynomial.C ν₁ * rootDeletionSum r 1 +
          Polynomial.C ν₂ * rootDeletionSum r 2)] K =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ U.card ≤ 3),
        ∑ L : Fin 3 ↪o Fin 4,
          localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r U (fun a ↦ (L a).1) *
            ((upperToeplitz (rootDeletionPoly r U).coeff).submatrix
              (fun a ↦ (L a).1) K).det := by
  let S₁ := (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card ≤ 1)
  let S₂ := (Finset.univ : Finset (Finset (Fin n))).filter (fun J ↦ J.card ≤ 2)
  rw [weightedV_eq_sum, weightedQ_eq_sum, Finset.mul_sum, Finset.mul_sum,
    coeffMinor_three_sum_snd]
  have hinner :
      ∑ I ∈ S₁, coeffMinor ![rootDeletionPoly r ∅,
          Polynomial.X * (Polynomial.C (localWeightV μ₀ μ₁ I.card *
            rootDeletionWeight r I) * rootDeletionPoly r I),
          ∑ J ∈ S₂, Polynomial.X ^ 2 * (Polynomial.C (localWeightQ ν₀ ν₁ ν₂ J.card *
            rootDeletionWeight r J) * rootDeletionPoly r J)] K =
      ∑ p ∈ S₁ ×ˢ S₂,
        localWeightV μ₀ μ₁ p.1.card * localWeightQ ν₀ ν₁ ν₂ p.2.card *
          rootDeletionWeight r p.1 * rootDeletionWeight r p.2 *
          coeffMinor ![rootDeletionPoly r ∅,
            Polynomial.X * rootDeletionPoly r p.1,
            Polynomial.X ^ 2 * rootDeletionPoly r p.2] K := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [coeffMinor_three_sum_thd]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have h1 : Polynomial.X * (Polynomial.C (localWeightV μ₀ μ₁ I.card *
        rootDeletionWeight r I) * rootDeletionPoly r I) =
        Polynomial.C (localWeightV μ₀ μ₁ I.card * rootDeletionWeight r I) *
          (Polynomial.X * rootDeletionPoly r I) := by ring
    have h2 : Polynomial.X ^ 2 * (Polynomial.C (localWeightQ ν₀ ν₁ ν₂ J.card *
        rootDeletionWeight r J) * rootDeletionPoly r J) =
        Polynomial.C (localWeightQ ν₀ ν₁ ν₂ J.card * rootDeletionWeight r J) *
          (Polynomial.X ^ 2 * rootDeletionPoly r J) := by ring
    rw [h1, h2, coeffMinor_three_C_mul_snd, coeffMinor_three_C_mul_thd]; ring
  rw [hinner]
  have hmaps : ∀ p ∈ S₁ ×ˢ S₂,
      p.1 ∪ p.2 ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ U.card ≤ 3) := by
    intro p hp
    have hp1 : p.1.card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hp2 : p.2.card ≤ 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Finset.card_union_le p.1 p.2) (by lia)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hfilt : (S₁ ×ˢ S₂).filter (fun p ↦ p.1 ∪ p.2 = U) =
      Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = U) := by
    ext ⟨I, J⟩; simp [S₁, S₂, and_assoc]
  rw [hfilt]
  calc
    ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
        p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = U),
        localWeightV μ₀ μ₁ p.1.card * localWeightQ ν₀ ν₁ ν₂ p.2.card *
          rootDeletionWeight r p.1 * rootDeletionWeight r p.2 *
          coeffMinor ![rootDeletionPoly r ∅,
            Polynomial.X * rootDeletionPoly r p.1,
            Polynomial.X ^ 2 * rootDeletionPoly r p.2] K
      = ∑ p ∈ Finset.univ.filter (fun p : Finset (Fin n) × Finset (Fin n) ↦
          p.1.card ≤ 1 ∧ p.2.card ≤ 2 ∧ p.1 ∪ p.2 = U),
          ∑ L : Fin 3 ↪o Fin 4,
            localWeightV μ₀ μ₁ p.1.card * localWeightQ ν₀ ν₁ ν₂ p.2.card *
              rootDeletionWeight r p.1 * rootDeletionWeight r p.2 *
              coeffMinor ![rootDeletionFactor r U,
                Polynomial.X * rootDeletionFactor r (U \ p.1),
                Polynomial.X ^ 2 * rootDeletionFactor r (U \ p.2)] (fun a ↦ (L a).1) *
              ((upperToeplitz (rootDeletionPoly r U).coeff).submatrix
                (fun a ↦ (L a).1) K).det := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hI, hJ, hU⟩ := Finset.mem_filter.mp hp
          rw [coeffMinor_pair_cauchy_binet r hI hJ K, hU, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L _ ↦ ?_; ring
    _ = ∑ L : Fin 3 ↪o Fin 4,
          localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r U (fun a ↦ (L a).1) *
            ((upperToeplitz (rootDeletionPoly r U).coeff).submatrix
              (fun a ↦ (L a).1) K).det := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ ↦ ?_
          rw [localPhi_def, Finset.sum_mul]

/-- Strict positivity of the contiguous `3 × 3` second-summand minor
`D_{k, k+1, k+2}(f, x V, x^2 Q)` for `k ≤ n` under positive root parameters `r i > 0`,
`μ₀ > 0`, `ν₀ > 0`, nonnegative remaining weights, and `μ₀ ν₂ ≤ μ₁ ν₁`. -/
theorem coeffMinor_second_summand_pos {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {μ₀ μ₁ ν₀ ν₁ ν₂ : ℝ} (hμ₀ : 0 < μ₀) (hμ₁ : 0 ≤ μ₁)
    (hν₀ : 0 < ν₀) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hlog : μ₀ * ν₂ ≤ μ₁ * ν₁)
    {k : ℕ} (hk : k ≤ n) :
    0 < coeffMinor ![rootDeletionPoly r ∅,
      Polynomial.X * (Polynomial.C μ₀ * rootDeletionPoly r ∅ +
        Polynomial.C μ₁ * rootDeletionSum r 1),
      Polynomial.X ^ 2 * (Polynomial.C ν₀ * rootDeletionPoly r ∅ +
        Polynomial.C ν₁ * rootDeletionSum r 1 +
        Polynomial.C ν₂ * rootDeletionSum r 2)] ![k, k + 1, k + 2] := by
  rw [coeffMinor_second_summand_eq]
  have hterm_nonneg :
      ∀ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ U.card ≤ 3),
        ∀ L : Fin 3 ↪o Fin 4,
          0 ≤ localPhi μ₀ μ₁ ν₀ ν₁ ν₂ r U (fun a ↦ (L a).1) *
            ((upperToeplitz (rootDeletionPoly r U).coeff).submatrix
              (fun a ↦ (L a).1) ![k, k + 1, k + 2]).det := by
    intro U hU L
    refine mul_nonneg
      (localPhi_nonneg (Finset.mem_filter.mp hU).2 L hr hμ₀.le hμ₁ hν₀.le hν₁ hν₂ hlog) ?_
    exact rootDeletionPoly_upperToeplitz_minor_nonneg hr U _ _
      (fun _ _ hab ↦ L.strictMono hab) (strictMono_consec_three k)
  refine Finset.sum_pos' (fun U hU ↦ Finset.sum_nonneg fun L _ ↦ hterm_nonneg U hU L) ?_
  have hempty : (∅ : Finset (Fin n)) ∈
      (Finset.univ : Finset (Finset (Fin n))).filter (fun U ↦ U.card ≤ 3) := by simp
  refine ⟨∅, hempty, Finset.sum_pos' (fun L _ ↦ hterm_nonneg ∅ hempty L) ?_⟩
  let L₀ : Fin 3 ↪o Fin 4 := Fin.castLEOrderEmb (by lia : 3 ≤ 4)
  refine ⟨L₀, Finset.mem_univ L₀, ?_⟩
  have hL₀ : (fun a : Fin 3 ↦ (L₀ a).1) = ![0, 1, 2] := by funext a; fin_cases a <;> rfl
  rw [hL₀, localPhi_empty_012, rootDeletionPoly_empty]
  exact mul_pos (mul_pos hμ₀ hν₀) (det_upperToeplitz_rect_three_pos hr hk)

end SecondSummand


end RealRooted.Mao
