/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedSchur
public import RealRooted.Toeplitz.LaurentSection
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Subset exponential sums for banded Toeplitz determinants

We expand the rectangular bialternant by the subset of variables assigned to its
first `r` columns. The resulting coefficients are ratios of restricted Vandermonde
determinants. This gives a finite exponential sum for every section size, with
bases `(-a) * ∏ i ∈ I, α i`, where `α` lists the negative reciprocal inverse roots.

This is the determinant form of the modified Widom expansion in Alexandersson,
*Schur polynomials, banded Toeplitz matrices and Widom's formula*,
arXiv:1208.5607v1, Theorem 6. The cross-difference product evaluation of the
coefficients is a separate algebraic step. Their nonvanishing is proved below;
see issue #2529.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Toeplitz

/-- The subset of variables assigned to the first `r` columns by a permutation. -/
def widomSubset {N : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  (univ.filter fun i => i.val < r).image σ

/-- The coefficient of a subset product in the rectangular bialternant expansion.
Its numerator keeps the first `r` columns on rows in `I`, and the remaining columns
on rows outside `I`. For distinct variables the denominator is nonzero. -/
def widomCoefficient {K : Type*} [Field K] {N : ℕ}
    (r : ℕ) (α : Fin N → K) (I : Finset (Fin N)) : K :=
  (Matrix.of fun i j : Fin N =>
    if (j.val < r ↔ i ∈ I) then α i ^ (N - 1 - j.val) else 0).det /
      (Matrix.of fun i j : Fin N => α i ^ (N - 1 - j.val)).det

private theorem widomSubset_eq_iff {N r : ℕ} (σ : Equiv.Perm (Fin N))
    (I : Finset (Fin N)) :
    widomSubset r σ = I ↔ ∀ j : Fin N, j.val < r ↔ σ j ∈ I := by
  classical
  constructor
  · intro h j
    rw [← h]
    simp only [widomSubset, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      exact ⟨j, hj, rfl⟩
    · rintro ⟨i, hi, hij⟩
      exact σ.injective hij ▸ hi
  · intro h
    ext i
    simp only [widomSubset, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (h j).mp hj
    · intro hi
      exact ⟨σ.symm i, (h _).mpr (by simpa only [Equiv.apply_symm_apply] using hi),
        σ.apply_symm_apply i⟩

/-- The chosen variables always form an `r`-element subset when `r ≤ N`. -/
theorem card_widomSubset {N r : ℕ} (hr : r ≤ N) (σ : Equiv.Perm (Fin N)) :
    (widomSubset r σ).card = r := by
  classical
  rw [widomSubset, card_image_of_injective _ σ.injective]
  have he : (univ.filter fun i : Fin N => i.val < r) =
      univ.map (Fin.castLEEmb hr) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [he, card_map, card_univ, Fintype.card_fin]

private theorem restricted_vandermonde_eq_sum {K : Type*} [Field K] {N : ℕ}
    (r : ℕ) (α : Fin N → K) (I : Finset (Fin N)) :
    (Matrix.of fun i j : Fin N =>
      if (j.val < r ↔ i ∈ I) then α i ^ (N - 1 - j.val) else 0).det =
    ∑ σ : Equiv.Perm (Fin N) with widomSubset r σ = I,
      (Equiv.Perm.sign σ : K) * ∏ j, α (σ j) ^ (N - 1 - j.val) := by
  classical
  rw [Matrix.det_apply, sum_filter]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, Fintype.prod_ite_zero, ← widomSubset_eq_iff,
    Units.smul_def, zsmul_eq_mul]
  split_ifs <;> simp only [mul_zero]

private theorem det_rectangular_alternant_eq_sum {K : Type*} [Field K]
    {N r : ℕ} (hr : r ≤ N) (α : Fin N → K) (n : ℕ) :
    (Matrix.of fun i j : Fin N =>
      α i ^ ((if j.val < r then n else 0) + (N - 1 - j.val))).det =
    ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
      (Matrix.of fun i j : Fin N =>
        if (j.val < r ↔ i ∈ I) then α i ^ (N - 1 - j.val) else 0).det *
          (∏ i ∈ I, α i) ^ n := by
  classical
  have hprod (σ : Equiv.Perm (Fin N)) :
      (∏ j, α (σ j) ^ ((if j.val < r then n else 0) + (N - 1 - j.val))) =
      (∏ j, α (σ j) ^ (N - 1 - j.val)) *
        (∏ i ∈ widomSubset r σ, α i) ^ n := by
    simp only [pow_add, prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [widomSubset, prod_image (fun _ _ _ _ h => σ.injective h), ← prod_pow]
    rw [prod_filter]
    apply prod_congr rfl
    intro j _
    split_ifs <;> simp only [pow_zero]
  simp_rw [restricted_vandermonde_eq_sum, sum_mul]
  have he : ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
      ∑ σ : Equiv.Perm (Fin N) with widomSubset r σ = I,
        ((Equiv.Perm.sign σ : K) * ∏ j, α (σ j) ^ (N - 1 - j.val)) *
          (∏ i ∈ I, α i) ^ n =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
      ∑ σ : Equiv.Perm (Fin N) with widomSubset r σ = I,
        ((Equiv.Perm.sign σ : K) * ∏ j, α (σ j) ^ (N - 1 - j.val)) *
          (∏ i ∈ widomSubset r σ, α i) ^ n := by
    refine sum_congr rfl fun I _ => sum_congr rfl fun σ hσ => ?_
    rw [(mem_filter.mp hσ).2]
  rw [he, sum_fiberwise_of_maps_to (g := widomSubset r)
    (fun σ (_ : σ ∈ univ) => mem_powersetCard.mpr
      ⟨subset_univ _, card_widomSubset hr σ⟩)]
  rw [Matrix.det_apply]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply]
  rw [hprod]
  simp only [Units.smul_def, zsmul_eq_mul, mul_assoc]

/-- A descending-power Vandermonde matrix is nonsingular for distinct variables. -/
theorem det_vandermonde_desc_ne_zero {K : Type*} [Field K] {N : ℕ}
    (α : Fin N → K) (hinj : Function.Injective α) :
    (Matrix.of fun i j : Fin N => α i ^ (N - 1 - j.val)).det ≠ 0 := by
  have he : (Matrix.of fun i j : Fin N => α i ^ (N - 1 - j.val)) =
      (Matrix.vandermonde α).submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.vandermonde_apply,
      id_eq, Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  rw [he, Matrix.det_permute']
  exact mul_ne_zero
    ((Equiv.Perm.sign Fin.revPerm).isUnit.map (Int.castRingHom K)).ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)

private theorem det_restricted_vandermonde_ne_zero {K : Type*} [Field K] {r s : ℕ}
    (α : Fin (r + s) → K) (hinj : Function.Injective α) (hz : ∀ i, α i ≠ 0)
    (I : Finset (Fin (r + s))) (hI : I.card = r) :
    (Matrix.of fun i j : Fin (r + s) =>
      if (j.val < r ↔ i ∈ I) then α i ^ (r + s - 1 - j.val) else 0).det ≠ 0 := by
  classical
  have hc : Fintype.card {i : Fin (r + s) // i ∉ I} = s := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hp : Fintype.card {i : Fin (r + s) // i ∈ I} = r := by
      simpa only [Fintype.card_coe] using hI
    rw [hp]
    lia
  let eI : Fin r ≃ {i : Fin (r + s) // i ∈ I} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin, Fintype.card_coe] using hI.symm)
  let eC : Fin s ≃ {i : Fin (r + s) // i ∉ I} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using hc.symm)
  let e := (Equiv.sumCongr eI eC).trans (Equiv.sumCompl (fun i => i ∈ I))
  let M : Matrix (Fin (r + s)) (Fin (r + s)) K := Matrix.of fun i j =>
    if (j.val < r ↔ i ∈ I) then α i ^ (r + s - 1 - j.val) else 0
  let A : Matrix (Fin r) (Fin r) K := Matrix.of fun i j =>
    α (eI i) ^ s * α (eI i) ^ (r - 1 - j.val)
  let D : Matrix (Fin s) (Fin s) K := Matrix.of fun i j =>
    α (eC i) ^ (s - 1 - j.val)
  have hblock : M.submatrix e finSumFinEquiv = Matrix.fromBlocks A 0 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hj : r + s - 1 - j.val = s + (r - 1 - j.val) := by have := j.isLt; lia
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, e, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
          finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, (eI i).property,
          ite_true, Matrix.fromBlocks_apply₁₁, A, hj, pow_add]
      | inr j =>
        have hj : ¬r + j.val < r := by lia
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, e, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl,
          finSumFinEquiv_apply_right, Fin.val_natAdd, hj, (eI i).property,
          iff_true, ite_false, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, e, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr,
          finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, (eC i).property,
          iff_false, not_true_eq_false, ite_false, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j =>
        have hj : ¬r + j.val < r := by lia
        have he : r + s - 1 - (r + j.val) = s - 1 - j.val := by lia
        simp only [Matrix.submatrix_apply, M, Matrix.of_apply, e, Equiv.trans_apply,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr,
          finSumFinEquiv_apply_right, Fin.val_natAdd, hj, (eC i).property,
          ite_true, Matrix.fromBlocks_apply₂₂, D, he]
  have hA : A.det ≠ 0 := by
    change (Matrix.of fun i j : Fin r =>
      (fun i => α (eI i) ^ s) i * (Matrix.of fun i j : Fin r =>
        α (eI i) ^ (r - 1 - j.val)) i j).det ≠ 0
    rw [Matrix.det_mul_column]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero s (hz _))
      (det_vandermonde_desc_ne_zero _
        (hinj.comp (Subtype.coe_injective.comp eI.injective)))
  have hD : D.det ≠ 0 := det_vandermonde_desc_ne_zero _
    (hinj.comp (Subtype.coe_injective.comp eC.injective))
  have hM : (M.submatrix e finSumFinEquiv).det ≠ 0 := by
    rw [hblock, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hA hD
  intro hzero
  change M.det = 0 at hzero
  apply hM
  have he := Matrix.det_reindex e.symm finSumFinEquiv.symm M
  simpa only [Matrix.reindex_apply, Equiv.symm_symm, hzero, mul_zero] using he

/-- Every subset coefficient is nonzero for a distinct nonzero root alphabet.
This includes arbitrary coincidences between the subset products themselves. -/
theorem widomCoefficient_ne_zero {K : Type*} [Field K] {N r : ℕ}
    (hr : r ≤ N) (α : Fin N → K) (hinj : Function.Injective α) (hz : ∀ i, α i ≠ 0)
    (I : Finset (Fin N)) (hI : I.card = r) : widomCoefficient r α I ≠ 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact div_ne_zero (det_restricted_vandermonde_ne_zero α hinj hz I hI)
    (det_vandermonde_desc_ne_zero α hinj)

/-- Widom's finite exponential sum in determinant-coefficient form. It holds in
every size, rather than only eventually. The factorization lists the negative
reciprocal inverse roots; injectivity is exactly the simple-root condition. -/
theorem eval_charpoly_bandedSymbol_eq_sum {K : Type*} [Field K] {N : ℕ}
    (Q : K[X]) {r : ℕ} (hr : r ≤ N) (t a : K) (α : Fin N → K)
    (hinj : Function.Injective α)
    (hf : Q - C t * X ^ r = C a * ∏ i, (1 + C (α i) * X)) (n : ℕ) :
    (laurentSection (bandedSymbol Q r) n).charpoly.eval t =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        widomCoefficient r α I * (-a * ∏ i ∈ I, α i) ^ n := by
  classical
  have hV := det_vandermonde_desc_ne_zero α hinj
  apply (mul_left_inj' hV).mp
  rw [eval_charpoly_bandedSymbol_mul_vandermonde Q hr t a α hf,
    det_rectangular_alternant_eq_sum hr, mul_sum, sum_mul]
  apply sum_congr rfl
  intro I _
  rw [widomCoefficient, mul_pow]
  field_simp

end RealRooted.Toeplitz
