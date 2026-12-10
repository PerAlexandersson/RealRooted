/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

import RealRooted.Mathlib.Combinatorics.SymmetricFunction.SkewSchur
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.OrderEmbeddingCauchyBinet

/-!
# Higher Lorentzian binary forms: SkewJacobiTrudi

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Combinatorics/SymmetricFunction/SkewJacobiTrudi.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

namespace TauCeti

open Finset MvPolynomial

section SplitAlphabet

variable {R : Type*} [CommSemiring R]

theorem rename_finSumFinEquiv_symm_hsymmInt (d e : ℕ) {m : ℤ} (hm : 0 ≤ m) :
    rename finSumFinEquiv.symm (hsymmInt (Fin (d + e)) R m) =
      ∑ k ∈ range (m.toNat + 1),
        rename Sum.inl (hsymm (Fin d) R k) *
          rename Sum.inr (hsymm (Fin e) R (m.toNat - k)) := by
  rw [hsymmInt_of_nonneg hm, rename_hsymm, hsymm_sum_type,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ rename Sum.inl (hsymm (Fin d) R k) * rename Sum.inr (hsymm (Fin e) R l))]

theorem rename_finSumFinEquiv_symm_hsymmInt_eq_sum_fin (d e K : ℕ) (a b s : ℤ)
    (ha : a + s < K) (hb : 0 ≤ s - b) :
    rename finSumFinEquiv.symm (hsymmInt (Fin (d + e)) R (a + b)) =
      ∑ t : Fin K,
        rename Sum.inr (hsymmInt (Fin e) R (a - ((t : ℤ) - s))) *
          rename Sum.inl (hsymmInt (Fin d) R (((t : ℤ) - s) + b)) := by
  by_cases hab : 0 ≤ a + b
  · rw [rename_finSumFinEquiv_symm_hsymmInt d e hab]
    have hlow : (s - b).toNat + (a + b).toNat < K := by lia
    let g : ℕ → MvPolynomial (Fin d ⊕ Fin e) R := fun t ↦
      rename Sum.inr (hsymmInt (Fin e) R (a - ((t : ℤ) - s))) *
        rename Sum.inl (hsymmInt (Fin d) R (((t : ℤ) - s) + b))
    rw [Fin.sum_univ_eq_sum_range g K]
    have hzero :
        ∀ t ∈ range K, t ∉ Icc (s - b).toNat ((s - b).toNat + (a + b).toNat) → g t = 0 := by
      intro t _ ht
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · have hneg : ((t : ℤ) - s) + b < 0 := by lia
        simp [g, hsymmInt_of_neg hneg]
      · have hneg : a - ((t : ℤ) - s) < 0 := by lia
        simp [g, hsymmInt_of_neg hneg]
    have hsub : Icc (s - b).toNat ((s - b).toNat + (a + b).toNat) ⊆ range K := by
      intro t ht
      rw [mem_Icc] at ht
      rw [mem_range]
      lia
    rw [← sum_subset hsub hzero]
    refine sum_bij (fun k _ ↦ (s - b).toNat + k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      rw [mem_Icc]
      lia
    · intro k₁ _ k₂ _ h
      lia
    · intro t ht
      rw [mem_Icc] at ht
      exact ⟨t - (s - b).toNat, mem_range.mpr (by lia), by lia⟩
    · intro k hk
      rw [mem_range] at hk
      have hk1 : (((((s - b).toNat + k : ℕ) : ℤ) - s) + b) = (k : ℤ) := by lia
      have hk2 : a - ((((s - b).toNat + k : ℕ) : ℤ) - s) = (((a + b).toNat - k : ℕ) : ℤ) := by
        lia
      simp only [g, hk1, hk2, hsymmInt_natCast]
      rw [mul_comm]
  · have hneg : a + b < 0 := not_le.mp hab
    rw [hsymmInt_of_neg hneg, map_zero]
    symm
    refine sum_eq_zero fun t _ ↦ ?_
    by_cases h1 : a - ((t : ℤ) - s) < 0
    · rw [hsymmInt_of_neg h1, map_zero, zero_mul]
    · have h2 : ((t : ℤ) - s) + b < 0 := by lia
      rw [hsymmInt_of_neg h2, map_zero, mul_zero]

end SplitAlphabet

section NonContainment

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private lemma exists_ge_perm_le {r : ℕ} (π : Equiv.Perm (Fin r)) (i₀ : Fin r) :
    ∃ i : Fin r, i₀ ≤ i ∧ π i ≤ i₀ := by
  by_contra h
  push Not at h
  let s : Finset (Fin r) := univ.filter fun i ↦ i₀ ≤ i
  let t : Finset (Fin r) := univ.filter fun j ↦ i₀ < j
  have hsub : s.image π ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    rw [mem_filter] at hi ⊢
    exact ⟨mem_univ _, h i hi.2⟩
  have hcard : s.card ≤ t.card := by
    rw [← card_image_of_injective s π.injective]
    exact card_le_card hsub
  have htsub : t ⊂ s := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
    · rw [mem_filter] at hj ⊢
      exact ⟨mem_univ _, hj.2.le⟩
    · have hmem : i₀ ∈ t := heq.symm ▸ mem_filter.mpr ⟨mem_univ _, le_rfl⟩
      exact lt_irrefl i₀ (mem_filter.mp hmem).2
  exact not_lt_of_ge hcard (card_lt_card htsub)

theorem det_hsymmInt_skew_eq_zero_of_not_le {inner outer : YoungDiagram} {r : ℕ}
    (hnot : ¬ inner ≤ outer) (hinner : inner.colLen 0 ≤ r) :
    (Matrix.of fun i j : Fin r ↦
      hsymmInt σ R ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det =
        0 := by
  have hex : ∃ i₀ : Fin r, outer.rowLen i₀ < inner.rowLen i₀ := by
    by_contra hall
    push Not at hall
    apply hnot
    rintro ⟨i, j⟩ hij
    rw [YoungDiagram.mem_iff_lt_rowLen] at hij ⊢
    by_cases hir : i < r
    · exact hij.trans_le (hall ⟨i, hir⟩)
    · have hzero : inner.rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hinner.trans (Nat.not_lt.mp hir))
      lia
  obtain ⟨i₀, hi₀⟩ := hex
  rw [Matrix.det_apply]
  refine sum_eq_zero fun π _ ↦ ?_
  obtain ⟨i, hi_ge, hπinv_le⟩ := exists_ge_perm_le π⁻¹ i₀
  have hprod : ∏ k : Fin r,
      (Matrix.of fun a b : Fin r ↦
        hsymmInt σ R ((outer.rowLen a : ℤ) - (a : ℕ) - ((inner.rowLen b : ℤ) - (b : ℕ))))
          (π k) k = 0 := by
    refine prod_eq_zero (mem_univ (π⁻¹ i)) ?_
    rw [Matrix.of_apply, show π (π⁻¹ i) = i from π.apply_symm_apply i]
    have hrow_outer : outer.rowLen i ≤ outer.rowLen i₀ := outer.rowLen_anti i₀ i hi_ge
    have hrow_inner : inner.rowLen i₀ ≤ inner.rowLen (π⁻¹ i) :=
      inner.rowLen_anti (π⁻¹ i) i₀ hπinv_le
    have hi_le : (i₀ : ℕ) ≤ (i : ℕ) := hi_ge
    have hj_le : (π⁻¹ i : ℕ) ≤ (i₀ : ℕ) := hπinv_le
    exact hsymmInt_of_neg (by lia)
  rw [hprod, smul_zero]

end NonContainment

section SkewJacobiTrudi

private lemma orderEmb_add_le {r K : ℕ} (f : Fin r ↪o Fin K) (d : ℕ) :
    ∀ (w : Fin r) (hwd : (w : ℕ) + d < r),
      (f w : ℕ) + d ≤ (f ⟨(w : ℕ) + d, hwd⟩ : ℕ) := by
  induction d with
  | zero =>
    intro w _
    simp
  | succ d ih =>
    intro w hwd
    have h1 := ih w (by lia)
    have hlt : (⟨(w : ℕ) + d, by lia⟩ : Fin r) < ⟨(w : ℕ) + (d + 1), hwd⟩ := by
      simp [Fin.lt_def]
    have h2 : (f ⟨(w : ℕ) + d, by lia⟩ : ℕ) < (f ⟨(w : ℕ) + (d + 1), hwd⟩ : ℕ) :=
      f.strictMono hlt
    lia

private lemma orderEmb_val_ge {r K : ℕ} (f : Fin r ↪o Fin K) (u : Fin r) :
    (u : ℕ) ≤ (f u : ℕ) := by
  have h0 := orderEmb_add_le f (u : ℕ) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt⟩
    (by simp [u.isLt])
  have hueq : (⟨0 + (u : ℕ), by simp [u.isLt]⟩ : Fin r) = u := by
    ext
    simp
  rw [hueq] at h0
  lia

private def orderEmbToDiagram {r K : ℕ} (f : Fin r ↪o Fin K) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun j : Fin r ↦ (f (Fin.revPerm j) : ℕ) - (Fin.revPerm j : ℕ))
    (by
      intro a b hab
      dsimp only
      set u := Fin.revPerm b
      set v := Fin.revPerm a
      have huv : (u : ℕ) ≤ (v : ℕ) := by
        simp only [u, v, Fin.revPerm_apply, Fin.val_rev]
        have ha := a.isLt
        have hb := b.isLt
        have hab' : (a : ℕ) ≤ (b : ℕ) := hab
        lia
      have hdiff : (u : ℕ) + ((v : ℕ) - (u : ℕ)) < r := by
        have hv := v.isLt
        lia
      have hge := orderEmb_add_le f ((v : ℕ) - (u : ℕ)) u hdiff
      have hveq : (⟨(u : ℕ) + ((v : ℕ) - (u : ℕ)), hdiff⟩ : Fin r) = v := by
        ext
        dsimp only
        lia
      rw [hveq] at hge
      have hfu := orderEmb_val_ge f u
      lia)

private lemma rowLen_orderEmbToDiagram {r K : ℕ} (f : Fin r ↪o Fin K) (j : Fin r) :
    (orderEmbToDiagram f).rowLen j = (f (Fin.revPerm j) : ℕ) - (Fin.revPerm j : ℕ) :=
  YoungDiagram.rowLen_ofRowLensFin _ _ j

private lemma colLen_zero_orderEmbToDiagram_le {r K : ℕ} (f : Fin r ↪o Fin K) :
    (orderEmbToDiagram f).colLen 0 ≤ r :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

private lemma orderEmbToDiagram_injective {r K : ℕ} :
    Function.Injective (orderEmbToDiagram (r := r) (K := K)) := by
  intro f g hfg
  ext u
  have hu := congrArg (fun μ : YoungDiagram ↦ μ.rowLen (Fin.revPerm u)) hfg
  simp only [rowLen_orderEmbToDiagram, show Fin.revPerm (Fin.revPerm u) = u from by simp] at hu
  have hfu := orderEmb_val_ge f u
  have hgu := orderEmb_val_ge g u
  lia

private lemma exists_orderEmbToDiagram_eq_of_le {outer ν : YoungDiagram} {r : ℕ}
    (hle : ν ≤ outer) (houter : outer.colLen 0 ≤ r) :
    ∃ f : Fin r ↪o Fin (outer.rowLen 0 + r), orderEmbToDiagram f = ν := by
  have hν_col : ν.colLen 0 ≤ r := (YoungDiagram.colLen_le_of_le hle 0).trans houter
  have hval_lt (u : Fin r) : ν.rowLen (Fin.revPerm u) + (u : ℕ) < outer.rowLen 0 + r := by
    have h1 : ν.rowLen (Fin.revPerm u) ≤ outer.rowLen (Fin.revPerm u) :=
      YoungDiagram.rowLen_le_of_le hle _
    have h2 : outer.rowLen (Fin.revPerm u) ≤ outer.rowLen 0 := outer.rowLen_anti 0 _ (Nat.zero_le _)
    have hu := u.isLt
    lia
  let f : Fin r ↪o Fin (outer.rowLen 0 + r) :=
    OrderEmbedding.ofStrictMono (fun u ↦ ⟨ν.rowLen (Fin.revPerm u) + (u : ℕ), hval_lt u⟩) (by
      intro u v huv
      simp only [Fin.lt_def]
      have hrev : (Fin.revPerm v : ℕ) ≤ (Fin.revPerm u : ℕ) := by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have hu := u.isLt
        have hv := v.isLt
        have huv' : (u : ℕ) < (v : ℕ) := huv
        lia
      have hrow : ν.rowLen (Fin.revPerm u) ≤ ν.rowLen (Fin.revPerm v) := ν.rowLen_anti _ _ hrev
      have huv' : (u : ℕ) < (v : ℕ) := huv
      lia)
  refine ⟨f, ?_⟩
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < r
  · have h1 := rowLen_orderEmbToDiagram f ⟨i, hi⟩
    have hfval : (f (Fin.revPerm ⟨i, hi⟩) : ℕ) =
        ν.rowLen (Fin.revPerm (Fin.revPerm ⟨i, hi⟩)) + (Fin.revPerm ⟨i, hi⟩ : ℕ) := rfl
    rw [hfval, show Fin.revPerm (Fin.revPerm ⟨i, hi⟩) = ⟨i, hi⟩ from by simp] at h1
    simpa only [Nat.add_sub_cancel] using h1
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le ((colLen_zero_orderEmbToDiagram_le f).trans
          (Nat.not_lt.mp hi)),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (hν_col.trans (Nat.not_lt.mp hi))]

private lemma sumAlgEquiv_rename_inl_diagramSchurPoly_mul_rename_inr {R : Type*} [CommSemiring R]
    {σ : Type*} (d : ℕ) (μ : YoungDiagram) (q : MvPolynomial σ R) :
    sumAlgEquiv R (Fin d) σ (rename Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr q) =
      q • diagramSchurPoly d (MvPolynomial σ R) μ := by
  have hinl := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl R (Fin d) σ) (diagramSchurPoly d R μ)
  have hinr := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R (Fin d) σ) q
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hinl hinr
  rw [map_mul, hinl, hinr, mapAlgHom_apply, map_diagramSchurPoly, IsScalarTower.toAlgHom_apply,
    Algebra.smul_def, mul_comm]

private lemma eq_zero_of_sum_smul_diagramSchurPoly_eq_zero {S : Type*} [CommRing S] {d : ℕ}
    {s : Finset YoungDiagram} {c : YoungDiagram → S} {μ₀ : YoungDiagram} (hμ₀ : μ₀ ∈ s)
    (hd : μ₀.card ≤ d) (hsum : ∑ μ ∈ s, c μ • diagramSchurPoly d S μ = 0) : c μ₀ = 0 := by
  classical
  have hhom := congrArg (homogeneousComponent μ₀.card) hsum
  simp only [map_zero, map_sum, LinearMap.map_smul,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr isHomogeneous_diagramSchurPoly),
    smul_ite, smul_zero, ← Finset.sum_filter] at hhom
  have hpart : ∑ ν : μ₀.card.Partition,
      (if YoungDiagram.ofPartition ν ∈ s then c (YoungDiagram.ofPartition ν) else 0) •
        schurPoly (Fin d) S ν = 0 := by
    simp only [ite_smul, zero_smul, ← Finset.sum_filter]
    rw [← hhom]
    exact Finset.sum_bij (fun ν _ ↦ YoungDiagram.ofPartition ν)
      (fun ν hν ↦ mem_filter.mpr
        ⟨(mem_filter.mp hν).2, (YoungDiagram.card_ofPartition ν).symm⟩)
      (fun _ _ _ _ h ↦ YoungDiagram.ofPartition_injective h)
      (fun μ hμ ↦ ⟨μ.toPartition (mem_filter.mp hμ).2.symm, mem_filter.mpr
        ⟨mem_univ _, by rw [YoungDiagram.ofPartition_toPartition]; exact (mem_filter.mp hμ).1⟩,
        YoungDiagram.ofPartition_toPartition _⟩)
      fun ν _ ↦ by rw [schurPoly_eq_rename, rename_diagramSchurPoly]
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_schurPoly (σ := Fin d) (R := S) (by simpa using hd)) _ hpart
    (shapePartition μ₀)
  rwa [ofPartition_shapePartition, ite_eq_left hμ₀] at hli

private lemma eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq {R : Type*} [CommRing R]
    {σ : Type*} {d : ℕ} {s : Finset YoungDiagram} {f g : YoungDiagram → MvPolynomial σ R}
    {μ₀ : YoungDiagram} (hμ₀ : μ₀ ∈ s) (hd : μ₀.card ≤ d)
    (h : ∑ μ ∈ s, rename Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr (f μ) =
      ∑ μ ∈ s, rename Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr (g μ)) :
    f μ₀ = g μ₀ := by
  refine sub_eq_zero.mp
    (eq_zero_of_sum_smul_diagramSchurPoly_eq_zero (c := fun μ ↦ f μ - g μ) hμ₀ hd ?_)
  have h' := congrArg (sumAlgEquiv R (Fin d) σ) h
  simp only [map_sum, sumAlgEquiv_rename_inl_diagramSchurPoly_mul_rename_inr] at h'
  simpa only [← Finset.sum_sub_distrib, sub_smul] using sub_eq_zero.mpr h'

private lemma perm_sign_cast_mul_self {α : Type*} [Fintype α] [DecidableEq α] {R : Type*}
    [CommRing R] (π : Equiv.Perm α) :
    ((Equiv.Perm.sign π : ℤ) : R) * ((Equiv.Perm.sign π : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private theorem skewSchurPoly_int_eq_det_hsymmInt_of_le (e : ℕ) {inner outer : YoungDiagram}
    (hle : inner ≤ outer) {r : ℕ} (houter : outer.colLen 0 ≤ r) :
    skewSchurPoly e ℤ inner outer =
      (Matrix.of fun i j : Fin r ↦
        hsymmInt (Fin e) ℤ
          ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  classical
  let d : ℕ := max outer.card (r * outer.rowLen 0)
  let K : ℕ := outer.rowLen 0 + r
  let s : ℤ := (r : ℤ) - 1
  let A : Matrix (Fin r) (Fin K) (MvPolynomial (Fin d ⊕ Fin e) ℤ) :=
    Matrix.of fun i t ↦
      rename Sum.inr (hsymmInt (Fin e) ℤ ((outer.rowLen i : ℤ) - (i : ℕ) - ((t : ℤ) - s)))
  let B : Matrix (Fin K) (Fin r) (MvPolynomial (Fin d ⊕ Fin e) ℤ) :=
    Matrix.of fun t j ↦
      rename Sum.inl (hsymmInt (Fin d) ℤ (((t : ℤ) - s) + (j : ℕ)))
  have hdet_eq : rename finSumFinEquiv.symm (diagramSchurPoly (d + e) ℤ outer) = (A * B).det := by
    rw [diagramSchurPoly_eq_det_hsymmInt (d + e) outer houter, AlgHom.map_det]
    congr 1
    ext i j : 1
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, A, B]
    have ha : ((outer.rowLen i : ℤ) - (i : ℕ)) + s < K := by
      have hrow : outer.rowLen i ≤ outer.rowLen 0 := outer.rowLen_anti 0 i (Nat.zero_le _)
      have hi := i.isLt
      lia
    have hb : 0 ≤ s - (j : ℕ) := by
      have hj := j.isLt
      lia
    exact rename_finSumFinEquiv_symm_hsymmInt_eq_sum_fin (R := ℤ) d e K
      ((outer.rowLen i : ℤ) - (i : ℕ)) (j : ℕ) s ha hb
  have hcb : (A * B).det =
      ∑ f : Fin r ↪o Fin K,
        rename Sum.inl (diagramSchurPoly d ℤ (orderEmbToDiagram f)) *
          rename Sum.inr
            (Matrix.of fun i j : Fin r ↦
              hsymmInt (Fin e) ℤ
                ((outer.rowLen i : ℤ) - (i : ℕ) -
                  (((orderEmbToDiagram f).rowLen j : ℤ) - (j : ℕ)))).det := by
    rw [Matrix.det_mul_eq_sum_fin_orderEmb A B]
    refine sum_congr rfl fun f _ ↦ ?_
    have hsign_sq :
        ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
          ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) = 1 :=
      perm_sign_cast_mul_self (Fin.revPerm (n := r))
    have hA_perm : (A.submatrix id f).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
          rename Sum.inr
            (Matrix.of fun i j : Fin r ↦
              hsymmInt (Fin e) ℤ
                ((outer.rowLen i : ℤ) - (i : ℕ) -
                  (((orderEmbToDiagram f).rowLen j : ℤ) - (j : ℕ)))).det := by
      have hsub : (A.submatrix id f).submatrix id Fin.revPerm =
          (rename (R := ℤ) Sum.inr).mapMatrix
            (Matrix.of fun i j : Fin r ↦
              hsymmInt (Fin e) ℤ
                ((outer.rowLen i : ℤ) - (i : ℕ) -
                  (((orderEmbToDiagram f).rowLen j : ℤ) - (j : ℕ)))) := by
        ext i j : 1
        simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.of_apply, id_eq, A, rowLen_orderEmbToDiagram]
        congr 2
        have hfg := orderEmb_val_ge f (Fin.revPerm j)
        have hj := j.isLt
        have hrev : (Fin.revPerm j : ℕ) = r - 1 - (j : ℕ) := by
          simp only [Fin.revPerm_apply, Fin.val_rev]
          lia
        rw [Nat.cast_sub hfg, hrev]
        lia
      have hdet_sub := Matrix.det_permute' (Fin.revPerm (n := r)) (A.submatrix id f)
      rw [hsub, ← AlgHom.map_det (rename Sum.inr)] at hdet_sub
      calc
        (A.submatrix id f).det
            = 1 * (A.submatrix id f).det := (one_mul _).symm
        _ = ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
              (((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
                (A.submatrix id f).det) := by rw [← mul_assoc, hsign_sq]
        _ = _ := by rw [← hdet_sub]
    have hB_perm : (B.submatrix f id).det =
        ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
          rename Sum.inl (diagramSchurPoly d ℤ (orderEmbToDiagram f)) := by
      have hsub : (B.submatrix f id).submatrix Fin.revPerm id =
          (rename (R := ℤ) Sum.inl).mapMatrix
            (Matrix.of fun i j : Fin r ↦
              hsymmInt (Fin d) ℤ
                (((orderEmbToDiagram f).rowLen i : ℤ) - (i : ℕ) + (j : ℕ))) := by
        ext i j : 1
        simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.of_apply, id_eq, B, rowLen_orderEmbToDiagram]
        congr 2
        have hfg := orderEmb_val_ge f (Fin.revPerm i)
        have hi := i.isLt
        have hrev : (Fin.revPerm i : ℕ) = r - 1 - (i : ℕ) := by
          simp only [Fin.revPerm_apply, Fin.val_rev]
          lia
        rw [Nat.cast_sub hfg, hrev]
        lia
      have hdet_sub := Matrix.det_permute (Fin.revPerm (n := r)) (B.submatrix f id)
      rw [hsub, ← AlgHom.map_det (rename Sum.inl),
        ← diagramSchurPoly_eq_det_hsymmInt d (orderEmbToDiagram f)
          (colLen_zero_orderEmbToDiagram_le f)] at hdet_sub
      calc
        (B.submatrix f id).det
            = 1 * (B.submatrix f id).det := (one_mul _).symm
        _ = ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
              (((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
                (B.submatrix f id).det) := by rw [← mul_assoc, hsign_sq]
        _ = _ := by rw [← hdet_sub]
    rw [hA_perm, hB_perm]
    calc
      (((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) * _) *
          (((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) * _)
        = ((((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ) *
            ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : MvPolynomial (Fin d ⊕ Fin e) ℤ))) *
            (rename Sum.inl (diagramSchurPoly d ℤ (orderEmbToDiagram f)) *
              rename Sum.inr
                (Matrix.of fun i j : Fin r ↦
                  hsymmInt (Fin e) ℤ
                    ((outer.rowLen i : ℤ) - (i : ℕ) -
                      (((orderEmbToDiagram f).rowLen j : ℤ) - (j : ℕ)))).det) := by ring
      _ = _ := by rw [hsign_sq, one_mul]
  let S : Finset YoungDiagram := univ.image (orderEmbToDiagram (r := r) (K := K))
  have hsub : outer.subdiagrams ⊆ S := by
    intro ν hν
    obtain ⟨f, rfl⟩ := exists_orderEmbToDiagram_eq_of_le (YoungDiagram.mem_subdiagrams.mp hν) houter
    exact mem_image_of_mem _ (mem_univ f)
  have hsum_skew : rename finSumFinEquiv.symm (diagramSchurPoly (d + e) ℤ outer) =
      ∑ ν ∈ S,
        rename Sum.inl (diagramSchurPoly d ℤ ν) *
          rename Sum.inr (skewSchurPoly e ℤ ν outer) := by
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly]
    refine sum_subset hsub fun ν _ hnot ↦ ?_
    rw [skewSchurPoly_eq_zero_of_not_le (YoungDiagram.mem_subdiagrams.not.mp hnot), map_zero,
      mul_zero]
  have hsum_det : rename finSumFinEquiv.symm (diagramSchurPoly (d + e) ℤ outer) =
      ∑ ν ∈ S,
        rename Sum.inl (diagramSchurPoly d ℤ ν) *
          rename Sum.inr
            (Matrix.of fun i j : Fin r ↦
              hsymmInt (Fin e) ℤ
                ((outer.rowLen i : ℤ) - (i : ℕ) - ((ν.rowLen j : ℤ) - (j : ℕ)))).det := by
    rw [hdet_eq, hcb, Finset.sum_image (fun _ _ _ _ h ↦ orderEmbToDiagram_injective h)]
  have hcard_le : inner.card ≤ d :=
    (card_le_card (YoungDiagram.cells_subset_iff.mpr hle)).trans (le_max_left _ _)
  exact eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq
    (hsub (YoungDiagram.mem_subdiagrams.mpr hle)) hcard_le (hsum_skew.symm.trans hsum_det)

theorem skewSchurPoly_eq_det_hsymmInt_of_le (N : ℕ) (R : Type*) [CommRing R]
    {inner outer : YoungDiagram} (hle : inner ≤ outer) {r : ℕ} (houter : outer.colLen 0 ≤ r) :
    skewSchurPoly N R inner outer =
      (Matrix.of fun i j : Fin r ↦
        hsymmInt (Fin N) R
          ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  rw [← map_skewSchurPoly (Int.castRingHom R),
    skewSchurPoly_int_eq_det_hsymmInt_of_le N hle houter, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem skewSchurPoly_eq_det_hsymmInt (N : ℕ) (R : Type*) [CommRing R] (inner outer : YoungDiagram)
    {r : ℕ} (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    skewSchurPoly N R inner outer =
      (Matrix.of fun i j : Fin r ↦
        hsymmInt (Fin N) R
          ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  by_cases hle : inner ≤ outer
  · exact skewSchurPoly_eq_det_hsymmInt_of_le N R hle houter
  · rw [skewSchurPoly_eq_zero_of_not_le hle, det_hsymmInt_skew_eq_zero_of_not_le hle hinner]

end SkewJacobiTrudi

section Witness

end Witness

end TauCeti
