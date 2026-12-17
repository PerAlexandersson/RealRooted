/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Bialgebra

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Higher Lorentzian binary forms: SkewSchur

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Combinatorics/SymmetricFunction/SkewSchur.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

namespace YoungDiagram

/-- subdiagrams; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
noncomputable def subdiagrams (outer : YoungDiagram) : Finset YoungDiagram :=
  outer.finite_Iic.toFinset

@[simp, grind =] theorem mem_subdiagrams {μ outer : YoungDiagram} : μ ∈ outer.subdiagrams ↔ μ ≤
    outer := Set.Finite.mem_toFinset _

end YoungDiagram


instance instFiniteSubdiagramSubtype (outer : YoungDiagram) : Finite {μ : YoungDiagram // μ ≤ outer}
    := outer.finite_Iic
/-- Noncomputable `Fintype` structure on `{μ : YoungDiagram // μ ≤ outer}`. -/
noncomputable instance instFintypeSubdiagramSubtype (outer : YoungDiagram) : Fintype {μ :
    YoungDiagram // μ ≤ outer} := Fintype.ofFinite _

open Finset MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

namespace TauCeti

namespace BoundedSSYT
section Split
variable {m : ℕ} {inner outer : YoungDiagram}

/-- splitShape; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
def splitShape (d : ℕ) (T : BoundedSSYT m outer) : YoungDiagram where
  cells := outer.cells.filter fun c ↦ T.1 c.1 c.2 < d
  isLowerSet := by
    rintro c₁ c₂ hc hc₂; simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc₂ ⊢
    exact ⟨outer.isLowerSet hc hc₂.1,
      (SemistandardYoungTableau.entry_le_of_le T.1 hc.1 hc.2 hc₂.1).trans_lt hc₂.2⟩

@[simp, grind =] theorem mem_splitShape {d : ℕ} {T : BoundedSSYT m outer} {c : ℕ × ℕ} : c ∈
    splitShape d T ↔ c ∈ outer ∧ T.1 c.1 c.2 < d := Finset.mem_filter
@[simp] theorem splitShape_le (d : ℕ) (T : BoundedSSYT m outer) : splitShape d T ≤ outer :=
  fun _ hc ↦ (mem_splitShape.mp hc).1

/-- splitLeft; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
def splitLeft (d : ℕ) (T : BoundedSSYT m outer) : BoundedSSYT d (splitShape d T) :=
  let S : _root_.SemistandardYoungTableau (splitShape d T) :=
    { entry := fun i j ↦ if (i, j) ∈ splitShape d T then T.1 i j else 0
      row_weak' := fun {_ _ _} hj hc₂ ↦ by
        rw [ite_eq_left ((splitShape d T).up_left_mem le_rfl hj.le hc₂), ite_eq_left hc₂]
        exact T.1.row_weak hj (mem_splitShape.mp hc₂).1
      col_strict' := fun {_ _ _} hi hc₂ ↦ by
        rw [ite_eq_left ((splitShape d T).up_left_mem hi.le le_rfl hc₂), ite_eq_left hc₂]
        exact T.1.col_strict hi (mem_splitShape.mp hc₂).1
      zeros' := fun hc ↦ ite_eq_right hc }
  ⟨S, fun i j hc ↦ by
    change (if (i, j) ∈ splitShape d T then T.1 i j else 0) < d
    rw [ite_eq_left hc]; exact (mem_splitShape.mp hc).2⟩

theorem splitLeft_def (d : ℕ) (T : BoundedSSYT m outer) (i j : ℕ) : (splitLeft d T).1 i j = if (i,
    j) ∈ splitShape d T then T.1 i j else 0 := (rfl)
@[simp, grind =] theorem splitLeft_apply (d : ℕ) (T : BoundedSSYT m outer) (i j : ℕ) : (splitLeft d
    T).1 i j = if (i, j) ∈ outer ∧ T.1 i j < d then T.1 i j else 0 := by
  simp only [splitLeft_def, mem_splitShape]
private lemma not_lt_of_notMem_splitShape {d : ℕ} {T : BoundedSSYT m outer} {i j : ℕ} (ho : (i, j) ∈
    outer) (hn : (i, j) ∉ splitShape d T) : ¬ T.1 i j < d :=
  fun hlt ↦ hn (mem_splitShape.mpr ⟨ho, hlt⟩)

/-- splitRight; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
def splitRight (d e : ℕ) (T : BoundedSSYT (d + e) outer) : BoundedSkewSSYT e (splitShape d T) outer
    :=
  let S : SkewSemistandardYoungTableau (splitShape d T) outer :=
    { entry := fun i j ↦ if (i, j) ∈ outer ∧ ¬ T.1 i j < d then T.1 i j - d else 0
      le := splitShape_le d T
      row_weak' := fun {_ _ _} hj h₁ h₂ ↦ by
        have ho₁ := outer.up_left_mem le_rfl hj.le h₂
        have h₂' := mt ((splitShape d T).up_left_mem le_rfl hj.le) h₁
        rw [ite_eq_left ⟨ho₁, not_lt_of_notMem_splitShape ho₁ h₁⟩, ite_eq_left ⟨h₂,
          not_lt_of_notMem_splitShape h₂ h₂'⟩]
        exact Nat.sub_le_sub_right (T.1.row_weak hj h₂) d
      col_strict' := fun {_ _ _} hi h₁ h₂ ↦ by
        have ho₁ := outer.up_left_mem hi.le le_rfl h₂
        have hn₁ := not_lt_of_notMem_splitShape ho₁ h₁
        have h₂' := mt ((splitShape d T).up_left_mem hi.le le_rfl) h₁
        rw [ite_eq_left ⟨ho₁, hn₁⟩, ite_eq_left ⟨h₂, not_lt_of_notMem_splitShape h₂ h₂'⟩]
        have := T.1.col_strict hi h₂; lia
      zeros_inner' := fun hc ↦ ite_eq_right fun h ↦ h.2 (mem_splitShape.mp hc).2
      zeros' := fun hc ↦ ite_eq_right fun h ↦ hc h.1 }
  ⟨S, fun i j hc ↦ by
    rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells] at hc
    have hne := not_lt_of_notMem_splitShape hc.1 hc.2
    change (if (i, j) ∈ outer ∧ ¬ T.1 i j < d then T.1 i j - d else 0) < e
    rw [ite_eq_left ⟨hc.1, hne⟩]; have := T.entry_lt hc.1; lia⟩

theorem splitRight_def (d e : ℕ) (T : BoundedSSYT (d + e) outer) (i j : ℕ) : (splitRight d e T).1 i
    j = if (i, j) ∈ outer ∧ ¬ T.1 i j < d then T.1 i j - d else 0 := (rfl)
@[simp, grind =] theorem splitRight_apply (d e : ℕ) (T : BoundedSSYT (d + e) outer) (i j : ℕ) :
    (splitRight d e T).1 i j = if (i, j) ∈ outer ∧ d ≤ T.1 i j then T.1 i j - d else 0 := by
  simp only [splitRight_def, not_lt]

/-- glue; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
def glue {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d inner) (Q : BoundedSkewSSYT e inner
    outer) : BoundedSSYT (d + e) outer :=
  let S : _root_.SemistandardYoungTableau outer :=
    { entry := fun i j ↦
        if (i, j) ∈ inner then P.1 i j else if (i, j) ∈ outer then Q.1 i j + d else 0
      row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
        have h₁ := outer.up_left_mem le_rfl hj.le h₂
        by_cases hi₂ : (i, j₂) ∈ inner
        · rw [ite_eq_left (inner.up_left_mem le_rfl hj.le hi₂), ite_eq_left hi₂]
          exact P.1.row_weak hj hi₂
        · rw [ite_eq_right hi₂, ite_eq_left h₂]
          by_cases hi₁ : (i, j₁) ∈ inner
          · rw [ite_eq_left hi₁]; have := P.entry_lt hi₁; lia
          · rw [ite_eq_right hi₁, ite_eq_left h₁]; exact Nat.add_le_add_right (Q.1.row_weak hj h₂) d
      col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
        have h₁ := outer.up_left_mem hi.le le_rfl h₂
        by_cases hi₂ : (i₂, j) ∈ inner
        · rw [ite_eq_left (inner.up_left_mem hi.le le_rfl hi₂), ite_eq_left hi₂]
          exact P.1.col_strict hi hi₂
        · rw [ite_eq_right hi₂, ite_eq_left h₂]
          by_cases hi₁ : (i₁, j) ∈ inner
          · rw [ite_eq_left hi₁]; have := P.entry_lt hi₁; lia
          · rw [ite_eq_right hi₁, ite_eq_left h₁]
            exact Nat.add_lt_add_right (Q.1.col_strict hi hi₁ h₂) d
      zeros' := fun hc ↦ by rw [ite_eq_right fun hi ↦ hc (hle hi), ite_eq_right hc] }
  ⟨S, fun i j hc ↦ by
    change (if (i, j) ∈ inner then P.1 i j else if (i, j) ∈ outer then Q.1 i j + d else 0) < d + e
    by_cases hi : (i, j) ∈ inner
    · rw [ite_eq_left hi]; exact (P.entry_lt hi).trans_le (Nat.le_add_right d e)
    · rw [ite_eq_right hi, ite_eq_left hc]
      have := Q.entry_lt (mem_sdiff.mpr
        ⟨(YoungDiagram.mem_cells _).mpr hc, mt (YoungDiagram.mem_cells _).mp hi⟩); lia⟩
@[simp, grind =] theorem glue_apply {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d inner) (Q :
    BoundedSkewSSYT e inner outer) (i j : ℕ) : (glue hle P Q).1 i j = if (i, j) ∈ inner then P.1 i j
    else if (i, j) ∈ outer then Q.1 i j + d else 0 := (rfl)
@[simp] theorem splitShape_glue {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d inner) (Q :
    BoundedSkewSSYT e inner outer) : splitShape d (glue hle P Q) = inner := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, mem_splitShape, glue_apply]
  by_cases hi : (i, j) ∈ inner
  · exact ⟨fun _ ↦ hi, fun _ ↦ ⟨hle hi, by rw [ite_eq_left hi]; exact P.entry_lt hi⟩⟩
  · rw [ite_eq_right hi]
    exact ⟨fun ⟨ho, hlt⟩ ↦ by rw [ite_eq_left ho] at hlt; lia, fun h ↦ absurd h hi⟩

theorem weight_glue_castAdd {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d inner) (Q :
    BoundedSkewSSYT e inner outer) (i : Fin d) : (glue hle P Q).weight (Fin.castAdd e i) = P.weight
    i := by
  rw [weight_apply, weight_apply, SemistandardYoungTableau.content_apply,
    SemistandardYoungTableau.content_apply]
  refine congrArg Finset.card (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  simp only [mem_filter, YoungDiagram.mem_cells, glue_apply, Fin.val_castAdd]
  have hi : (i : ℕ) < d := i.isLt; have hmem : (r, c) ∈ inner → (r, c) ∈ outer := fun h ↦ hle h
  grind

theorem weight_glue_natAdd {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d inner) (Q :
    BoundedSkewSSYT e inner outer) (j : Fin e) : (glue hle P Q).weight (Fin.natAdd d j) = Q.weight j
    := by
  rw [weight_apply, BoundedSkewSSYT.weight_apply, SemistandardYoungTableau.content_apply,
    SkewSemistandardYoungTableau.content_apply]
  refine congrArg Finset.card (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  simp only [mem_filter, mem_sdiff, YoungDiagram.mem_cells, glue_apply, Fin.val_natAdd]
  by_cases hin : (r, c) ∈ inner
  · have hlt := P.entry_lt hin; simp [hin, hle hin]; lia
  · by_cases ho : (r, c) ∈ outer
    · simp [hin, ho]; lia
    · simp [hin, ho]
lemma splitSigma_ext {d e : ℕ} {u v : Σ inner : {μ : YoungDiagram // μ ≤ outer}, BoundedSSYT
    d inner.1 × BoundedSkewSSYT e inner.1 outer} (h₁ : u.1.1 = v.1.1) (h₂ : ∀ i j, u.2.1.1 i j =
    v.2.1.1 i j) (h₃ : ∀ i j, u.2.2.1 i j = v.2.2.1 i j) : u = v := by
  obtain ⟨⟨μ₁, hμ₁⟩, P₁, Q₁⟩ := u; obtain ⟨⟨μ₂, hμ₂⟩, P₂, Q₂⟩ := v; dsimp at h₁ h₂ h₃; subst h₁
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Prod.ext
    (Subtype.ext (_root_.SemistandardYoungTableau.ext h₂))
    (Subtype.ext (SkewSemistandardYoungTableau.ext h₃))))

/-- splitEquiv; adapted from `PaperLib.Combinatorics.SymmetricFunction.SkewSchur`. -/
def splitEquiv (d e : ℕ) (outer : YoungDiagram) : BoundedSSYT (d + e) outer ≃ Σ inner : {μ :
    YoungDiagram // μ ≤ outer}, BoundedSSYT d inner.1 × BoundedSkewSSYT e inner.1 outer where
  toFun T := ⟨⟨splitShape d T, splitShape_le d T⟩, (splitLeft d T, splitRight d e T)⟩
  invFun x := glue x.1.2 x.2.1 x.2.2
  left_inv T := Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ by
    simp only [glue_apply, mem_splitShape, splitLeft_apply, splitRight_apply]
    by_cases ho : (i, j) ∈ outer
    · by_cases hlt : T.1 i j < d
      · simp [ho, hlt]
      · have hle := not_lt.mp hlt; simp [ho, hlt, hle, Nat.sub_add_cancel hle]
    · simp [ho, T.1.zeros ho])
  right_inv := fun ⟨⟨inner, hle⟩, P, Q⟩ ↦ splitSigma_ext (splitShape_glue hle P Q)
    (fun i j ↦ by
      dsimp; rw [splitLeft_def, splitShape_glue]
      by_cases hi : (i, j) ∈ inner <;> simp [hi, P.1.zeros])
    (fun i j ↦ by
      dsimp; rw [splitRight_apply, glue_apply]
      by_cases hi : (i, j) ∈ inner
      · simp [hi, not_le_of_gt (P.entry_lt hi), Q.1.zeros_of_mem_inner hi]
      · by_cases ho : (i, j) ∈ outer <;> simp [hi, ho, Q.1.zeros])
@[simp, grind =] theorem splitEquiv_symm_apply (d e : ℕ) (outer : YoungDiagram) (x : Σ inner : {μ :
    YoungDiagram // μ ≤ outer}, BoundedSSYT d inner.1 × BoundedSkewSSYT e inner.1 outer) :
    (splitEquiv d e outer).symm x = glue x.1.2 x.2.1 x.2.2 := (rfl)

theorem mapDomain_finSumFinEquiv_symm_weight_glue {d e : ℕ} (hle : inner ≤ outer) (P : BoundedSSYT d
    inner) (Q : BoundedSkewSSYT e inner outer) : Finsupp.mapDomain finSumFinEquiv.symm (glue hle P
    Q).weight = Finsupp.mapDomain Sum.inl P.weight + Finsupp.mapDomain Sum.inr Q.weight := by
  ext (i | j)
  · have hkey : Sum.inl i = finSumFinEquiv.symm (Fin.castAdd e i) := by
      rw [Equiv.eq_symm_apply, finSumFinEquiv_apply_left]
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range Q.weight (Sum.inl i) (by simp), add_zero,
      ← weight_glue_castAdd hle P Q i, hkey,
      Finsupp.mapDomain_apply_of_injective finSumFinEquiv.symm.injective]
  · have hkey : Sum.inr j = finSumFinEquiv.symm (Fin.natAdd d j) := by
      rw [Equiv.eq_symm_apply, finSumFinEquiv_apply_right]
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range P.weight (Sum.inr j) (by simp),
      zero_add, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
      ← weight_glue_natAdd hle P Q j, hkey,
      Finsupp.mapDomain_apply_of_injective finSumFinEquiv.symm.injective]

end Split
end BoundedSSYT

theorem rename_finSumFinEquiv_symm_diagramSchurPoly (d e : ℕ) (R : Type*) [CommSemiring R] (outer :
    YoungDiagram) : rename finSumFinEquiv.symm (diagramSchurPoly (d + e) R outer) = ∑ inner ∈
    outer.subdiagrams, rename Sum.inl (diagramSchurPoly d R inner) * rename Sum.inr (skewSchurPoly e
    R inner outer) := by
  rw [diagramSchurPoly_eq_sum, map_sum, ← Equiv.sum_comp (BoundedSSYT.splitEquiv d e outer).symm,
    Fintype.sum_sigma]
  conv_rhs => rw [Finset.sum_subtype outer.subdiagrams (fun _ ↦ YoungDiagram.mem_subdiagrams)]
  refine Fintype.sum_congr _ _ fun ⟨inner, hle⟩ ↦ ?_
  rw [Fintype.sum_prod_type, diagramSchurPoly_eq_sum, skewSchurPoly_eq_sum, map_sum, map_sum,
    Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [Finset.mul_sum]; refine Fintype.sum_congr _ _ fun Q ↦ ?_
  rw [BoundedSSYT.splitEquiv_symm_apply, rename_monomial, rename_monomial, rename_monomial,
    BoundedSSYT.mapDomain_finSumFinEquiv_symm_weight_glue, monomial_mul_monomial, one_mul]

/-- Under `sumAlgEquiv`, a product of a Schur polynomial in the first alphabet and a
polynomial `q` in the second alphabet becomes `q • diagramSchurPoly`. -/
lemma sumAlgEquiv_rename_inl_diagramSchurPoly_mul_rename_inr {R : Type*} [CommSemiring R]
    {σ : Type*} (d : ℕ) (μ : YoungDiagram) (q : MvPolynomial σ R) :
    sumAlgEquiv R (Fin d) σ (rename Sum.inl (diagramSchurPoly d R μ) * rename Sum.inr q) =
      q • diagramSchurPoly d (MvPolynomial σ R) μ := by
  have hinl := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl R (Fin d) σ) (diagramSchurPoly d R μ)
  have hinr := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr R (Fin d) σ) q
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hinl hinr
  rw [map_mul, hinl, hinr, mapAlgHom_apply, map_diagramSchurPoly, IsScalarTower.toAlgHom_apply,
    Algebra.smul_def, mul_comm]

/-- Schur polynomials in `d` variables are linearly independent: a vanishing combination
has vanishing coefficient at every shape with at most `d` cells. -/
lemma eq_zero_of_sum_smul_diagramSchurPoly_eq_zero {S : Type*} [CommRing S] {d : ℕ}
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

/-- Coefficients of an expansion in Schur polynomials of the first alphabet, with
coefficients in the second alphabet, are unique for shapes with at most `d` cells. -/
lemma eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq {R : Type*} [CommRing R]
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

section SkewLR
private abbrev Poly2 (D : ℕ) := MvPolynomial (Fin D ⊕ Fin D) ℤ
private abbrev Poly3 (D : ℕ) := MvPolynomial (Fin D) (Poly2 D)
private lemma isHomogeneous_of_eq {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : m = n) : p.IsHomogeneous n := h ▸ hp
private lemma eq_of_le_of_aeval_snoc_zero {R : Type*} [CommSemiring R] (f g : ∀ m, MvPolynomial (Fin
    m) R) (hf : ∀ m, aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0) (f (m + 1)) = f m) (hg
    : ∀ m, aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0) (g (m + 1)) = g m) {e m : ℕ} (hem
    : e ≤ m) (h : f m = g m) : f e = g e := by
  induction m, hem using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    have hs := congrArg (aeval (Fin.snoc (X : Fin m → MvPolynomial (Fin m) R) 0)) h
    rw [hf m, hg m] at hs; exact ih hs
private lemma repr_diagramSchurPoly_mul_diagramSchurPoly {S : Type*} [CommRing S] {D n : ℕ} (hD : n
    ≤ D) {μ₁ μ₂ : YoungDiagram} (hn : μ₁.card + μ₂.card = n) (κ : n.Partition) : (schurPolyBasis
    (Fin D) S n).repr ⟨diagramSchurPoly D S μ₁ * diagramSchurPoly D S μ₂,
    mem_symmetricHomogeneousSubmodule.mpr ⟨(isSymmetric_diagramSchurPoly D S μ₁).mul
    (isSymmetric_diagramSchurPoly D S μ₂), isHomogeneous_of_eq (isHomogeneous_diagramSchurPoly.mul
    isHomogeneous_diagramSchurPoly) hn⟩⟩ (partitionEquivSchurIndex (Fin D) n (by simpa using hD) κ)
    = (Nat.card (LRTableau μ₁ (ofPartition κ) μ₂) : S) := by
  subst hn; conv_rhs =>
    rw [← partitionEquivSchurIndex_apply (Fin D) (μ₁.card + μ₂.card) (by simpa using hD) κ]
  refine schurPolyBasis_repr_of_coe_eq_sum (σ := Fin D)
    (c := fun l ↦ (Nat.card (LRTableau μ₁ (ofPartition l) μ₂) : S)) ?_ _
  simp only [diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau, Nat.cast_smul_eq_nsmul]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg _
    ((schurPoly_eq_rename (σ := Fin D) (R := S) l).trans (rename_diagramSchurPoly _ _)).symm
private lemma aeval_C_X_comp {α σ τ R : Type*} [CommSemiring R] (g : α → σ) (p : MvPolynomial α R) :
    aeval (fun i : α ↦ (C (X (g i)) : MvPolynomial τ (MvPolynomial σ R))) p = C (rename g p) := by
  have h : (aeval fun i : α ↦ (C (X (g i)) : MvPolynomial τ (MvPolynomial σ R))) =
      (IsScalarTower.toAlgHom R (MvPolynomial σ R) (MvPolynomial τ (MvPolynomial σ R))).comp
        (rename g) := MvPolynomial.algHom_ext fun _ ↦ by simp
  simpa [Algebra.algebraMap_eq_smul_one] using DFunLike.congr_fun h p
private lemma aeval_X_int {τ S : Type*} [CommRing S] [Algebra ℤ (MvPolynomial τ S)] (p :
    MvPolynomial τ ℤ) : aeval (X : τ → MvPolynomial τ S) p = MvPolynomial.map (Int.castRingHom S) p
    := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eq_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_X]
private lemma rename_finSumFinEquiv_symm_diagramSchurPoly_eq_cauchy_lr {D : ℕ} (outer :
    YoungDiagram) (hD : outer.card ≤ D) : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ
    outer) = ∑ ab ∈ antidiagonal outer.card, ∑ ρ : ab.1.Partition, ∑ ν : ab.2.Partition, (Nat.card
    (LRTableau (ofPartition ρ) outer (ofPartition ν)) : ℤ) • (rename Sum.inl (schurPoly (Fin D) ℤ ρ)
    * rename Sum.inr (schurPoly (Fin D) ℤ ν)) := by
  have hcauchy := sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
    (fun u : Fin D ⊕ Fin D ↦ (C (X u) : Poly3 D)) (X : Fin D → Poly3 D) outer.card
  have hlhs : ∑ κ : outer.card.Partition,
      aeval (fun u : Fin D ⊕ Fin D ↦ (C (X u) : Poly3 D)) (schurPoly (Fin D ⊕ Fin D) ℤ κ) *
        aeval (X : Fin D → Poly3 D) (schurPoly (Fin D) ℤ κ) =
      ∑ κ : outer.card.Partition,
        (schurPoly (Fin D ⊕ Fin D) ℤ κ : Poly2 D) • schurPoly (Fin D) (Poly2 D) κ := by
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    have hc := aeval_C_X_comp (τ := Fin D) id (schurPoly (Fin D ⊕ Fin D) ℤ κ)
    simp only [id_eq, rename_id_apply] at hc
    rw [hc, aeval_X_int, map_schurPoly, ← smul_eq_C_mul]
  let e := Equiv.sumProdDistrib (Fin D) (Fin D) (Fin D)
  have hrhs : aeval (fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2)
        (hsymm ((Fin D ⊕ Fin D) × Fin D) ℤ outer.card) =
      ∑ ab ∈ antidiagonal outer.card, ∑ ρ : ab.1.Partition, ∑ ν : ab.2.Partition,
        (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν) :
          Poly2 D) • (diagramSchurPoly D (Poly2 D) (ofPartition ρ) *
            diagramSchurPoly D (Poly2 D) (ofPartition ν)) := by
    rw [← rename_hsymm _ ℤ outer.card e.symm, hsymm_sum_type, aeval_rename, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_; rw [map_mul, aeval_rename, aeval_rename]
    have h₁ : ((fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2) ∘ ⇑e.symm) ∘
        Sum.inl = fun p ↦ (C (X (Sum.inl p.1)) : Poly3 D) * X p.2 := funext fun _ ↦ rfl
    have h₂ : ((fun p : (Fin D ⊕ Fin D) × Fin D ↦ (C (X p.1) : Poly3 D) * X p.2) ∘ ⇑e.symm) ∘
        Sum.inr = fun p ↦ (C (X (Sum.inr p.1)) : Poly3 D) * X p.2 := funext fun _ ↦ rfl
    rw [h₁, h₂,
      ← sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
        (fun i : Fin D ↦ (C (X (Sum.inl i)) : Poly3 D)) (X : Fin D → Poly3 D) ab.1,
      ← sum_aeval_schurPoly_mul_aeval_schurPoly (R := ℤ)
        (fun j : Fin D ↦ (C (X (Sum.inr j)) : Poly3 D)) (X : Fin D → Poly3 D) ab.2,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [aeval_C_X_comp Sum.inl, aeval_C_X_comp Sum.inr, aeval_X_int, aeval_X_int, map_schurPoly,
      map_schurPoly, smul_eq_C_mul, map_mul, schurPoly_eq_rename (σ := Fin D) (R := Poly2 D) ρ,
      rename_diagramSchurPoly, schurPoly_eq_rename (σ := Fin D) (R := Poly2 D) ν,
      rename_diagramSchurPoly]; ring
  rw [hlhs, hrhs] at hcauchy
  let idx := partitionEquivSchurIndex (Fin D) outer.card (by simpa using hD) (shapePartition outer)
  let uR : symmetricHomogeneousSubmodule (Fin D) (Poly2 D) outer.card :=
    ∑ ab ∈ (antidiagonal outer.card).attach, ∑ ρ : ab.1.1.Partition, ∑ ν : ab.1.2.Partition,
      (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν) : Poly2 D) •
        ⟨diagramSchurPoly D (Poly2 D) (ofPartition ρ) *
          diagramSchurPoly D (Poly2 D) (ofPartition ν),
          mem_symmetricHomogeneousSubmodule.mpr
            ⟨(isSymmetric_diagramSchurPoly D _ _).mul (isSymmetric_diagramSchurPoly D _ _),
              isHomogeneous_of_eq
                (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly)
                (by rw [card_ofPartition, card_ofPartition, mem_antidiagonal.mp ab.2])⟩⟩
  have hrepr : (schurPolyBasis (Fin D) (Poly2 D) outer.card).coord idx uR =
      rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) := by
    rw [Module.Basis.coord_apply, schurPolyBasis_repr_of_coe_eq_sum (σ := Fin D) (p := uR)
      (c := fun κ ↦ (schurPoly (Fin D ⊕ Fin D) ℤ κ : Poly2 D))
      (by
        rw [← Finset.sum_attach (antidiagonal outer.card)] at hcauchy
        simpa only [uR, Submodule.coe_sum, Submodule.coe_smul] using hcauchy.symm) idx,
      partitionEquivSchurIndex_apply, schurPoly_eq_rename, ofPartition_shapePartition]
    let β := (Fintype.equivFin (Fin D ⊕ Fin D)).symm.trans finSumFinEquiv
    have hβ : (Fintype.equivFin (Fin D ⊕ Fin D)).symm = finSumFinEquiv.symm ∘ β :=
      funext fun _ ↦ by simp [β]
    rw [hβ, ← rename_rename, rename_diagramSchurPoly]
  refine hrepr.symm.trans ?_; rw [← Finset.sum_attach (antidiagonal outer.card)]
  simp only [uR, map_sum, LinearMap.map_smul, Module.Basis.coord_apply]
  refine Finset.sum_congr rfl fun ab _ ↦
    Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  have hcard : (ofPartition ρ).card + (ofPartition ν).card = outer.card := by
    rw [card_ofPartition, card_ofPartition, mem_antidiagonal.mp ab.2]
  have hr := repr_diagramSchurPoly_mul_diagramSchurPoly (S := Poly2 D) hD hcard
    (shapePartition outer)
  rw [ofPartition_shapePartition] at hr
  rw [hr, smul_eq_mul, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ]
private lemma skewSchurPoly_eq_sum_lr_int_of_le {inner outer : YoungDiagram} (h : inner ≤ outer) {D
    : ℕ} (hD : outer.card ≤ D) : skewSchurPoly D ℤ inner outer = ∑ ν : (outer.card -
    inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin
    D) ℤ ν := by
  classical
  let t : Finset YoungDiagram :=
    (Finset.range (outer.card + 1)).biUnion fun a ↦ Finset.univ.image (ofPartition (n := a))
  have hdisj : (↑(Finset.range (outer.card + 1)) : Set ℕ).PairwiseDisjoint
      (fun a ↦ Finset.univ.image (ofPartition (n := a))) := by
    intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; rintro μ h₁ h₂
    obtain ⟨_, -, rfl⟩ := mem_image.mp h₁; obtain ⟨_, -, heq⟩ := mem_image.mp h₂
    have hc := congrArg YoungDiagram.card heq
    rw [card_ofPartition, card_ofPartition] at hc; exact hne hc.symm
  have hsub : outer.subdiagrams ⊆ t := fun μ hμ ↦ mem_biUnion.mpr
    ⟨μ.card, mem_range.mpr (Nat.lt_succ_of_le
      (card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hμ)))),
      mem_image.mpr ⟨shapePartition μ, mem_univ _, ofPartition_shapePartition μ⟩⟩
  have hsplit : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) =
      ∑ μ ∈ t, rename Sum.inl (diagramSchurPoly D ℤ μ) *
        rename Sum.inr (skewSchurPoly D ℤ μ outer) := by
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly]
    refine Finset.sum_subset hsub fun μ _ hnot ↦ ?_
    rw [skewSchurPoly_eq_zero_of_not_le (YoungDiagram.mem_subdiagrams.not.mp hnot), map_zero,
      mul_zero]
  have hcauchy : rename finSumFinEquiv.symm (diagramSchurPoly (D + D) ℤ outer) =
      ∑ μ ∈ t, rename Sum.inl (diagramSchurPoly D ℤ μ) *
        rename Sum.inr (∑ ν : (outer.card - μ.card).Partition,
          (Nat.card (LRTableau μ outer (ofPartition ν)) : ℤ) • schurPoly (Fin D) ℤ ν) := by
    rw [rename_finSumFinEquiv_symm_diagramSchurPoly_eq_cauchy_lr outer hD,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ ∑ ρ : a.Partition, ∑ ν : b.Partition,
        (Nat.card (LRTableau (ofPartition ρ) outer (ofPartition ν)) : ℤ) •
          (rename Sum.inl (schurPoly (Fin D) ℤ ρ) * rename Sum.inr (schurPoly (Fin D) ℤ ν))),
      Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_image fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective heq]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [card_ofPartition ρ, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm, schurPoly_eq_rename (σ := Fin D) ρ,
      rename_diagramSchurPoly]
  exact eq_of_sum_rename_inl_diagramSchurPoly_mul_rename_inr_eq
    (hsub (YoungDiagram.mem_subdiagrams.mpr h))
    ((card_le_card (YoungDiagram.cells_subset_iff.mpr h)).trans hD) (hsplit.symm.trans hcauchy)
private lemma skewSchurPoly_eq_sum_lr_int {inner outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) :
    skewSchurPoly e ℤ inner outer = ∑ ν : (outer.card - inner.card).Partition, (Nat.card (LRTableau
    inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin e) ℤ ν :=
  eq_of_le_of_aeval_snoc_zero (fun m ↦ skewSchurPoly m ℤ inner outer)
    (fun m ↦ ∑ ν : (outer.card - inner.card).Partition,
      (Nat.card (LRTableau inner outer (ofPartition ν)) : ℤ) • schurPoly (Fin m) ℤ ν)
    (fun _ ↦ aeval_snoc_zero_skewSchurPoly)
    (fun _ ↦ by simp only [map_sum, map_zsmul, aeval_snoc_zero_schurPoly])
    (le_max_right outer.card e) (skewSchurPoly_eq_sum_lr_int_of_le h (le_max_left outer.card e))

theorem skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly {R : Type*} [CommSemiring R] {inner
    outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) : skewSchurPoly e R inner outer = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    schurPoly (Fin e) R ν := by
  have hnat : skewSchurPoly e ℕ inner outer =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (LRTableau inner outer (ofPartition ν)) • schurPoly (Fin e) ℕ ν :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa [map_skewSchurPoly, map_sum, map_nsmul, map_schurPoly] using
        skewSchurPoly_eq_sum_lr_int h e
  simpa [map_skewSchurPoly, map_sum, map_nsmul, map_schurPoly, Nat.cast_smul_eq_nsmul] using
    congrArg (MvPolynomial.map (Nat.castRingHom R)) hnat

theorem skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly {R : Type*} [CommSemiring R]
    {inner outer : YoungDiagram} (h : inner ≤ outer) (e : ℕ) : skewSchurPoly e R inner outer = ∑ ν :
    (outer.card - inner.card).Partition, (Nat.card (LRTableau inner outer (ofPartition ν)) : R) •
    diagramSchurPoly e R (ofPartition ν) := by
  rw [skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly h e]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [schurPoly_eq_rename, rename_diagramSchurPoly]

end SkewLR

end TauCeti
