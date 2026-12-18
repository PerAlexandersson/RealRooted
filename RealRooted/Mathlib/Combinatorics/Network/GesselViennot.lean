/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Higher Lorentzian binary forms: GesselViennot

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Combinatorics/Network/GesselViennot.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

@[expose] public section

namespace TauCeti

open Finset

universe u v w

section PathWeight

variable {V : Type u} {Q : V → V → Type v} {R : Type w}

/-- pathWeight; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def pathWeight [Monoid R] (w : ∀ x y, Q x y → R) {s t : V} (p : ArrowWalk Q s t) : R :=
  (p.arrows.map fun a ↦ w a.1 a.2.1 a.2.2).prod

theorem pathWeight_def [Monoid R] (w : ∀ x y, Q x y → R) {s t : V} (p : ArrowWalk Q s t) :
    pathWeight w p = (p.arrows.map fun a ↦ w a.1 a.2.1 a.2.2).prod := rfl

@[simp, grind =]
theorem pathWeight_nil [Monoid R] (w : ∀ x y, Q x y → R) (s : V) :
    pathWeight w (ArrowWalk.nil s : ArrowWalk Q s s) = 1 := by simp [pathWeight_def]

@[simp, grind =]
theorem pathWeight_cons [Monoid R] (w : ∀ x y, Q x y → R) {s t x : V}
    (p : ArrowWalk Q s t) (e : Q t x) :
    pathWeight w (p.cons e) = pathWeight w p * w t x e := by simp [pathWeight_def]

@[simp, grind =]
theorem pathWeight_comp [Monoid R] (w : ∀ x y, Q x y → R) {s t x : V}
    (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    pathWeight w (p.comp q) = pathWeight w p * pathWeight w q := by simp [pathWeight_def]

theorem finite_arrowWalk_of_isAcyclic [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (s t : V) : Finite (ArrowWalk Q s t) :=
  @Finite.of_injective _ _ (@finite_paths_of_isAcyclic V ⟨Q⟩ _ _ hacyc)
    (fun p : ArrowWalk Q s t ↦ ⟨s, t, p⟩) fun _ _ h ↦ by simpa using h

/-- arrowWalkFinset; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def arrowWalkFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (s t : V) : Finset (ArrowWalk Q s t) :=
  have := finite_arrowWalk_of_isAcyclic hacyc s t
  @Finset.univ (ArrowWalk Q s t) (Fintype.ofFinite (ArrowWalk Q s t))

@[simp]
theorem mem_arrowWalkFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {s t : V} (p : ArrowWalk Q s t) :
    p ∈ arrowWalkFinset hacyc s t :=
  have := finite_arrowWalk_of_isAcyclic hacyc s t
  @Finset.mem_univ (ArrowWalk Q s t) (Fintype.ofFinite (ArrowWalk Q s t)) p

/-- totalPathWeight; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def totalPathWeight [Finite V] [∀ x y, Finite (Q x y)] [CommSemiring R]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (s t : V) : R :=
  ∑ p ∈ arrowWalkFinset hacyc s t, pathWeight w p

theorem totalPathWeight_def [Finite V] [∀ x y, Finite (Q x y)] [CommSemiring R]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (s t : V) :
    totalPathWeight hacyc w s t = ∑ p ∈ arrowWalkFinset hacyc s t, pathWeight w p := rfl

theorem totalPathWeight_eq_zero_of_isEmpty [Finite V] [∀ x y, Finite (Q x y)] [CommSemiring R]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) {s t : V}
    (hempty : IsEmpty (ArrowWalk Q s t)) :
    totalPathWeight hacyc w s t = 0 :=
  Finset.sum_eq_zero fun p _ ↦ (hempty.false p).elim

theorem arrowWalk_comp_inj_of_isAcyclic (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {s v t : V}
    {p₁ q₁ : ArrowWalk Q s v} {p₂ q₂ : ArrowWalk Q v t}
    (h : p₁.comp p₂ = q₁.comp q₂) : p₁ = q₁ ∧ p₂ = q₂ := by
  let _ : _root_.Quiver V := ⟨Q⟩
  have hlen : p₁.length = q₁.length := by
    by_contra hne
    wlog hlt : p₁.length < q₁.length generalizing p₁ q₁ p₂ q₂
    · exact this h.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne))
    have hnd := @Quiver.IsAcyclic.vertices_nodup V ⟨Q⟩ hacyc s t (q₁.comp q₂)
    have hlt_v : p₁.length < (q₁.comp q₂).vertices.length := by rw [← h]; simp
    have hget₁' : (q₁.comp q₂).vertices[p₁.length]'hlt_v = v := by
      simpa [h] using (by simp : (p₁.comp p₂).vertices[p₁.length]'(by simp) = v)
    have hinj := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨p₁.length, hlt_v⟩)
      (a₂ := ⟨q₁.length, by simp⟩) (hget₁'.trans (by simp))
    exact hlt.ne (congrArg Fin.val hinj)
  have hlen₂ : @_root_.Quiver.Path.length V ⟨Q⟩ v t p₂ =
      @_root_.Quiver.Path.length V ⟨Q⟩ v t q₂ := by
    have hlen₁ : @_root_.Quiver.Path.length V ⟨Q⟩ s v p₁ =
      @_root_.Quiver.Path.length V ⟨Q⟩ s v q₁ := hlen
    have htot := (@_root_.Quiver.Path.length_comp V ⟨Q⟩ s v p₁ t p₂).symm.trans
      ((congrArg (@_root_.Quiver.Path.length V ⟨Q⟩ s t) h).trans
        (@_root_.Quiver.Path.length_comp V ⟨Q⟩ s v q₁ t q₂))
    lia
  induction p₂ with
  | nil =>
    obtain rfl := _root_.Quiver.Path.eq_nil_of_length_zero q₂ hlen₂.symm
    exact ⟨h, rfl⟩
  | @cons x y p₂' e ih =>
    cases q₂ with
    | nil => simp at hlen₂
    | @cons x' _ q₂' e' =>
      have hcons : (p₁.comp p₂').cons e = (q₁.comp q₂').cons e' := h
      obtain rfl : x = x' := _root_.Quiver.Path.obj_eq_of_cons_eq_cons hcons
      obtain ⟨hcomp', he'⟩ := (_root_.Quiver.Path.cons.inj hcons).2
      obtain rfl : e = e' := eq_of_heq he'
      simp only [_root_.Quiver.Path.length_cons] at hlen₂
      obtain ⟨rfl, rfl⟩ := ih (eq_of_heq hcomp') (by lia)
      exact ⟨rfl, rfl⟩

/-- splitPrefix; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def splitPrefix {s t v : V} (p : ArrowWalk Q s t) (hv : v ∈ p.vertices) :
    ArrowWalk Q s v :=
  (@_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ s t p v hv).choose

/-- splitSuffix; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def splitSuffix {s t v : V} (p : ArrowWalk Q s t) (hv : v ∈ p.vertices) :
    ArrowWalk Q v t :=
  (@_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ s t p v hv).choose_spec.choose

@[simp]
theorem splitPrefix_comp_splitSuffix {s t v : V} (p : ArrowWalk Q s t) (hv : v ∈ p.vertices) :
    (splitPrefix p hv).comp (splitSuffix p hv) = p :=
  (@_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ s t p v hv).choose_spec.choose_spec.symm

theorem splitPrefix_splitSuffix_eq_of_comp (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {s t v : V}
    {p : ArrowWalk Q s t} (hv : v ∈ p.vertices) (p₁ : ArrowWalk Q s v) (p₂ : ArrowWalk Q v t)
    (hp : p = p₁.comp p₂) :
    splitPrefix p hv = p₁ ∧ splitSuffix p hv = p₂ :=
  arrowWalk_comp_inj_of_isAcyclic hacyc ((splitPrefix_comp_splitSuffix p hv).trans hp)

end PathWeight

section LGVInvolution

variable {V : Type u} {Q : V → V → Type v} {R : Type w} {r : ℕ}

/-- AreVertexDisjoint; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def AreVertexDisjoint {s₁ t₁ s₂ t₂ : V} (p : ArrowWalk Q s₁ t₁) (q : ArrowWalk Q s₂ t₂) : Prop :=
  p.vertices.Disjoint q.vertices

@[simp, grind =]
theorem areVertexDisjoint_iff {s₁ t₁ s₂ t₂ : V} {p : ArrowWalk Q s₁ t₁} {q : ArrowWalk Q s₂ t₂} :
    AreVertexDisjoint p q ↔ ∀ v, v ∈ p.vertices → v ∉ q.vertices := .rfl

theorem AreVertexDisjoint.symm {s₁ t₁ s₂ t₂ : V} {p : ArrowWalk Q s₁ t₁} {q : ArrowWalk Q s₂ t₂}
    (h : AreVertexDisjoint p q) : AreVertexDisjoint q p := List.Disjoint.symm h

/-- PathTuple; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
abbrev PathTuple (Q : V → V → Type v) (A B : Fin r → V) (σ : Equiv.Perm (Fin r)) : Type (max u v) :=
  ∀ i : Fin r, ArrowWalk Q (A i) (B (σ i))

theorem finite_pathTuple_of_isAcyclic [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) (σ : Equiv.Perm (Fin r)) :
    Finite (PathTuple Q A B σ) := by
  have := fun i : Fin r ↦ finite_arrowWalk_of_isAcyclic hacyc (A i) (B (σ i))
  exact Pi.finite

/-- pathTupleFinset; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def pathTupleFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) (σ : Equiv.Perm (Fin r)) :
    Finset (PathTuple Q A B σ) :=
  have := finite_pathTuple_of_isAcyclic hacyc A B σ
  @Finset.univ (PathTuple Q A B σ) (Fintype.ofFinite (PathTuple Q A B σ))

@[simp]
theorem mem_pathTupleFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) : P ∈ pathTupleFinset hacyc A B σ :=
  have := finite_pathTuple_of_isAcyclic hacyc A B σ
  @Finset.mem_univ (PathTuple Q A B σ) (Fintype.ofFinite (PathTuple Q A B σ)) P

/-- pathTupleWeight; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def pathTupleWeight [CommMonoid R] (w : ∀ x y, Q x y → R) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ) : R :=
  ∏ i : Fin r, pathWeight w (P i)

theorem pathTupleWeight_def [CommMonoid R] (w : ∀ x y, Q x y → R) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ) :
    pathTupleWeight w P = ∏ i : Fin r, pathWeight w (P i) := rfl

/-- IsNonIntersecting; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def IsNonIntersecting {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ) : Prop :=
  Pairwise fun i j ↦ AreVertexDisjoint (P i) (P j)

@[simp, grind =]
theorem isNonIntersecting_iff {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    {P : PathTuple Q A B σ} :
    IsNonIntersecting P ↔ ∀ ⦃i j : Fin r⦄, i ≠ j → AreVertexDisjoint (P i) (P j) := .rfl

theorem isNonIntersecting_iff_forall_lt {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    {P : PathTuple Q A B σ} :
    IsNonIntersecting P ↔ ∀ ⦃i j : Fin r⦄, i < j → AreVertexDisjoint (P i) (P j) :=
  ⟨fun h _ _ hij ↦ h hij.ne, fun h _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun hlt ↦ h hlt)
    fun hgt ↦ (h hgt).symm⟩

/-- nonIntersectingFinset; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def nonIntersectingFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) (σ : Equiv.Perm (Fin r)) :
    Finset (PathTuple Q A B σ) := by
  classical exact (pathTupleFinset hacyc A B σ).filter IsNonIntersecting

theorem nonIntersectingFinset_def [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (A B : Fin r → V) (σ : Equiv.Perm (Fin r)) :
    nonIntersectingFinset hacyc A B σ =
      (by classical exact (pathTupleFinset hacyc A B σ).filter IsNonIntersecting) := rfl

@[simp, grind =]
theorem mem_nonIntersectingFinset [Finite V] [∀ x y, Finite (Q x y)]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    {P : PathTuple Q A B σ} :
    P ∈ nonIntersectingFinset hacyc A B σ ↔ IsNonIntersecting P := by
  classical simp [nonIntersectingFinset_def]

/-- SignedPathTuple; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
abbrev SignedPathTuple (Q : V → V → Type v) (A B : Fin r → V) : Type (max u v) :=
  Σ σ : Equiv.Perm (Fin r), PathTuple Q A B σ

/-- ArrowWalk.castTarget; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def ArrowWalk.castTarget {s t₁ t₂ : V} (h : t₁ = t₂) (p : ArrowWalk Q s t₁) : ArrowWalk Q s t₂ :=
  h ▸ p

@[simp]
theorem ArrowWalk.castTarget_rfl {s t : V} (p : ArrowWalk Q s t) :
    ArrowWalk.castTarget rfl p = p := rfl

@[simp]
theorem ArrowWalk.vertices_castTarget {s t₁ t₂ : V} (h : t₁ = t₂) (p : ArrowWalk Q s t₁) :
    (ArrowWalk.castTarget h p).vertices = p.vertices := by cases h; rfl

@[simp]
theorem pathWeight_castTarget [Monoid R] (w : ∀ x y, Q x y → R) {s t₁ t₂ : V}
    (h : t₁ = t₂) (p : ArrowWalk Q s t₁) :
    pathWeight w (ArrowWalk.castTarget h p) = pathWeight w p := by cases h; rfl

@[simp]
theorem ArrowWalk.castTarget_castTarget {s t₁ t₂ t₃ : V} (h₁ : t₁ = t₂) (h₂ : t₂ = t₃)
    (p : ArrowWalk Q s t₁) :
    ArrowWalk.castTarget h₂ (ArrowWalk.castTarget h₁ p) = ArrowWalk.castTarget (h₁.trans h₂) p := by
  cases h₁; cases h₂; rfl

/-- swapPathTails; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def swapPathTails {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) {i j : Fin r} (hij : i ≠ j) {v : V}
    (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    PathTuple Q A B (σ * Equiv.swap i j) := by
  classical
  intro k
  by_cases hki : k = i
  · subst hki
    exact ArrowWalk.castTarget
      (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap k j) k).trans
        (congrArg σ (Equiv.swap_apply_left k j)))).symm
      ((splitPrefix (P k) hvi).comp (splitSuffix (P j) hvj))
  · by_cases hkj : k = j
    · subst hkj
      exact ArrowWalk.castTarget
        (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i k) k).trans
          (congrArg σ (Equiv.swap_apply_right i k)))).symm
        ((splitPrefix (P k) hvj).comp (splitSuffix (P i) hvi))
    · exact ArrowWalk.castTarget
        (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) k).trans
          (congrArg σ (Equiv.swap_apply_of_ne_of_ne hki hkj)))).symm (P k)

@[simp]
theorem swapPathTails_apply_left {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) {i j : Fin r} (hij : i ≠ j) {v : V}
    (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    swapPathTails P hij hvi hvj i =
      ArrowWalk.castTarget
        (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) i).trans
          (congrArg σ (Equiv.swap_apply_left i j)))).symm
        ((splitPrefix (P i) hvi).comp (splitSuffix (P j) hvj)) := by
  classical simp [swapPathTails]

@[simp]
theorem swapPathTails_apply_right {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) {i j : Fin r} (hij : i ≠ j) {v : V}
    (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    swapPathTails P hij hvi hvj j =
      ArrowWalk.castTarget
        (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) j).trans
          (congrArg σ (Equiv.swap_apply_right i j)))).symm
        ((splitPrefix (P j) hvj).comp (splitSuffix (P i) hvi)) := by
  classical simp [swapPathTails, hij.symm]

@[simp]
theorem swapPathTails_apply_of_ne {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) {i j k : Fin r} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {v : V}
    (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    swapPathTails P hij hvi hvj k =
      ArrowWalk.castTarget
        (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) k).trans
          (congrArg σ (Equiv.swap_apply_of_ne_of_ne hki hkj)))).symm (P k) := by
  classical simp [swapPathTails, hki, hkj]

theorem pathTupleWeight_swapPathTails [CommMonoid R] (w : ∀ x y, Q x y → R)
    {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ) {i j : Fin r}
    (hij : i ≠ j) {v : V} (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    pathTupleWeight w (swapPathTails P hij hvi hvj) = pathTupleWeight w P := by
  rw [pathTupleWeight_def, pathTupleWeight_def]
  have hi_mem : i ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ.erase i : Finset (Fin r)) :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  symm
  rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest :
      ∏ k ∈ (Finset.univ.erase i).erase j, pathWeight w (swapPathTails P hij hvi hvj k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, pathWeight w (P k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [swapPathTails_apply_of_ne P hij (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        (Finset.mem_erase.mp hk).1 hvi hvj, pathWeight_castTarget]
  rw [hrest, swapPathTails_apply_left, swapPathTails_apply_right, pathWeight_castTarget,
    pathWeight_castTarget, pathWeight_comp, pathWeight_comp]
  have hpi : pathWeight w (P i) =
      pathWeight w (splitPrefix (P i) hvi) * pathWeight w (splitSuffix (P i) hvi) := by
    conv_lhs => rw [← splitPrefix_comp_splitSuffix (P i) hvi, pathWeight_comp]
  have hpj : pathWeight w (P j) =
      pathWeight w (splitPrefix (P j) hvj) * pathWeight w (splitSuffix (P j) hvj) := by
    conv_lhs => rw [← splitPrefix_comp_splitSuffix (P j) hvj, pathWeight_comp]
  rw [hpi, hpj]; ac_rfl

private lemma mem_vertices_comp_iff {s v t w : V} (p₁ : ArrowWalk Q s v) (p₂ : ArrowWalk Q v t) :
    w ∈ (p₁.comp p₂).vertices ↔ w ∈ p₁.vertices ∨ w ∈ p₂.vertices := by
  rw [ArrowWalk.vertices_comp, List.mem_append]
  have hend : p₁.vertices.dropLast ++ [v] = p₁.vertices :=
    @_root_.Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ s v p₁
  constructor
  · rintro (hw | hw)
    · left; rw [← hend]; exact List.mem_append_left _ hw
    · exact Or.inr hw
  · rintro (hw | hw)
    · rw [← hend, List.mem_append, List.mem_singleton] at hw
      exact hw.elim Or.inl fun hwv ↦
        Or.inr (hwv ▸ @_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v t p₂)
    · exact Or.inr hw

private lemma mem_vertices_splitPrefix_of_mem {s t v w : V} {p : ArrowWalk Q s t}
    (hv : v ∈ p.vertices) (hw : w ∈ (splitPrefix p hv).vertices) : w ∈ p.vertices :=
  splitPrefix_comp_splitSuffix p hv ▸ (mem_vertices_comp_iff _ _).mpr (Or.inl hw)

private lemma mem_vertices_splitSuffix_of_mem {s t v w : V} {p : ArrowWalk Q s t}
    (hv : v ∈ p.vertices) (hw : w ∈ (splitSuffix p hv).vertices) : w ∈ p.vertices :=
  splitPrefix_comp_splitSuffix p hv ▸ (mem_vertices_comp_iff _ _).mpr (Or.inr hw)

private lemma length_splitPrefix_lt_vertices_length {s t v : V} (p : ArrowWalk Q s t)
    (hv : v ∈ p.vertices) : (splitPrefix p hv).length < p.vertices.length := by
  let _ : _root_.Quiver V := ⟨Q⟩
  have hlen : ((splitPrefix p hv).comp (splitSuffix p hv)).length = p.length :=
    congrArg ArrowWalk.length (splitPrefix_comp_splitSuffix p hv)
  have hcomp : ((splitPrefix p hv).comp (splitSuffix p hv)).length =
      (splitPrefix p hv).length + (splitSuffix p hv).length :=
    @_root_.Quiver.Path.length_comp V ⟨Q⟩ s v (splitPrefix p hv) t (splitSuffix p hv)
  have hver : p.vertices.length = p.length + 1 :=
    @_root_.Quiver.Path.vertices_length V ⟨Q⟩ s t p
  lia

private lemma getElem_vertices_length_splitPrefix {s t v : V} (p : ArrowWalk Q s t)
    (hv : v ∈ p.vertices) :
    p.vertices[(splitPrefix p hv).length]'(length_splitPrefix_lt_vertices_length p hv) = v := by
  let _ : _root_.Quiver V := ⟨Q⟩
  have hget : ((splitPrefix p hv).comp (splitSuffix p hv)).vertices[(splitPrefix p hv).length]'(by
      simp only [_root_.Quiver.Path.vertices_length, _root_.Quiver.Path.length_comp]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)) = v :=
    @_root_.Quiver.Path.vertices_comp_get_length_eq V ⟨Q⟩ s t v (splitPrefix p hv)
      (splitSuffix p hv) _
  simpa only [splitPrefix_comp_splitSuffix p hv] using hget

private lemma getElem_vertices_comp_left {s v t : V} (p₁ : ArrowWalk Q s v) (p₂ : ArrowWalk Q v t)
    {k : ℕ} (hk : k < p₁.length) :
    (p₁.comp p₂).vertices[k]'(by
      let _ : _root_.Quiver V := ⟨Q⟩
      simp only [_root_.Quiver.Path.vertices_length, _root_.Quiver.Path.length_comp]
      exact Nat.lt_succ_of_le (hk.le.trans (Nat.le_add_right _ _))) =
      p₁.vertices[k]'(by
        let _ : _root_.Quiver V := ⟨Q⟩
        simp only [_root_.Quiver.Path.vertices_length]; exact Nat.lt_succ_of_lt hk) := by
  let _ : _root_.Quiver V := ⟨Q⟩
  have hdl : k < p₁.vertices.dropLast.length := by
    simp only [List.length_dropLast, _root_.Quiver.Path.vertices_length]; exact hk
  simp only [_root_.Quiver.Path.vertices_comp]
  rw [List.getElem_append_left hdl, List.getElem_dropLast hdl]

private lemma exists_lt_length_of_mem_splitPrefix_ne {s t v w : V} {p : ArrowWalk Q s t}
    (hv : v ∈ p.vertices) (hw : w ∈ (splitPrefix p hv).vertices) (hwv : w ≠ v) :
    ∃ (k : ℕ) (hk : k < (splitPrefix p hv).length),
      p.vertices[k]'(hk.trans (length_splitPrefix_lt_vertices_length p hv)) = w := by
  let _ : _root_.Quiver V := ⟨Q⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.exists_mem_iff_getElem.mp ⟨w, hw, rfl⟩
  have hlen_pre : (splitPrefix p hv).vertices.length = (splitPrefix p hv).length + 1 :=
    @_root_.Quiver.Path.vertices_length V ⟨Q⟩ s v (splitPrefix p hv)
  have hk_ne : k ≠ (splitPrefix p hv).length := by
    rintro rfl; apply hwv
    have hlast : (splitPrefix p hv).vertices.getLast
        (@_root_.Quiver.Path.vertices_ne_nil V ⟨Q⟩ s v _) = v := by simp
    rw [List.getLast_eq_getElem] at hlast; simpa [hlen_pre] using hlast
  have hk : k < (splitPrefix p hv).length := by lia
  exact ⟨k, hk, by
    simpa only [splitPrefix_comp_splitSuffix p hv] using
      getElem_vertices_comp_left (splitPrefix p hv) (splitSuffix p hv) hk⟩

private lemma castTarget_comp_right {s v t₁ t₂ : V} (h : t₁ = t₂)
    (p₁ : ArrowWalk Q s v) (p₂ : ArrowWalk Q v t₁) :
    ArrowWalk.castTarget h (p₁.comp p₂) = p₁.comp (ArrowWalk.castTarget h p₂) := by
  cases h; rfl

theorem swapPathTails_involutive (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ) {i j : Fin r} (hij : i ≠ j) {v : V}
    (hvi : v ∈ (P i).vertices) (hvj : v ∈ (P j).vertices) :
    let P' := swapPathTails P hij hvi hvj
    have hvi' : v ∈ (P' i).vertices := by
      simp only [P', swapPathTails_apply_left, ArrowWalk.vertices_castTarget]
      exact (mem_vertices_comp_iff _ _).mpr
        (Or.inr (@_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v _ _))
    have hvj' : v ∈ (P' j).vertices := by
      simp only [P', swapPathTails_apply_right, ArrowWalk.vertices_castTarget]
      exact (mem_vertices_comp_iff _ _).mpr
        (Or.inr (@_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v _ _))
    (⟨(σ * Equiv.swap i j) * Equiv.swap i j, swapPathTails P' hij hvi' hvj'⟩ :
        SignedPathTuple Q A B) = ⟨σ, P⟩ := by
  let _ : _root_.Quiver V := ⟨Q⟩
  intro P' hvi' hvj'
  have hperm_cancel : (σ * Equiv.swap i j) * Equiv.swap i j = σ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hcast_apply : ∀ {τ₁ τ₂ : Equiv.Perm (Fin r)} (hτ : τ₁ = τ₂)
      (Q' : PathTuple Q A B τ₁) (k : Fin r),
      (cast (congrArg (PathTuple Q A B) hτ) Q') k =
        ArrowWalk.castTarget (congrArg (fun τ ↦ B (τ k)) hτ) (Q' k) := by
    rintro τ₁ _ rfl Q' k; rfl
  refine Sigma.ext hperm_cancel (heq_of_cast_eq (congrArg (PathTuple Q A B) hperm_cancel) ?_)
  funext k
  change (cast (congrArg (PathTuple Q A B) hperm_cancel) (swapPathTails P' hij hvi' hvj')) k = P k
  rw [hcast_apply hperm_cancel]
  have hPi' : P' i = (splitPrefix (P i) hvi).comp
      (ArrowWalk.castTarget (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) i).trans
        (congrArg σ (Equiv.swap_apply_left i j)))).symm (splitSuffix (P j) hvj)) := by
    change swapPathTails P hij hvi hvj i = _; rw [swapPathTails_apply_left, castTarget_comp_right]
  have hPj' : P' j = (splitPrefix (P j) hvj).comp
      (ArrowWalk.castTarget (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) j).trans
        (congrArg σ (Equiv.swap_apply_right i j)))).symm (splitSuffix (P i) hvi)) := by
    change swapPathTails P hij hvi hvj j = _; rw [swapPathTails_apply_right, castTarget_comp_right]
  obtain ⟨hpre_i, hsuf_i⟩ := splitPrefix_splitSuffix_eq_of_comp hacyc hvi' _ _ hPi'
  obtain ⟨hpre_j, hsuf_j⟩ := splitPrefix_splitSuffix_eq_of_comp hacyc hvj' _ _ hPj'
  have hcomp_cast : ∀ {s t₁ t₂ : V} (h₁ : t₁ = t₂) (h₂ : t₂ = t₁)
      (q₁ : ArrowWalk Q s v) (q₂ : ArrowWalk Q v t₁),
      ArrowWalk.castTarget h₂ (q₁.comp (ArrowWalk.castTarget h₁ q₂)) = q₁.comp q₂ := by
    rintro s t₁ _ rfl h₂ q₁ q₂; cases Subsingleton.elim h₂ rfl; rfl
  by_cases hki : k = i
  · subst hki
    rw [swapPathTails_apply_left, ArrowWalk.castTarget_castTarget, hpre_i, hsuf_j,
      hcomp_cast, splitPrefix_comp_splitSuffix]
  · by_cases hkj : k = j
    · subst hkj
      rw [swapPathTails_apply_right, ArrowWalk.castTarget_castTarget, hpre_j, hsuf_i,
        hcomp_cast, splitPrefix_comp_splitSuffix]
    · rw [swapPathTails_apply_of_ne P' hij hki hkj hvi' hvj']
      have hPk' : P' k = ArrowWalk.castTarget
          (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) k).trans
            (congrArg σ (Equiv.swap_apply_of_ne_of_ne hki hkj)))).symm (P k) :=
        swapPathTails_apply_of_ne P hij hki hkj hvi hvj
      rw [hPk', ArrowWalk.castTarget_castTarget, ArrowWalk.castTarget_castTarget]
      exact ArrowWalk.castTarget_rfl (P k)

private def hasLaterIntersection {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    (P : PathTuple Q A B σ) (i : Fin r) : Prop :=
  ∃ j : Fin r, i < j ∧ ¬ AreVertexDisjoint (P i) (P j)

private lemma exists_hasLaterIntersection_of_not_isNonIntersecting {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} {P : PathTuple Q A B σ} (hnot : ¬ IsNonIntersecting P) :
    ∃ i : Fin r, hasLaterIntersection P i := by
  rw [isNonIntersecting_iff_forall_lt] at hnot; push Not at hnot
  obtain ⟨i, j, hij, hdisj⟩ := hnot; exact ⟨i, j, hij, hdisj⟩

/-- IsFirstCollision; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
def IsFirstCollision {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} (P : PathTuple Q A B σ)
    (i j : Fin r) (v : V) : Prop :=
  ∃ hvi : v ∈ (P i).vertices, v ∈ (P j).vertices ∧ i < j ∧
    (∀ i' < i, ∀ j' > i', AreVertexDisjoint (P i') (P j')) ∧
    (∀ w ∈ (splitPrefix (P i) hvi).vertices, w ≠ v → ∀ j' > i, w ∉ (P j').vertices) ∧
    (∀ j', i < j' → j' < j → v ∉ (P j').vertices)

theorem IsFirstCollision.unique {A B : Fin r → V} {σ : Equiv.Perm (Fin r)}
    {P : PathTuple Q A B σ} {i₁ j₁ i₂ j₂ : Fin r} {v₁ v₂ : V}
    (h₁ : IsFirstCollision P i₁ j₁ v₁) (h₂ : IsFirstCollision P i₂ j₂ v₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
  obtain ⟨hvi₁, hvj₁, hij₁, hmin_i₁, hmin_v₁, hmin_j₁⟩ := h₁
  obtain ⟨hvi₂, hvj₂, hij₂, hmin_i₂, hmin_v₂, hmin_j₂⟩ := h₂
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (areVertexDisjoint_iff.mp (hmin_i₂ i₁ hlt j₁ hij₁) v₁ hvi₁ hvj₁)
    · rfl
    · exact False.elim (areVertexDisjoint_iff.mp (hmin_i₁ i₂ hgt j₂ hij₂) v₂ hvi₂ hvj₂)
  subst hi_eq
  have hv_mem_of_lt : ∀ {u₁ u₂ : V} (hu₁ : u₁ ∈ (P i₁).vertices) (hu₂ : u₂ ∈ (P i₁).vertices),
      (splitPrefix (P i₁) hu₁).length < (splitPrefix (P i₁) hu₂).length →
      u₁ ∈ (splitPrefix (P i₁) hu₂).vertices := by
    let _ : _root_.Quiver V := ⟨Q⟩
    intro u₁ u₂ hu₁ hu₂ hlt
    have hg₁ := getElem_vertices_length_splitPrefix (P i₁) hu₁
    have hg_pre := getElem_vertices_comp_left (splitPrefix (P i₁) hu₂) (splitSuffix (P i₁) hu₂) hlt
    have hmem := List.getElem_mem (l := (splitPrefix (P i₁) hu₂).vertices)
      (n := (splitPrefix (P i₁) hu₁).length) (by
        rw [@_root_.Quiver.Path.vertices_length V ⟨Q⟩ _ _ (splitPrefix (P i₁) hu₂)]
        exact Nat.lt_succ_of_lt hlt)
    rw [← hg_pre] at hmem
    simpa only [splitPrefix_comp_splitSuffix (P i₁) hu₂, hg₁] using hmem
  have hv_eq : v₁ = v₂ := by
    by_contra hne
    have hg₁ := getElem_vertices_length_splitPrefix (P i₁) hvi₁
    have hg₂ := getElem_vertices_length_splitPrefix (P i₁) hvi₂
    have hlen_ne : (splitPrefix (P i₁) hvi₁).length ≠ (splitPrefix (P i₁) hvi₂).length :=
      fun heq ↦ hne (by rw [← hg₁, ← hg₂]; congr 1)
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
    · exact hmin_v₂ v₁ (hv_mem_of_lt hvi₁ hvi₂ hlt) hne j₁ hij₁ hvj₁
    · exact hmin_v₁ v₂ (hv_mem_of_lt hvi₂ hvi₁ hgt) (Ne.symm hne) j₂ hij₂ hvj₂
  subst hv_eq
  refine ⟨rfl, ?_, rfl⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact False.elim (hmin_j₂ j₁ hij₁ hlt hvj₁)
  · rfl
  · exact False.elim (hmin_j₁ j₂ hij₂ hgt hvj₂)

theorem exists_isFirstCollision_of_not_isNonIntersecting (hacyc : @Quiver.IsAcyclic V ⟨Q⟩)
    {A B : Fin r → V} {σ : Equiv.Perm (Fin r)} {P : PathTuple Q A B σ}
    (hnot : ¬ IsNonIntersecting P) :
    ∃ i j v, IsFirstCollision P i j v := by
  classical
  let _ : _root_.Quiver V := ⟨Q⟩
  have hex_i := exists_hasLaterIntersection_of_not_isNonIntersecting hnot
  let S_i : Finset (Fin r) := Finset.univ.filter (hasLaterIntersection P)
  have hS_i : S_i.Nonempty := by
    obtain ⟨i, hi⟩ := hex_i
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := S_i.min' hS_i
  have hi_prop : hasLaterIntersection P i := (Finset.mem_filter.mp (Finset.min'_mem S_i hS_i)).2
  have hi_min : ∀ i' < i, ∀ j' > i', AreVertexDisjoint (P i') (P j') := by
    intro i' hi' j' hj'
    by_contra hcol
    exact not_le_of_gt hi'
      (Finset.min'_le S_i i' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', j', hj', hcol⟩))
  let S_k : Finset (Fin (P i).vertices.length) :=
    Finset.univ.filter fun k ↦ ∃ j' > i, (P i).vertices[k.1]'k.2 ∈ (P j').vertices
  have hS_k : S_k.Nonempty := by
    obtain ⟨j', hj', hndisj⟩ := hi_prop
    rw [areVertexDisjoint_iff] at hndisj
    push Not at hndisj
    obtain ⟨w, hwi, hwj⟩ := hndisj
    obtain ⟨k, hk, rfl⟩ := List.exists_mem_iff_getElem.mp ⟨w, hwi, rfl⟩
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hwj⟩⟩
  let k₀ := S_k.min' hS_k
  let v : V := (P i).vertices[k₀.1]'k₀.2
  have hvi : v ∈ (P i).vertices := List.getElem_mem k₀.2
  have hk₀_prop : ∃ j' > i, v ∈ (P j').vertices :=
    (Finset.mem_filter.mp (Finset.min'_mem S_k hS_k)).2
  let S_j : Finset (Fin r) := Finset.univ.filter fun j' ↦ i < j' ∧ v ∈ (P j').vertices
  have hS_j : S_j.Nonempty := by
    obtain ⟨j', hj', hvj'⟩ := hk₀_prop
    exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hvj'⟩⟩
  let j := S_j.min' hS_j
  obtain ⟨hij, hvj⟩ := (Finset.mem_filter.mp (Finset.min'_mem S_j hS_j)).2
  have hj_min : ∀ j', i < j' → j' < j → v ∉ (P j').vertices := by
    intro j' hij' hj'j hvj'
    exact not_le_of_gt hj'j (Finset.min'_le S_j j'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij', hvj'⟩))
  have hnd : (P i).vertices.Nodup := @Quiver.IsAcyclic.vertices_nodup V ⟨Q⟩ hacyc _ _ (P i)
  have hlen_eq : (splitPrefix (P i) hvi).length = k₀.1 := by
    have hg_pre := getElem_vertices_length_splitPrefix (P i) hvi
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨(splitPrefix (P i) hvi).length, length_splitPrefix_lt_vertices_length (P i) hvi⟩)
      (a₂ := k₀) hg_pre
    exact congrArg Fin.val hinj
  refine ⟨i, j, v, hvi, hvj, hij, hi_min, ?_, hj_min⟩
  intro w hw hwv j' hj' hwj'
  obtain ⟨k, hk_lt, hgk⟩ := exists_lt_length_of_mem_splitPrefix_ne hvi hw hwv
  have hk_lt_k₀ : k < k₀.1 := hlen_eq ▸ hk_lt
  have hk_lt_len : k < (P i).vertices.length := hk_lt_k₀.trans k₀.2
  have hmem_Sk : (⟨k, hk_lt_len⟩ : Fin (P i).vertices.length) ∈ S_k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', ?_⟩
    simpa [hgk] using hwj'
  have hle : k₀.1 ≤ k := Fin.le_def.mp (Finset.min'_le S_k ⟨k, hk_lt_len⟩ hmem_Sk)
  exact not_lt_of_ge hle hk_lt_k₀

theorem IsFirstCollision.swapPathTails (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} {P : PathTuple Q A B σ} {i j : Fin r} {v : V}
    (hcol : IsFirstCollision P i j v) :
    let hvi := hcol.choose
    let hvj := hcol.choose_spec.1
    let hij := hcol.choose_spec.2.1
    IsFirstCollision (TauCeti.swapPathTails P hij.ne hvi hvj) i j v := by
  let _ : _root_.Quiver V := ⟨Q⟩
  intro hvi hvj hij
  obtain ⟨_, _, hmin_i, hmin_v, hmin_j⟩ := hcol.choose_spec
  set P' := TauCeti.swapPathTails P hij.ne hvi hvj
  have hvi' : v ∈ (P' i).vertices := by
    simp only [P', swapPathTails_apply_left, ArrowWalk.vertices_castTarget]
    exact (mem_vertices_comp_iff _ _).mpr
      (Or.inr (@_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v _ _))
  have hvj' : v ∈ (P' j).vertices := by
    simp only [P', swapPathTails_apply_right, ArrowWalk.vertices_castTarget]
    exact (mem_vertices_comp_iff _ _).mpr
      (Or.inr (@_root_.Quiver.Path.start_mem_vertices V ⟨Q⟩ v _ _))
  have hsub_ij : ∀ {k : Fin r} {w : V}, (k = i ∨ k = j) → w ∈ (P' k).vertices →
      w ∈ (P i).vertices ∨ w ∈ (P j).vertices := by
    rintro k w (rfl | rfl) hw
    · simp only [P', swapPathTails_apply_left, ArrowWalk.vertices_castTarget,
        mem_vertices_comp_iff] at hw
      exact hw.imp (mem_vertices_splitPrefix_of_mem hvi) (mem_vertices_splitSuffix_of_mem hvj)
    · simp only [P', swapPathTails_apply_right, ArrowWalk.vertices_castTarget,
        mem_vertices_comp_iff] at hw
      exact (hw.imp (mem_vertices_splitPrefix_of_mem hvj)
        (mem_vertices_splitSuffix_of_mem hvi)).symm
  have hver_ne : ∀ {k : Fin r}, k ≠ i → k ≠ j → (P' k).vertices = (P k).vertices := by
    intro k hki hkj
    change (TauCeti.swapPathTails P hij.ne hvi hvj k).vertices = (P k).vertices
    rw [swapPathTails_apply_of_ne P hij.ne hki hkj hvi hvj, ArrowWalk.vertices_castTarget]
  have hPi' : P' i = (splitPrefix (P i) hvi).comp
      (ArrowWalk.castTarget (congrArg B ((Equiv.Perm.mul_apply σ (Equiv.swap i j) i).trans
        (congrArg σ (Equiv.swap_apply_left i j)))).symm (splitSuffix (P j) hvj)) := by
    change TauCeti.swapPathTails P hij.ne hvi hvj i = _
    rw [swapPathTails_apply_left, castTarget_comp_right]
  have hpre_eq : splitPrefix (P' i) hvi' = splitPrefix (P i) hvi :=
    (splitPrefix_splitSuffix_eq_of_comp hacyc hvi' _ _ hPi').1
  refine ⟨hvi', hvj', hij, ?_, ?_, ?_⟩
  · intro i' hi' j' hj'
    rw [areVertexDisjoint_iff, hver_ne hi'.ne (hi'.trans hij).ne]
    intro w hwi' hwj'
    by_cases hj'_ij : j' = i ∨ j' = j
    · exact (hsub_ij hj'_ij hwj').elim
        (areVertexDisjoint_iff.mp (hmin_i i' hi' i hi') w hwi')
        (areVertexDisjoint_iff.mp (hmin_i i' hi' j (hi'.trans hij)) w hwi')
    · push Not at hj'_ij; rw [hver_ne hj'_ij.1 hj'_ij.2] at hwj'
      exact areVertexDisjoint_iff.mp (hmin_i i' hi' j' hj') w hwi' hwj'
  · intro w hw hwv j' hj' hwj'
    rw [hpre_eq] at hw
    by_cases hj'j : j' = j
    · subst hj'j
      simp only [P', swapPathTails_apply_right, ArrowWalk.vertices_castTarget,
        mem_vertices_comp_iff] at hwj'
      rcases hwj' with hw_prej | hw_sufi
      · exact hmin_v w hw hwv j' hij (mem_vertices_splitPrefix_of_mem hvj hw_prej)
      · obtain ⟨_, q₂, _⟩ :=
          @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (splitPrefix (P i) hvi) w hw
        obtain ⟨r₁, _, _⟩ :=
          @_root_.Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ (splitSuffix (P i) hvi) w
            hw_sufi
        exact hwv (@Quiver.IsAcyclic.eq_of_paths V ⟨Q⟩ hacyc w v q₂ r₁)
    · rw [hver_ne hj'.ne' hj'j] at hwj'; exact hmin_v w hw hwv j' hj' hwj'
  · intro j' hij' hj'j; rw [hver_ne hij'.ne' hj'j.ne]; exact hmin_j j' hij' hj'j

/-- lgvInvolution; adapted from `PaperLib.Combinatorics.Network.GesselViennot`. -/
noncomputable def lgvInvolution (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    (x : SignedPathTuple Q A B) : SignedPathTuple Q A B := by
  classical
  exact if h : IsNonIntersecting x.2 then x
  else
    let hex := exists_isFirstCollision_of_not_isNonIntersecting hacyc h
    let hcol := hex.choose_spec.choose_spec.choose_spec
    ⟨x.1 * Equiv.swap hex.choose hex.choose_spec.choose,
      swapPathTails x.2 hcol.choose_spec.2.1.ne hcol.choose hcol.choose_spec.1⟩

theorem lgvInvolution_of_isNonIntersecting (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} {P : PathTuple Q A B σ} (hP : IsNonIntersecting P) :
    lgvInvolution hacyc ⟨σ, P⟩ = ⟨σ, P⟩ := by classical exact dite_eq_left hP

theorem lgvInvolution_eq_of_isFirstCollision (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V}
    {σ : Equiv.Perm (Fin r)} {P : PathTuple Q A B σ} {i j : Fin r} {v : V}
    (hcol : IsFirstCollision P i j v) :
    lgvInvolution hacyc ⟨σ, P⟩ =
      ⟨σ * Equiv.swap i j,
        swapPathTails P hcol.choose_spec.2.1.ne hcol.choose hcol.choose_spec.1⟩ := by
  classical
  have hnot : ¬ IsNonIntersecting P := fun hnon ↦
    areVertexDisjoint_iff.mp (isNonIntersecting_iff.mp hnon hcol.choose_spec.2.1.ne)
      v hcol.choose hcol.choose_spec.1
  rw [lgvInvolution, dite_eq_right hnot]
  set hex := exists_isFirstCollision_of_not_isNonIntersecting hacyc hnot
  obtain ⟨rfl, rfl, rfl⟩ := hex.choose_spec.choose_spec.choose_spec.unique hcol; rfl

theorem lgvInvolution_involutive (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) {A B : Fin r → V} :
    Function.Involutive (lgvInvolution hacyc (A := A) (B := B)) := by
  rintro ⟨σ, P⟩
  by_cases hP : IsNonIntersecting P
  · rw [lgvInvolution_of_isNonIntersecting hacyc hP, lgvInvolution_of_isNonIntersecting hacyc hP]
  · obtain ⟨i, j, v, hcol⟩ := exists_isFirstCollision_of_not_isNonIntersecting hacyc hP
    rw [lgvInvolution_eq_of_isFirstCollision hacyc hcol,
      lgvInvolution_eq_of_isFirstCollision hacyc (hcol.swapPathTails hacyc)]
    exact swapPathTails_involutive hacyc P hcol.choose_spec.2.1.ne hcol.choose hcol.choose_spec.1

@[simp]
theorem pathTupleWeight_lgvInvolution [CommMonoid R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩)
    (w : ∀ x y, Q x y → R) {A B : Fin r → V} (x : SignedPathTuple Q A B) :
    pathTupleWeight w (lgvInvolution hacyc x).2 = pathTupleWeight w x.2 := by
  rcases x with ⟨σ, P⟩
  by_cases hP : IsNonIntersecting P
  · rw [lgvInvolution_of_isNonIntersecting hacyc hP]
  · obtain ⟨i, j, v, hcol⟩ := exists_isFirstCollision_of_not_isNonIntersecting hacyc hP
    rw [lgvInvolution_eq_of_isFirstCollision hacyc hcol]
    exact pathTupleWeight_swapPathTails w P hcol.choose_spec.2.1.ne hcol.choose hcol.choose_spec.1

theorem sign_lgvInvolution_of_not_isNonIntersecting (hacyc : @Quiver.IsAcyclic V ⟨Q⟩)
    {A B : Fin r → V} (x : SignedPathTuple Q A B) (hnot : ¬ IsNonIntersecting x.2) :
    Equiv.Perm.sign (lgvInvolution hacyc x).1 = -Equiv.Perm.sign x.1 := by
  rcases x with ⟨σ, P⟩
  obtain ⟨i, j, v, hcol⟩ := exists_isFirstCollision_of_not_isNonIntersecting hacyc hnot
  rw [lgvInvolution_eq_of_isFirstCollision hacyc hcol, map_mul,
    Equiv.Perm.sign_swap hcol.choose_spec.2.1.ne, mul_neg, mul_one]

theorem lgvInvolution_ne_self_of_not_isNonIntersecting (hacyc : @Quiver.IsAcyclic V ⟨Q⟩)
    {A B : Fin r → V} (x : SignedPathTuple Q A B) (hnot : ¬ IsNonIntersecting x.2) :
    lgvInvolution hacyc x ≠ x := by
  intro heq
  have hsign : (Equiv.Perm.sign (lgvInvolution hacyc x).1 : ℤ) = -(Equiv.Perm.sign x.1 : ℤ) := by
    exact_mod_cast sign_lgvInvolution_of_not_isNonIntersecting hacyc x hnot
  rw [heq] at hsign
  have hne : (Equiv.Perm.sign x.1 : ℤ) ≠ 0 := Units.ne_zero _
  lia

end LGVInvolution

section LGVDeterminant

variable {V : Type u} {Q : V → V → Type v} {R : Type w} {r : ℕ}

theorem det_totalPathWeight_eq_sum_nonIntersecting [Finite V] [∀ x y, Finite (Q x y)] [CommRing R]
    (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin r → V) :
    (Matrix.of fun i j : Fin r ↦ totalPathWeight hacyc w (A i) (B j)).det =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • ∑ P ∈ nonIntersectingFinset hacyc A B σ, pathTupleWeight w P := by
  classical
  let M : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j : Fin r ↦ totalPathWeight hacyc w (A i) (B j)
  have hdet : M.det = ∑ σ : Equiv.Perm (Fin r),
      ∑ P ∈ pathTupleFinset hacyc A B σ, Equiv.Perm.sign σ • pathTupleWeight w P := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : ∏ i : Fin r, M.transpose (σ i) i =
        ∑ P ∈ pathTupleFinset hacyc A B σ, pathTupleWeight w P := by
      simp only [Matrix.transpose_apply, M, Matrix.of_apply, totalPathWeight_def,
        pathTupleWeight_def]
      rw [Finset.prod_univ_sum]
      exact Finset.sum_congr (by ext P; simp [Fintype.mem_piFinset]) fun _ _ ↦ rfl
    rw [hprod, Finset.smul_sum]
  rw [show (Matrix.of fun i j : Fin r ↦ totalPathWeight hacyc w (A i) (B j)).det = M.det from rfl,
    hdet, Finset.sum_sigma']
  let U : Finset (SignedPathTuple Q A B) :=
    Finset.univ.sigma fun σ : Equiv.Perm (Fin r) ↦ pathTupleFinset hacyc A B σ
  have hmem_U : ∀ x : SignedPathTuple Q A B, x ∈ U := fun x ↦
    Finset.mem_sigma.mpr ⟨Finset.mem_univ x.1, mem_pathTupleFinset hacyc x.2⟩
  rw [← Finset.sum_filter_add_sum_filter_not U
    (fun x : SignedPathTuple Q A B ↦ IsNonIntersecting x.2)]
  have hcancel : ∑ x ∈ U.filter (fun x : SignedPathTuple Q A B ↦ ¬ IsNonIntersecting x.2),
      Equiv.Perm.sign x.1 • pathTupleWeight w x.2 = 0 := by
    refine Finset.sum_involution (fun x _ ↦ lgvInvolution hacyc x) ?_ ?_ ?_ fun x _ ↦
      lgvInvolution_involutive hacyc x
    · intro x hx
      rw [sign_lgvInvolution_of_not_isNonIntersecting hacyc x (Finset.mem_filter.mp hx).2,
        pathTupleWeight_lgvInvolution hacyc w x, Units.neg_smul, add_neg_cancel]
    · exact fun x hx _ ↦ lgvInvolution_ne_self_of_not_isNonIntersecting hacyc x
        (Finset.mem_filter.mp hx).2
    · intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hmem_U _, fun hnon ↦ hnot ?_⟩
      exact (lgvInvolution_ne_self_of_not_isNonIntersecting hacyc x hnot
        (by simpa [lgvInvolution_of_isNonIntersecting hacyc hnon] using
          lgvInvolution_involutive hacyc x)).elim
  rw [hcancel, add_zero]
  symm; simp_rw [Finset.smul_sum]; rw [Finset.sum_sigma']
  exact Finset.sum_congr (by ext ⟨σ, P⟩; simp [U, mem_nonIntersectingFinset]) fun _ _ ↦ rfl

theorem det_totalPathWeight_eq_sum_nonIntersecting_id [Finite V] [∀ x y, Finite (Q x y)]
    [CommRing R] (hacyc : @Quiver.IsAcyclic V ⟨Q⟩) (w : ∀ x y, Q x y → R) (A B : Fin r → V)
    (hord : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 → ∀ P : PathTuple Q A B σ, ¬ IsNonIntersecting P) :
    (Matrix.of fun i j : Fin r ↦ totalPathWeight hacyc w (A i) (B j)).det =
      ∑ P ∈ nonIntersectingFinset hacyc A B 1, pathTupleWeight w P := by
  rw [det_totalPathWeight_eq_sum_nonIntersecting hacyc w A B,
    Fintype.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp
  · intro σ hσ
    have hempty : nonIntersectingFinset hacyc A B σ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦
        hord σ hσ P ((mem_nonIntersectingFinset hacyc).mp hP)
    simp [hempty]

end LGVDeterminant

end TauCeti
