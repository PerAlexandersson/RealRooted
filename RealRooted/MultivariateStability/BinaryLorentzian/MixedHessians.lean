module

public import RealRooted.Mathlib.Combinatorics.Network.GesselViennot
public import Mathlib.Algebra.Polynomial.RingDivision
public import RealRooted.MultivariateStability.BinaryLorentzian.Basic

import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: MixedHessians

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/MixedHessians.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix TauCeti

/-- elemBivar; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def elemBivar {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (e : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
    (∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s)

theorem elemBivar_def {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (e : ℕ) :
    elemBivar x y e =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
        (∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s) := by rfl

theorem elemBivar_of_gt {R : Type*} [CommRing R] {m e : ℕ} (x y : Fin m → R) (he : m < e) :
    elemBivar x y e = 0 := by
  rw [elemBivar_def, Finset.powersetCard_eq_empty.mpr (by simpa using he), Finset.sum_empty]

theorem elemBivar_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (x y : Fin m → R) (e : ℕ) :
    f (elemBivar x y e) = elemBivar (f ∘ x) (f ∘ y) e := by
  simp only [elemBivar_def, map_sum, map_mul, map_prod, Function.comp_apply]

theorem linearProd_eq_sum_elemBivar {m : ℕ} (x y : Fin m → ℝ) :
    linearProd x y =
      ∑ e ∈ Finset.range (m + 1), C (elemBivar x y e) * X 0 ^ e * X 1 ^ (m - e) := by
  rw [linearProd_def, Finset.prod_add]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      (∏ s ∈ S, C (x s) * (X 0 : MvPolynomial (Fin 2) ℝ)) *
        (∏ s ∈ Finset.univ \ S, C (y s) * (X 1 : MvPolynomial (Fin 2) ℝ)) =
      C ((∏ s ∈ S, x s) * (∏ s ∈ Finset.univ \ S, y s)) *
        X 0 ^ S.card * X 1 ^ (m - S.card) := fun S _ ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C, ← map_prod C, map_mul C, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_fin]
    ring
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfib : (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ S.card = e) =
      (Finset.univ : Finset (Fin m)).powersetCard e := by ext S; simp [Finset.mem_powersetCard]
  rw [hfib, elemBivar_def, map_sum C, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]

/-- weightedPathMat; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def weightedPathMat {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) : Matrix ℕ ℕ R :=
  Matrix.of fun k l ↦ if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0

theorem weightedPathMat_def {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) :
    weightedPathMat x y =
      Matrix.of fun k l ↦ if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0 := by rfl

@[simp]
theorem weightedPathMat_apply {R : Type*} [CommRing R] {m : ℕ} (x y : Fin m → R) (k l : ℕ) :
    weightedPathMat x y k l = if l ≤ k ∧ k - l ≤ m then elemBivar x y (k - l) else 0 := by rfl

theorem weightedPathMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m : ℕ} (x y : Fin m → R) :
    (weightedPathMat x y).map f = weightedPathMat (f ∘ x) (f ∘ y) := by
  ext k l
  simp only [Matrix.map_apply, weightedPathMat_apply]
  split_ifs
  · exact elemBivar_map f x y (k - l)
  · exact map_zero f

theorem minor_weightedPathMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m k : ℕ} (x y : Fin m → R) (K J : Fin k → ℕ) :
    f (minor (weightedPathMat x y) K J) = minor (weightedPathMat (f ∘ x) (f ∘ y)) K J := by
  rw [minor_def, minor_def, RingHom.map_det_submatrix, weightedPathMat_map]

/-- weightedPathMatFin; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def weightedPathMatFin {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R) :
    Matrix (Fin (d - r + 1)) (Fin (r + 1)) R :=
  Matrix.of fun k q ↦ weightedPathMat x y (k.1 + r) (r + q.1)

theorem weightedPathMatFin_def {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R) :
    weightedPathMatFin d r x y =
      Matrix.of fun k q ↦ weightedPathMat x y (k.1 + r) (r + q.1) := by rfl

@[simp]
theorem weightedPathMatFin_apply {R : Type*} [CommRing R] (d r : ℕ) (x y : Fin (d - 2 * r) → R)
    (k : Fin (d - r + 1)) (q : Fin (r + 1)) :
    weightedPathMatFin d r x y k q = weightedPathMat x y (k.1 + r) (r + q.1) := by rfl

/-- NEVert; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
@[ext]
structure NEVert (m N : ℕ) where
  /-- Horizontal lattice coordinate. -/
  x : ℤ
  /-- Vertical lattice coordinate. -/
  y : ℤ
  /-- The vertex lies above the starting diagonal. -/
  sum_nonneg : 0 ≤ x + y
  /-- The vertex lies below the terminal diagonal. -/
  sum_le : x + y ≤ m
  /-- Left boundary of the finite lattice network. -/
  x_ge : -(N : ℤ) ≤ x
  /-- Right boundary of the finite lattice network. -/
  x_le : x ≤ 0
  /-- Lower boundary of the finite lattice network. -/
  y_nonneg : 0 ≤ y
  /-- Upper boundary of the finite lattice network. -/
  y_le : y ≤ m + N
  deriving DecidableEq

instance instFiniteNEVert (m N : ℕ) : Finite (NEVert m N) := by
  refine Finite.of_injective
    (fun v : NEVert m N ↦
      ((⟨(-v.x).toNat, by have := v.x_ge; have := v.x_le; lia⟩ : Fin (N + 1)),
       (⟨v.y.toNat, by have := v.y_nonneg; have := v.y_le; lia⟩ : Fin (m + N + 1)))) ?_
  intro u v h
  have hx : (-u.x).toNat = (-v.x).toNat := congrArg (fun p ↦ p.1.1) h
  have hy : u.y.toNat = v.y.toNat := congrArg (fun p ↦ p.2.1) h
  have hu1 := u.x_le; have hv1 := v.x_le; have hu2 := u.y_nonneg; have hv2 := v.y_nonneg
  exact NEVert.ext (by lia) (by lia)

/-- NEArrow; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
inductive NEArrow (m N : ℕ) (u v : NEVert m N) : Type
  /-- A horizontal unit step. -/
  | east (hx : v.x = u.x + 1) (hy : v.y = u.y)
  /-- A vertical unit step. -/
  | north (hx : v.x = u.x) (hy : v.y = u.y + 1)
  deriving DecidableEq

instance instSubsingletonNEArrow (m N : ℕ) (u v : NEVert m N) : Subsingleton (NEArrow m N u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> first | rfl | lia⟩

private lemma neArrow_sum {m N : ℕ} {u v : NEVert m N} (e : NEArrow m N u v) :
    v.x + v.y = u.x + u.y + 1 := by
  cases e <;> lia

private lemma neWalk_sum {m N : ℕ} {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    v.x + v.y = u.x + u.y + (@_root_.Quiver.Path.length _ ⟨NEArrow m N⟩ u v p) := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  induction p with
  | nil => simp
  | cons p e ih =>
    have hstep := neArrow_sum e
    simp only [_root_.Quiver.Path.length_cons] at ih ⊢
    lia

private lemma neWalk_coords_le {m N : ℕ} {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    u.x ≤ v.x ∧ u.y ≤ v.y := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons _ e ih => cases e <;> exact ⟨by lia, by lia⟩

theorem neLattice_isAcyclic (m N : ℕ) : @TauCeti.Quiver.IsAcyclic (NEVert m N) ⟨NEArrow m N⟩ := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  rw [TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero]
  intro a p
  have h := neWalk_sum (m := m) (N := N) p
  lia

/-- neSource; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def neSource (m N k : ℕ) (hk : k ≤ N) : NEVert m N :=
  ⟨-(k : ℤ), k, by lia, by lia, by lia, by lia, by lia, by lia⟩

theorem neSource_def (m N k : ℕ) (hk : k ≤ N) :
    neSource m N k hk =
      ⟨-(k : ℤ), k, by lia, by lia, by lia, by lia, by lia, by lia⟩ := by rfl

@[simp] theorem neSource_x (m N k : ℕ) (hk : k ≤ N) : (neSource m N k hk).x = -(k : ℤ) := by rfl
@[simp] theorem neSource_y (m N k : ℕ) (hk : k ≤ N) : (neSource m N k hk).y = (k : ℤ) := by rfl

/-- neTarget; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def neTarget (m N l : ℕ) (hl : l ≤ N) : NEVert m N :=
  ⟨-(l : ℤ), m + l, by lia, by lia, by lia, by lia, by lia, by lia⟩

theorem neTarget_def (m N l : ℕ) (hl : l ≤ N) :
    neTarget m N l hl =
      ⟨-(l : ℤ), m + l, by lia, by lia, by lia, by lia, by lia, by lia⟩ := by rfl

@[simp] theorem neTarget_x (m N l : ℕ) (hl : l ≤ N) : (neTarget m N l hl).x = -(l : ℤ) := by rfl
@[simp] theorem neTarget_y (m N l : ℕ) (hl : l ≤ N) :
    (neTarget m N l hl).y = (m : ℤ) + l := by rfl

/-- neWeight; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def neWeight {R : Type*} {m N : ℕ} (x y : Fin m → R) :
    ∀ u v : NEVert m N, NEArrow m N u v → R
  | u, v, .east hx hy =>
      x ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; lia⟩
  | u, v, .north hx hy =>
      y ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; lia⟩

@[simp]
theorem neWeight_east {R : Type*} {m N : ℕ} (x y : Fin m → R)
    {u v : NEVert m N} (hx : v.x = u.x + 1) (hy : v.y = u.y) :
    neWeight x y u v (.east hx hy) =
      x ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; lia⟩ := by rfl

@[simp]
theorem neWeight_north {R : Type*} {m N : ℕ} (x y : Fin m → R)
    {u v : NEVert m N} (hx : v.x = u.x) (hy : v.y = u.y + 1) :
    neWeight x y u v (.north hx hy) =
      y ⟨(u.x + u.y).toNat, by have := u.sum_nonneg; have := v.sum_le; lia⟩ := by rfl

private def eastPrefix (m e : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦ s.1 < e

private lemma eastPrefix_zero (m : ℕ) : eastPrefix m 0 = ∅ := by
  ext s; simp [eastPrefix]

private lemma eastPrefix_full {m e : ℕ} (he : m ≤ e) : eastPrefix m e = Finset.univ := by
  ext s; simp [eastPrefix, lt_of_lt_of_le s.2 he]

private lemma eastPrefix_succ {m t : ℕ} (ht : t < m) :
    eastPrefix m (t + 1) = insert ⟨t, ht⟩ (eastPrefix m t) := by
  ext s; simp only [eastPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; lia

private lemma card_eastPrefix {m e : ℕ} (he : e ≤ m) : (eastPrefix m e).card = e := by
  induction e with
  | zero => simp [eastPrefix_zero]
  | succ e ih =>
    have hlt : e < m := Nat.lt_of_succ_le he
    rw [eastPrefix_succ hlt, Finset.card_insert_of_notMem (by simp [eastPrefix]), ih hlt.le]

private lemma card_eastPrefix_le (m t : ℕ) : (eastPrefix m t).card ≤ t := by
  rcases le_total t m with h | h
  · exact (card_eastPrefix h).le
  · rw [eastPrefix_full h, Finset.card_fin]; exact h

private def eastSetOfWalk {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) : Finset (Fin m) :=
  @_root_.Quiver.Path.rec (NEVert m N) ⟨NEArrow m N⟩ u (fun _ _ ↦ Finset (Fin m))
    ∅
    (fun {w v'} _ e acc ↦
      match e with
      | .east hx hy =>
          insert ⟨(w.x + w.y).toNat, by have := w.sum_nonneg; have := v'.sum_le; lia⟩ acc
      | .north _ _ => acc)
    v p

private lemma eastSetOfWalk_nil {m N : ℕ} (u : NEVert m N) :
    eastSetOfWalk (ArrowWalk.nil u : ArrowWalk (NEArrow m N) u u) = ∅ := rfl

private lemma eastSetOfWalk_cons_east {m N : ℕ} {u w v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u w) (hx : v.x = w.x + 1) (hy : v.y = w.y) :
    eastSetOfWalk (p.cons (.east hx hy)) =
      insert ⟨(w.x + w.y).toNat, by have := w.sum_nonneg; have := v.sum_le; lia⟩
        (eastSetOfWalk p) := rfl

private lemma eastSetOfWalk_cons_north {m N : ℕ} {u w v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u w) (hx : v.x = w.x) (hy : v.y = w.y + 1) :
    eastSetOfWalk (p.cons (.north hx hy)) = eastSetOfWalk p := rfl

private lemma eastSetOfWalk_mem_bounds {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) {s : Fin m} (hs : s ∈ eastSetOfWalk p) :
    u.x + u.y ≤ (s.1 : ℤ) ∧ (s.1 : ℤ) < v.x + v.y := by
  induction p with
  | nil => rw [eastSetOfWalk_nil] at hs; simp at hs
  | @cons w v' p e ih =>
    cases e with
    | east hx hy =>
      rw [eastSetOfWalk_cons_east, Finset.mem_insert] at hs
      rcases hs with rfl | hs'
      · have := neWalk_sum p; have := w.sum_nonneg; dsimp only; exact ⟨by lia, by lia⟩
      · obtain ⟨h1, h2⟩ := ih hs'; exact ⟨h1, by lia⟩
    | north hx hy =>
      rw [eastSetOfWalk_cons_north] at hs
      obtain ⟨h1, h2⟩ := ih hs; exact ⟨h1, by lia⟩

private lemma eastSetOfWalk_card {m N : ℕ} {u v : NEVert m N}
    (p : ArrowWalk (NEArrow m N) u v) :
    (eastSetOfWalk p).card = (v.x - u.x).toNat := by
  induction p with
  | nil => rw [eastSetOfWalk_nil]; simp
  | @cons w v' p e ih =>
    have hle := (neWalk_coords_le p).1
    cases e with
    | east hx hy =>
      have hwn := w.sum_nonneg; have hvl := v'.sum_le
      have hnot : (⟨(w.x + w.y).toNat, by lia⟩ : Fin m) ∉ eastSetOfWalk p := fun hmem ↦ by
        have hlt := (eastSetOfWalk_mem_bounds p hmem).2
        dsimp only at hlt; lia
      rw [eastSetOfWalk_cons_east, Finset.card_insert_of_notMem hnot, ih]; lia
    | north hx hy => rw [eastSetOfWalk_cons_north, ih, hx]

private lemma pathWeight_neWeight_aux {R : Type*} [CommRing R] {m N : ℕ}
    (x y : Fin m → R) {u v : NEVert m N} (hu : u.x + u.y = 0)
    (p : ArrowWalk (NEArrow m N) u v) :
    pathWeight (neWeight x y) p =
      (∏ s ∈ eastSetOfWalk p, x s) *
        (∏ s ∈ eastPrefix m (v.x + v.y).toNat \ eastSetOfWalk p, y s) := by
  induction p with
  | nil => rw [eastSetOfWalk_nil]; simp [hu, eastPrefix_zero]
  | @cons w v' p e ih =>
    have hwn := w.sum_nonneg; have hvl := v'.sum_le; have hsum := neArrow_sum e
    let t : ℕ := (w.x + w.y).toNat
    have htm : t < m := by lia
    have hvt : (v'.x + v'.y).toNat = t + 1 := by lia
    let s₀ : Fin m := ⟨t, htm⟩
    have hs₀_not_E : s₀ ∉ eastSetOfWalk p := fun h ↦ by
      have hlt := (eastSetOfWalk_mem_bounds p h).2
      dsimp only [s₀, t] at hlt; lia
    have hs₀_not_I : s₀ ∉ eastPrefix m t := by simp [eastPrefix, s₀]
    rw [pathWeight_cons, ih, hvt, eastPrefix_succ htm]
    cases e with
    | east hx hy =>
      have hdiff : insert s₀ (eastPrefix m t) \ insert s₀ (eastSetOfWalk p) =
          eastPrefix m t \ eastSetOfWalk p := by
        ext s; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (Or.inl h)), fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h ↦ h.elim (fun heq ↦ hs₀_not_I (heq ▸ h1)) h2⟩⟩
      rw [eastSetOfWalk_cons_east]
      change ((∏ s ∈ eastSetOfWalk p, x s) * ∏ s ∈ eastPrefix m t \ eastSetOfWalk p, y s) * x s₀ =
        (∏ s ∈ insert s₀ (eastSetOfWalk p), x s) *
          ∏ s ∈ insert s₀ (eastPrefix m t) \ insert s₀ (eastSetOfWalk p), y s
      rw [hdiff, Finset.prod_insert hs₀_not_E]
      ring
    | north hx hy =>
      have hs₀_not_D : s₀ ∉ eastPrefix m t \ eastSetOfWalk p :=
        fun h ↦ hs₀_not_I (Finset.mem_sdiff.mp h).1
      rw [eastSetOfWalk_cons_north]
      change ((∏ s ∈ eastSetOfWalk p, x s) * ∏ s ∈ eastPrefix m t \ eastSetOfWalk p, y s) * y s₀ =
        (∏ s ∈ eastSetOfWalk p, x s) *
          ∏ s ∈ insert s₀ (eastPrefix m t) \ eastSetOfWalk p, y s
      rw [Finset.insert_sdiff_of_notMem _ hs₀_not_E, Finset.prod_insert hs₀_not_D]
      ring

private lemma pathWeight_neWeight_eq {R : Type*} [CommRing R] {m N k l : ℕ}
    (x y : Fin m → R) (hk : k ≤ N) (hl : l ≤ N)
    (p : ArrowWalk (NEArrow m N) (neSource m N k hk) (neTarget m N l hl)) :
    pathWeight (neWeight x y) p =
      (∏ s ∈ eastSetOfWalk p, x s) * (∏ s ∈ Finset.univ \ eastSetOfWalk p, y s) := by
  have h := pathWeight_neWeight_aux x y (by simp) p
  have hsum : ((neTarget m N l hl).x + (neTarget m N l hl).y).toNat = m := by simp
  rwa [hsum, eastPrefix_full le_rfl] at h

private lemma eastSetOfWalk_inj_aux {m N : ℕ} {u v₁ v₂ : NEVert m N}
    (p₁ : ArrowWalk (NEArrow m N) u v₁) (p₂ : ArrowWalk (NEArrow m N) u v₂)
    (hsum : v₁.x + v₁.y = v₂.x + v₂.y) (hset : eastSetOfWalk p₁ = eastSetOfWalk p₂) :
    v₁ = v₂ ∧ HEq p₁ p₂ := by
  induction p₁ generalizing v₂ with
  | nil =>
    cases p₂ with
    | nil => exact ⟨rfl, HEq.rfl⟩
    | cons q₂ e₂ => have := neWalk_sum q₂; have := neArrow_sum e₂; lia
  | @cons w₁ v₁' q₁ e₁ ih =>
    cases p₂ with
    | nil => have := neWalk_sum q₁; have := neArrow_sum e₁; lia
    | cons q₂ e₂ =>
      rename_i w₂
      have hs1 := neArrow_sum e₁; have hs2 := neArrow_sum e₂
      have hwsum : w₁.x + w₁.y = w₂.x + w₂.y := by lia
      have hwn₁ := w₁.sum_nonneg; have hvl₁ := v₁'.sum_le
      have hwn₂ := w₂.sum_nonneg; have hvl₂ := v₂.sum_le
      let s₀ : Fin m := ⟨(w₁.x + w₁.y).toNat, by lia⟩
      have hs₀_not₁ : s₀ ∉ eastSetOfWalk q₁ := fun h ↦ by
        have hlt := (eastSetOfWalk_mem_bounds q₁ h).2; dsimp only [s₀] at hlt; lia
      have hs₀_not₂ : s₀ ∉ eastSetOfWalk q₂ := fun h ↦ by
        have hlt := (eastSetOfWalk_mem_bounds q₂ h).2; dsimp only [s₀] at hlt; lia
      have hs₀_eq : (⟨(w₂.x + w₂.y).toNat, by lia⟩ : Fin m) = s₀ := Fin.ext (by dsimp [s₀]; lia)
      cases e₁ with
      | east hx₁ hy₁ =>
        cases e₂ with
        | east hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_east, eastSetOfWalk_cons_east] at hset
          have hset' : eastSetOfWalk q₁ = eastSetOfWalk q₂ := by
            change insert s₀ (eastSetOfWalk q₁) =
              insert ⟨(w₂.x + w₂.y).toNat, by lia⟩ (eastSetOfWalk q₂) at hset
            rw [hs₀_eq] at hset
            ext s
            by_cases hss : s = s₀
            · subst hss; exact iff_of_false hs₀_not₁ hs₀_not₂
            · simpa [Finset.mem_insert, hss] using congrArg (s ∈ ·) hset
          obtain ⟨rfl, hq⟩ := ih q₂ hwsum hset'
          obtain rfl : q₁ = q₂ := eq_of_heq hq
          have hv : v₁' = v₂ := NEVert.ext (by lia) (by lia)
          subst hv; exact ⟨rfl, HEq.rfl⟩
        | north hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_east, eastSetOfWalk_cons_north] at hset
          exact (hs₀_not₂ (hset ▸ Finset.mem_insert_self s₀ _)).elim
      | north hx₁ hy₁ =>
        cases e₂ with
        | east hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_north, eastSetOfWalk_cons_east] at hset
          exact (hs₀_not₁ (hset.symm ▸ hs₀_eq ▸ Finset.mem_insert_self _ _)).elim
        | north hx₂ hy₂ =>
          rw [eastSetOfWalk_cons_north, eastSetOfWalk_cons_north] at hset
          obtain ⟨rfl, hq⟩ := ih q₂ hwsum hset
          obtain rfl : q₁ = q₂ := eq_of_heq hq
          have hv : v₁' = v₂ := NEVert.ext (by lia) (by lia)
          subst hv; exact ⟨rfl, HEq.rfl⟩

private def prefixCount {m : ℕ} (S : Finset (Fin m)) (t : ℕ) : ℕ :=
  (S ∩ eastPrefix m t).card

private lemma prefixCount_le {m : ℕ} (S : Finset (Fin m)) (t : ℕ) :
    prefixCount S t ≤ S.card ∧ prefixCount S t ≤ t :=
  ⟨Finset.card_le_card Finset.inter_subset_left,
    (Finset.card_le_card Finset.inter_subset_right).trans (card_eastPrefix_le m t)⟩

private lemma prefixCount_succ {m : ℕ} (S : Finset (Fin m)) {t : ℕ} (ht : t < m) :
    prefixCount S (t + 1) = prefixCount S t + if (⟨t, ht⟩ : Fin m) ∈ S then 1 else 0 := by
  simp only [prefixCount, eastPrefix_succ ht]
  by_cases hmem : (⟨t, ht⟩ : Fin m) ∈ S
  · have heq : S ∩ insert ⟨t, ht⟩ (eastPrefix m t) = insert ⟨t, ht⟩ (S ∩ eastPrefix m t) := by
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, h⟩ ↦ h.elim Or.inl (fun hi ↦ Or.inr ⟨hS, hi⟩),
        fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inl heq⟩) (fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩)⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [eastPrefix]), ite_eq_left hmem]
  · have heq : S ∩ insert ⟨t, ht⟩ (eastPrefix m t) = S ∩ eastPrefix m t := by
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, h⟩ ↦ ⟨hS, h.resolve_left (fun heq ↦ hmem (heq ▸ hS))⟩,
        fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩⟩
    rw [heq, ite_eq_right hmem, add_zero]

private def vertAtStep {m N k : ℕ} (hk : k ≤ N) (S : Finset (Fin m)) (hS : S.card ≤ k)
    (t : ℕ) (ht : t ≤ m) : NEVert m N :=
  have ⟨h1, h2⟩ := prefixCount_le S t
  ⟨-(k : ℤ) + prefixCount S t, (k : ℤ) + (t - prefixCount S t),
    by lia, by lia, by lia, by lia, by lia, by lia⟩

private def walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N) (S : Finset (Fin m)) (hS : S.card ≤ k) :
    ∀ (t : ℕ) (ht : t ≤ m), ArrowWalk (NEArrow m N) (neSource m N k hk) (vertAtStep hk S hS t ht)
  | 0, ht =>
    ArrowWalk.castTarget
      (NEVert.ext (by simp [vertAtStep, prefixCount, eastPrefix_zero])
        (by simp [vertAtStep, prefixCount, eastPrefix_zero]))
      (ArrowWalk.nil (neSource m N k hk))
  | t + 1, ht =>
    let p := walkPrefixOfFinset hk S hS t (Nat.le_of_succ_le ht)
    have hstep := prefixCount_succ S (Nat.lt_of_succ_le ht)
    have hle := prefixCount_le S t
    if hmem : (⟨t, Nat.lt_of_succ_le ht⟩ : Fin m) ∈ S then
      p.cons (.east (by simp [vertAtStep, hstep, hmem]; lia)
        (by simp [vertAtStep, hstep, hmem]))
    else
      p.cons (.north (by simp [vertAtStep, hstep, hmem])
        (by simp [vertAtStep, hstep, hmem]; lia))

private lemma eastSetOfWalk_castTarget {m N : ℕ} {u v₁ v₂ : NEVert m N} (h : v₁ = v₂)
    (p : ArrowWalk (NEArrow m N) u v₁) :
    eastSetOfWalk (ArrowWalk.castTarget h p) = eastSetOfWalk p := by
  cases h; rfl

private lemma eastSetOfWalk_walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N)
    (S : Finset (Fin m)) (hS : S.card ≤ k) (t : ℕ) (ht : t ≤ m) :
    eastSetOfWalk (walkPrefixOfFinset hk S hS t ht) = S ∩ eastPrefix m t := by
  induction t with
  | zero =>
    rw [walkPrefixOfFinset, eastSetOfWalk_castTarget, eastPrefix_zero, Finset.inter_empty]
    rfl
  | succ t ih =>
    have hlt : t < m := Nat.lt_of_succ_le ht
    have hsum : (vertAtStep hk S hS t hlt.le).x + (vertAtStep hk S hS t hlt.le).y = (t : ℤ) := by
      have := (prefixCount_le S t).2; simp [vertAtStep]; lia
    simp only [walkPrefixOfFinset]
    split_ifs with hmem
    · change insert ⟨((vertAtStep hk S hS t hlt.le).x +
          (vertAtStep hk S hS t hlt.le).y).toNat, by lia⟩
          (eastSetOfWalk (walkPrefixOfFinset hk S hS t hlt.le)) = S ∩ eastPrefix m (t + 1)
      rw [ih hlt.le, eastPrefix_succ hlt]
      have hs₀ : (⟨((vertAtStep hk S hS t hlt.le).x +
          (vertAtStep hk S hS t hlt.le).y).toNat, by lia⟩ : Fin m) = ⟨t, hlt⟩ :=
        Fin.ext (by simp [hsum])
      rw [hs₀]
      ext s; simp only [Finset.mem_insert, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inl heq⟩) (fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩),
        fun ⟨hS, h⟩ ↦ h.elim Or.inl (fun hi ↦ Or.inr ⟨hS, hi⟩)⟩
    · change eastSetOfWalk (walkPrefixOfFinset hk S hS t hlt.le) = S ∩ eastPrefix m (t + 1)
      rw [ih hlt.le, eastPrefix_succ hlt]
      ext s; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hS, hi⟩ ↦ ⟨hS, Or.inr hi⟩,
        fun ⟨hS, h⟩ ↦ ⟨hS, h.resolve_left (fun heq ↦ hmem (heq ▸ hS))⟩⟩

private lemma mem_vertices_walkPrefixOfFinset {m N k : ℕ} (hk : k ≤ N)
    (S : Finset (Fin m)) (hS : S.card ≤ k) (t : ℕ) (ht : t ≤ m) {w : NEVert m N}
    (hw : w ∈ (walkPrefixOfFinset hk S hS t ht).vertices) :
    ∃ s : ℕ, ∃ hs : s ≤ t, w = vertAtStep hk S hS s (hs.trans ht) := by
  induction t with
  | zero =>
    simp only [walkPrefixOfFinset, ArrowWalk.vertices_castTarget] at hw
    have hw' : w = neSource m N k hk := List.mem_singleton.mp (show w ∈ [neSource m N k hk] from hw)
    exact ⟨0, le_rfl, hw'.trans (NEVert.ext
      (by simp [vertAtStep, prefixCount, eastPrefix_zero])
      (by simp [vertAtStep, prefixCount, eastPrefix_zero]))⟩
  | succ t ih =>
    simp only [walkPrefixOfFinset] at hw
    split_ifs at hw <;> {
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw' | rfl
      · obtain ⟨s, hs, rfl⟩ := ih (Nat.le_of_succ_le ht) hw'
        exact ⟨s, hs.trans (Nat.le_succ t), rfl⟩
      · exact ⟨t + 1, le_rfl, rfl⟩ }

private def walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) :
    ArrowWalk (NEArrow m N) (neSource m N k hk) (neTarget m N l hl) :=
  ArrowWalk.castTarget
    (NEVert.ext
      (by simp [vertAtStep, prefixCount, eastPrefix_full le_rfl, hS]; lia)
      (by simp [vertAtStep, prefixCount, eastPrefix_full le_rfl, hS]; lia))
    (walkPrefixOfFinset hk S (by lia) m le_rfl)

private lemma eastSetOfWalk_walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) :
    eastSetOfWalk (walkOfFinset hk hl hlk S hS) = S := by
  rw [walkOfFinset, eastSetOfWalk_castTarget, eastSetOfWalk_walkPrefixOfFinset,
    eastPrefix_full le_rfl, Finset.inter_univ]

private lemma mem_vertices_walkOfFinset {m N k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) (hlk : l ≤ k)
    (S : Finset (Fin m)) (hS : S.card = k - l) {w : NEVert m N}
    (hw : w ∈ (walkOfFinset hk hl hlk S hS).vertices) :
    ∃ t : ℕ, ∃ ht : t ≤ m, w = vertAtStep hk S (by lia) t ht := by
  rw [walkOfFinset, ArrowWalk.vertices_castTarget] at hw
  exact mem_vertices_walkPrefixOfFinset hk S (by lia) m le_rfl hw

theorem totalPathWeight_neLattice_eq {R : Type*} [CommRing R] {m N k l : ℕ}
    (x y : Fin m → R) (hk : k ≤ N) (hl : l ≤ N) :
    TauCeti.totalPathWeight (neLattice_isAcyclic m N) (neWeight x y)
        (neSource m N k hk) (neTarget m N l hl) =
      weightedPathMat x y k l := by
  rw [weightedPathMat_apply]
  by_cases hrange : l ≤ k ∧ k - l ≤ m
  · rw [ite_eq_left hrange, TauCeti.totalPathWeight_def, elemBivar_def]
    refine Finset.sum_bij (fun p _ ↦ eastSetOfWalk p) ?_ ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [eastSetOfWalk_card]; simp; lia⟩
    · intro p₁ _ p₂ _ hset
      exact eq_of_heq (eastSetOfWalk_inj_aux p₁ p₂ rfl hset).2
    · intro S hS
      have hcard : S.card = k - l := (Finset.mem_powersetCard.mp hS).2
      exact ⟨walkOfFinset hk hl hrange.1 S hcard, TauCeti.mem_arrowWalkFinset _ _,
        eastSetOfWalk_walkOfFinset hk hl hrange.1 S hcard⟩
    · intro p _
      exact pathWeight_neWeight_eq x y hk hl p
  · rw [ite_eq_right hrange]
    refine TauCeti.totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
    have ⟨hx, hy⟩ := neWalk_coords_le p
    simp only [neSource_x, neSource_y, neTarget_x, neTarget_y] at hx hy
    exact hrange ⟨by lia, by lia⟩

private lemma neWalk_vertices_props {m N : ℕ} {u v : NEVert m N}
    (p : @_root_.Quiver.Path (NEVert m N) ⟨NEArrow m N⟩ u v) :
    let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
    (∀ (s : ℕ) (hs : s < p.vertices.length),
      (p.vertices[s]'hs).x + (p.vertices[s]'hs).y = u.x + u.y + s) ∧
    (∀ (s : ℕ) (hs : s + 1 < p.vertices.length),
      (p.vertices[s + 1]'hs).y = (p.vertices[s]'(Nat.lt_of_succ_lt hs)).y ∨
      (p.vertices[s + 1]'hs).y = (p.vertices[s]'(Nat.lt_of_succ_lt hs)).y + 1) ∧
    (∀ h0 : 0 < p.vertices.length, p.vertices[0]'h0 = u) ∧
    (∀ hl : p.length < p.vertices.length, p.vertices[p.length]'hl = v) := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  induction p with
  | nil =>
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · simp only [_root_.Quiver.Path.vertices_nil, List.length_singleton] at hs
      have hs0 : s = 0 := by lia
      subst hs0; simp
    · simp only [_root_.Quiver.Path.vertices_nil, List.length_singleton] at hs; lia
  | @cons w v' q e ih =>
    obtain ⟨ih_sum, ih_step, ih_zero, ih_last⟩ := ih
    have hqlen : q.vertices.length = q.length + 1 := _root_.Quiver.Path.vertices_length q
    have hcv : (q.cons e).vertices = q.vertices ++ [v'] := by
      rw [_root_.Quiver.Path.vertices_cons, List.concat_eq_append]
    have hclen : (q.cons e).vertices.length = q.length + 2 := by
      rw [hcv, List.length_append, hqlen]; simp
    have hlt_get : ∀ (s : ℕ) (hs : s < q.vertices.length) (hs' : s < (q.cons e).vertices.length),
        (q.cons e).vertices[s]'hs' = q.vertices[s]'hs := fun s hs _ ↦ by
      simp only [hcv]; exact List.getElem_append_left hs
    have hend_get : ∀ (hs' : q.length + 1 < (q.cons e).vertices.length),
        (q.cons e).vertices[q.length + 1]'hs' = v' := fun _ ↦ by
      simp only [hcv]; rw [List.getElem_append_right (by lia)]; simp [hqlen]
    refine ⟨?_, ?_, fun h0 ↦ by rw [hlt_get 0 (by lia) h0]; exact ih_zero (by lia),
      fun hl ↦ hend_get hl⟩
    · intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by lia : s < q.length + 2)) with hlt | rfl
      · rw [hlt_get s (by lia) hs]; exact ih_sum s (by lia)
      · rw [hend_get hs]; have := neWalk_sum q; have := neArrow_sum e; lia
    · intro s hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by lia : s + 1 < q.length + 2)) with h | he
      · rw [hlt_get (s + 1) (by lia) hs, hlt_get s (by lia) (Nat.lt_of_succ_lt hs)]
        exact ih_step s (by lia)
      · have hsq : s = q.length := by lia
        subst hsq
        rw [hend_get hs, hlt_get q.length (by lia) (Nat.lt_of_succ_lt hs), ih_last (by lia)]
        cases e <;> [exact Or.inl (by lia); exact Or.inr (by lia)]

private lemma exists_inversion_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ a b : Fin n, a < b ∧ σ b < σ a := by
  by_contra hno; push Not at hno
  have hmono : StrictMono σ := fun a b hab ↦
    lt_of_le_of_ne (hno a b hab) (fun h ↦ hab.ne (σ.injective h))
  have hmono_symm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hge; exact not_lt_of_ge (hmono.monotone (not_lt.mp hge)) (by simpa using hab)
  have hle_id : ∀ (f : Fin n → Fin n), StrictMono f → ∀ i : Fin n, i.1 ≤ (f i).1 := by
    intro f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (f ⟨k, hk'⟩).1 := ih hk'
      have hlt : (f ⟨k, hk'⟩).1 < (f ⟨k + 1, hk⟩).1 :=
        hf (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).1; lia
  apply hσ; ext i
  have h1 := hle_id σ hmono i
  have h2 := hle_id σ.symm hmono_symm (σ i)
  simp only [Equiv.symm_apply_apply] at h2
  change (σ i).1 = i.1; lia

private lemma discrete_ivt_int {m : ℕ} (g : ℕ → ℤ) (h0 : 0 < g 0) (hm : g m < 0)
    (hstep : ∀ s < m, g s - 1 ≤ g (s + 1)) :
    ∃ s ≤ m, g s = 0 := by
  classical
  have hex : ∃ s, s ≤ m ∧ g s ≤ 0 := ⟨m, le_rfl, hm.le⟩
  let s₀ := Nat.find hex
  have hs₀ : s₀ ≤ m ∧ g s₀ ≤ 0 := Nat.find_spec hex
  have hs₀_pos : 0 < s₀ :=
    (Nat.eq_zero_or_pos s₀).resolve_left fun h ↦ by rw [h] at hs₀; lia
  have hprev_gt : 0 < g (s₀ - 1) := by
    by_contra hle
    exact Nat.find_min hex (Nat.sub_lt hs₀_pos Nat.one_pos) ⟨by lia, not_lt.mp hle⟩
  have hst := hstep (s₀ - 1) (by lia)
  rw [Nat.sub_add_cancel hs₀_pos] at hst
  exact ⟨s₀, hs₀.1, by lia⟩

theorem neLattice_nonIntersecting_eq_one {m N r : ℕ} {K J : Fin (r + 1) → ℕ}
    (hK : StrictMono K) (hJ : StrictMono J) (hKN : ∀ q, K q ≤ N) (hJN : ∀ q, J q ≤ N)
    (σ : Equiv.Perm (Fin (r + 1))) (hσ : σ ≠ 1)
    (P : TauCeti.PathTuple (NEArrow m N)
      (fun q ↦ neSource m N (K q) (hKN q))
      (fun q ↦ neTarget m N (J q) (hJN q)) σ) :
    ¬ TauCeti.IsNonIntersecting P := by
  let _ : _root_.Quiver (NEVert m N) := ⟨NEArrow m N⟩
  obtain ⟨a, b, hab, hσba⟩ := exists_inversion_of_ne_one hσ
  let pa : _root_.Quiver.Path (neSource m N (K a) (hKN a))
      (neTarget m N (J (σ a)) (hJN (σ a))) := P a
  let pb : _root_.Quiver.Path (neSource m N (K b) (hKN b))
      (neTarget m N (J (σ b)) (hJN (σ b))) := P b
  have hlen_a : pa.length = m := by have := neWalk_sum pa; simp at this; lia
  have hlen_b : pb.length = m := by have := neWalk_sum pb; simp at this; lia
  have hvlen_a : pa.vertices.length = m + 1 := by rw [_root_.Quiver.Path.vertices_length, hlen_a]
  have hvlen_b : pb.vertices.length = m + 1 := by rw [_root_.Quiver.Path.vertices_length, hlen_b]
  obtain ⟨ha_sum, ha_step, ha_zero, ha_last⟩ := neWalk_vertices_props pa
  obtain ⟨hb_sum, hb_step, hb_zero, hb_last⟩ := neWalk_vertices_props pb
  let g : ℕ → ℤ := fun s ↦
    if hs : s ≤ m then
      (pb.vertices[s]'(by lia)).y - (pa.vertices[s]'(by lia)).y
    else 0
  have hg0 : 0 < g 0 := by
    simp only [g, Nat.zero_le, ↓reduceDIte, hb_zero (by lia), ha_zero (by lia), neSource_y]
    have := hK hab; lia
  have hgm : g m < 0 := by
    simp only [g, le_rfl, ↓reduceDIte]
    have hma : pa.vertices[m]'(by lia) = neTarget m N (J (σ a)) (hJN (σ a)) := by
      simpa [hlen_a] using ha_last (by lia)
    have hmb : pb.vertices[m]'(by lia) = neTarget m N (J (σ b)) (hJN (σ b)) := by
      simpa [hlen_b] using hb_last (by lia)
    rw [hma, hmb, neTarget_y, neTarget_y]
    have := hJ hσba; lia
  have hgstep : ∀ s < m, g s - 1 ≤ g (s + 1) := fun s hs ↦ by
    simp only [g, hs.le, Nat.succ_le_of_lt hs, ↓reduceDIte]
    have := hb_step s (by lia); have := ha_step s (by lia); lia
  obtain ⟨s, hsm, hgs⟩ := discrete_ivt_int g hg0 hgm hgstep
  simp only [g, hsm, ↓reduceDIte] at hgs
  have hvy : (pb.vertices[s]'(by lia)).y = (pa.vertices[s]'(by lia)).y := by lia
  have hs_a := ha_sum s (by lia); have hs_b := hb_sum s (by lia)
  simp only [neSource_x, neSource_y, neg_add_cancel, zero_add] at hs_a hs_b
  have hveq : pb.vertices[s]'(by lia) = pa.vertices[s]'(by lia) := NEVert.ext (by lia) hvy
  have hma_mem : pa.vertices[s]'(by lia) ∈ (P a).vertices :=
    List.getElem_mem (l := pa.vertices) (n := s) (by lia)
  have hmb_mem : pa.vertices[s]'(by lia) ∈ (P b).vertices :=
    hveq ▸ List.getElem_mem (l := pb.vertices) (n := s) (by lia)
  intro hnon
  exact (TauCeti.areVertexDisjoint_iff.mp ((TauCeti.isNonIntersecting_iff.mp hnon) hab.ne))
    (pa.vertices[s]'(by lia)) hma_mem hmb_mem

theorem minor_weightedPathMat_eq_sum_nonIntersecting {R : Type*} [CommRing R] {m N r : ℕ}
    (x y : Fin m → R) {K J : Fin (r + 1) → ℕ}
    (hK : StrictMono K) (hJ : StrictMono J) (hKN : ∀ q, K q ≤ N) (hJN : ∀ q, J q ≤ N) :
    minor (weightedPathMat x y) K J =
      ∑ P ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic m N)
          (fun q ↦ neSource m N (K q) (hKN q))
          (fun q ↦ neTarget m N (J q) (hJN q)) 1,
        TauCeti.pathTupleWeight (neWeight x y) P := by
  have hmat : (weightedPathMat x y).submatrix K J =
      Matrix.of fun i j : Fin (r + 1) ↦
        TauCeti.totalPathWeight (neLattice_isAcyclic m N) (neWeight x y)
          (neSource m N (K i) (hKN i)) (neTarget m N (J j) (hJN j)) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    exact (totalPathWeight_neLattice_eq x y (hKN i) (hJN j)).symm
  rw [minor_def, hmat]
  exact TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id (neLattice_isAcyclic m N)
    (neWeight x y) (fun q ↦ neSource m N (K q) (hKN q)) (fun q ↦ neTarget m N (J q) (hJN q))
    (fun σ hσ P ↦ neLattice_nonIntersecting_eq_one hK hJ hKN hJN σ hσ P)

theorem minor_weightedPathMat_eq_zero_of_lt {R : Type*} [CommRing R] {d r : ℕ}
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → R) {K : Fin (r + 1) → ℕ}
    (h : K 0 < r ∨ d < K (Fin.last r)) :
    minor (weightedPathMat x y) K (fun q ↦ r + q.1) = 0 := by
  rw [minor_def]
  rcases h with hlt | hgt
  · refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (r + 1)) fun q ↦ ?_
    simp only [Matrix.submatrix_apply, weightedPathMat_apply]
    exact ite_eq_right (by lia)
  · refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun q ↦ ?_
    simp only [Matrix.submatrix_apply, weightedPathMat_apply]
    exact ite_eq_right (by lia)

private lemma multiFactorial_bivarDeg (d k : ℕ) :
    MvPolynomial.multiFactorial (bivarDeg d k) = k.factorial * (d - k).factorial := by
  rw [MvPolynomial.multiFactorial_def, Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
    Fin.prod_univ_two, bivarDeg_apply_zero, bivarDeg_apply_one]

theorem constantCoeff_diffOp_monomial_bivar {d k : ℕ} (F : MvPolynomial (Fin 2) ℝ) (hk : k ≤ d) :
    constantCoeff (diffOp (X 0 ^ k * X 1 ^ (d - k)) F) =
      (d.factorial : ℝ) * normCoeffNat d F k := by
  have hmon : (X 0 ^ k * X 1 ^ (d - k) : MvPolynomial (Fin 2) ℝ) = monomial (bivarDeg d k) 1 := by
    rw [bivarDeg_def, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.constantCoeff_diffOp_eq_fischerBilin, MvPolynomial.fischerBilin_def,
    MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, mul_one, multiFactorial_bivarDeg, ← choose_mul_normCoeffNat F hk]
  have hfac :
      (k.factorial : ℝ) * ((d - k).factorial : ℝ) * (d.choose k : ℝ) = (d.factorial : ℝ) := by
    have hcast : ((d.choose k * k.factorial * (d - k).factorial : ℕ) : ℝ) = (d.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    push_cast at hcast; linarith
  push_cast
  linear_combination normCoeffNat d F k * hfac

theorem permutedMixedHessian_eq_factor_entry {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) (p q : Fin (r + 1)) :
    permutedMixedHessian d r F x y p q =
      (d.factorial : ℝ) *
        ∑ k ∈ Finset.range (d + 1),
          biInfToeplitz d F p.1 k * weightedPathMat x y k (r + q.1) := by
  rw [permutedMixedHessian_apply, linearProd_eq_sum_elemBivar, monomBasis_def, monomBasis_def]
  have hrev : p.rev.1 = r - p.1 := by simp [Fin.val_rev]
  rw [Finset.sum_mul, Finset.sum_mul, map_sum diffOp, LinearMap.sum_apply, map_sum constantCoeff]
  have hterm : ∀ e ∈ Finset.range (d - 2 * r + 1),
      constantCoeff (diffOp (C (elemBivar x y e) * X 0 ^ e * X 1 ^ (d - 2 * r - e) *
        (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1))) F) =
      (d.factorial : ℝ) * (normCoeffNat d F (e + r + q.1 - p.1) * elemBivar x y e) := by
    intro e he
    have he' : e ≤ d - 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hpoly : C (elemBivar x y e) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ e * X 1 ^ (d - 2 * r - e) *
        (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1)) =
        C (elemBivar x y e) * (X 0 ^ (e + r + q.1 - p.1) * X 1 ^ (d - (e + r + q.1 - p.1))) := by
      have hexp0 : e + p.rev.1 + q.1 = e + r + q.1 - p.1 := by lia
      have hexp1 : (d - 2 * r - e) + (r - p.rev.1) + (r - q.1) = d - (e + r + q.1 - p.1) := by
        lia
      calc C (elemBivar x y e) * (X 0 : MvPolynomial (Fin 2) ℝ) ^ e * X 1 ^ (d - 2 * r - e) *
              (X 0 ^ p.rev.1 * X 1 ^ (r - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (r - q.1))
          = C (elemBivar x y e) * ((X 0 ^ e * X 0 ^ p.rev.1 * X 0 ^ q.1) *
              (X 1 ^ (d - 2 * r - e) * X 1 ^ (r - p.rev.1) * X 1 ^ (r - q.1))) := by ring
        _ = C (elemBivar x y e) * (X 0 ^ (e + p.rev.1 + q.1) *
              X 1 ^ ((d - 2 * r - e) + (r - p.rev.1) + (r - q.1))) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ = _ := by rw [hexp0, hexp1]
    rw [hpoly, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_C_mul, map_mul,
      constantCoeff_C, constantCoeff_diffOp_monomial_bivar F (by lia)]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1; symm
  rw [← Finset.sum_subset (s₁ := (Finset.range (d - 2 * r + 1)).image (fun e ↦ e + r + q.1))
    (fun k hk ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      exact Finset.mem_range.mpr (by lia))
    (fun k _ hnot ↦ by
      rw [weightedPathMat_apply]
      have hcond : ¬ (r + q.1 ≤ k ∧ k - (r + q.1) ≤ d - 2 * r) := fun ⟨h1, h2⟩ ↦
        hnot (Finset.mem_image.mpr ⟨k - (r + q.1), Finset.mem_range.mpr (by lia), by lia⟩)
      rw [ite_eq_right hcond, mul_zero])]
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ by lia)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he' := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  simp only [biInfToeplitz_apply, weightedPathMat_apply]
  rw [ite_eq_left (by lia), ite_eq_left (by lia)]
  have hsub : e + r + q.1 - (r + q.1) = e := by lia
  rw [hsub]

theorem permutedMixedHessian_eq_factor {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) :
    permutedMixedHessian d r F x y =
      (d.factorial : ℝ) • (toeplitzMatrix d r F * weightedPathMatFin d r x y) := by
  ext p q
  rw [permutedMixedHessian_eq_factor_entry F hr x y p q, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  congr 1
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin (d - r + 1))).image (fun j ↦ j.1 + r))
    (fun k hk ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by lia))
    (fun k hk hnot ↦ by
      have hk_lt : k < r := by
        by_contra hge
        have hkr : k - r < d - r + 1 := by have := Finset.mem_range.mp hk; lia
        exact hnot (Finset.mem_image.mpr ⟨⟨k - r, hkr⟩, Finset.mem_univ _, by simp; lia⟩)
      simp only [weightedPathMat_apply]
      rw [ite_eq_right (by lia), mul_zero])]
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ Fin.ext (by lia))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [toeplitzMatrix_eq_biInfToeplitz, weightedPathMatFin_apply]

theorem exchangeMatrix_mul_derivHessian_eq_contiguousSubmatrix {d j a : ℕ}
    (F : MvPolynomial (Fin 2) ℝ) (hj : 2 * j ≤ d) (ha : a ≤ d - 2 * j) :
    Matrix.exchangeMatrix (j + 1) ℝ * derivHessian d j a F =
      (d.factorial : ℝ) •
        (toeplitzMatrix d j F).contiguousSubmatrix (j + 1) (i₀ := 0) (j₀ := a)
          (by lia) (by lia) := by
  ext p q
  rw [Matrix.exchangeMatrix_mul, Matrix.submatrix_apply, id_eq, derivHessian_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.contiguousSubmatrix_apply, toeplitzMatrix_apply,
    monomBasis_def, monomBasis_def]
  have hrev : p.rev.1 = j - p.1 := by simp [Fin.val_rev]
  have hpoly : (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ (d - 2 * j - a) *
      (X 0 ^ p.rev.1 * X 1 ^ (j - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (j - q.1)) =
      X 0 ^ (j + (a + q.1) - (0 + p.1)) * X 1 ^ (d - (j + (a + q.1) - (0 + p.1))) := by
    have hexp0 : a + p.rev.1 + q.1 = j + (a + q.1) - (0 + p.1) := by lia
    have hexp1 : (d - 2 * j - a) + (j - p.rev.1) + (j - q.1) =
        d - (j + (a + q.1) - (0 + p.1)) := by lia
    calc (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ (d - 2 * j - a) *
            (X 0 ^ p.rev.1 * X 1 ^ (j - p.rev.1)) * (X 0 ^ q.1 * X 1 ^ (j - q.1))
        = (X 0 ^ a * X 0 ^ p.rev.1 * X 0 ^ q.1) *
            (X 1 ^ (d - 2 * j - a) * X 1 ^ (j - p.rev.1) * X 1 ^ (j - q.1)) := by ring
      _ = X 0 ^ (a + p.rev.1 + q.1) *
            X 1 ^ ((d - 2 * j - a) + (j - p.rev.1) + (j - q.1)) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ = _ := by rw [hexp0, hexp1]
  rw [hpoly]
  exact constantCoeff_diffOp_monomial_bivar F (by lia)

theorem minor_biInfToeplitz_eq_maxMinor_toeplitzMatrix {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (K : Fin (r + 1) → Fin (d - r + 1)) :
    minor (biInfToeplitz d F) Fin.val (fun q ↦ (K q).1 + r) =
      maxMinor (toeplitzMatrix d r F) K := by
  rw [minor_def, maxMinor_def]
  congr 1; ext p q
  simp only [Matrix.submatrix_apply, id_eq]
  exact (toeplitzMatrix_eq_biInfToeplitz d r F p (K q)).symm

theorem det_permutedMixedHessian_eq_sum_maxMinor {d r : ℕ} (F : MvPolynomial (Fin 2) ℝ)
    (hr : 2 * r ≤ d) (x y : Fin (d - 2 * r) → ℝ) :
    (permutedMixedHessian d r F x y).det =
      (d.factorial : ℝ) ^ (r + 1) *
        ∑ K : {s : Finset (Fin (d - r + 1)) // s.card = r + 1},
          maxMinor (toeplitzMatrix d r F) (K.1.orderEmbOfFin K.2) *
            minor (weightedPathMat x y)
              (fun q ↦ (K.1.orderEmbOfFin K.2 q).1 + r) (fun q ↦ r + q.1) := by
  rw [permutedMixedHessian_eq_factor F hr x y, Matrix.det_smul, Fintype.card_fin]
  congr 1
  rw [← Matrix.submatrix_id_id (toeplitzMatrix d r F * weightedPathMatFin d r x y),
    Matrix.det_submatrix_mul_eq_sum_finset]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [maxMinor_def, minor_def]
  congr 2

private lemma strictMono_fin_step_le {a b : ℕ} {f : Fin a → Fin b} (hf : StrictMono f)
    {i j : Fin a} (hij : i ≤ j) : (f i).1 + (j.1 - i.1) ≤ (f j).1 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  induction t generalizing j with
  | zero => have heq : i = j := Fin.ext (by lia); subst heq; simp
  | succ t ih =>
    let j' : Fin a := ⟨i.1 + t, by lia⟩
    have h1 := ih (j := j') (by change i.1 ≤ i.1 + t; lia) rfl
    have h2 : (f j').1 < (f j).1 := hf (by change i.1 + t < j.1; lia)
    change (f i).1 + (i.1 + t - i.1) ≤ (f j').1 at h1
    lia

private lemma strictMono_K_bounds {d r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hK : StrictMono K) (q : Fin (r + 1)) :
    q.1 ≤ (K q).1 ∧ (K q).1 - q.1 ≤ d - 2 * r := by
  have h1 := strictMono_fin_step_le hK (Fin.zero_le q)
  have h2 := strictMono_fin_step_le hK (Fin.le_last q)
  have hlast : (K (Fin.last r)).1 ≤ d - r := Nat.lt_succ_iff.mp (K (Fin.last r)).2
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last] at h1 h2
  exact ⟨by lia, by lia⟩

private lemma prefixCount_eastPrefix {m e t : ℕ} (he : e ≤ m) :
    prefixCount (eastPrefix m e) t = min e t := by
  have hinter : eastPrefix m e ∩ eastPrefix m t = eastPrefix m (min e t) := by
    ext s; simp [eastPrefix, lt_min_iff]
  rw [prefixCount, hinter, card_eastPrefix (le_trans (min_le_left e t) he)]

/-- greedyPathTuple; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
def greedyPathTuple {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    TauCeti.PathTuple (NEArrow (d - 2 * r) N)
      (fun q ↦ neSource (d - 2 * r) N ((K q).1 + r) (by have := (K q).2; lia))
      (fun q ↦ neTarget (d - 2 * r) N (r + q.1) (by lia)) 1 := fun q ↦
  let hKb := strictMono_K_bounds hK q
  walkOfFinset
    (hk := by have := (K q).2; lia)
    (hl := by simp; lia)
    (hlk := by simp; lia)
    (eastPrefix (d - 2 * r) ((K q).1 - q.1))
    (by rw [card_eastPrefix hKb.2]; simp; lia)

private lemma eastSetOfWalk_greedyPathTuple {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) (q : Fin (r + 1)) :
    eastSetOfWalk (greedyPathTuple hr hdN hK q) =
      eastPrefix (d - 2 * r) ((K q).1 - q.1) := by
  dsimp only [greedyPathTuple]
  exact eastSetOfWalk_walkOfFinset _ _ _ _ _

theorem greedyPathTuple_isNonIntersecting {d r N : ℕ} (hr : 2 * r ≤ d) (hdN : d ≤ N)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    TauCeti.IsNonIntersecting (greedyPathTuple hr hdN hK) := by
  rw [TauCeti.isNonIntersecting_iff_forall_lt]
  intro q₁ q₂ hq
  rw [TauCeti.areVertexDisjoint_iff]
  intro w hw₁ hw₂
  dsimp only [greedyPathTuple] at hw₁ hw₂
  obtain ⟨t₁, _, hw₁_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₁
  obtain ⟨t₂, _, hw₂_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₂
  have hweq := hw₁_eq.symm.trans hw₂_eq
  have h1 := strictMono_K_bounds hK q₁; have h2 := strictMono_K_bounds hK q₂
  have hpc₁ := prefixCount_eastPrefix (t := t₁) h1.2
  have hpc₂ := prefixCount_eastPrefix (t := t₂) h2.2
  have hx := congrArg NEVert.x hweq; have hy := congrArg NEVert.y hweq
  simp only [vertAtStep, hpc₁, hpc₂] at hx hy
  have hKlt : (K q₁).1 < (K q₂).1 := hK hq
  have hqlt : q₁.1 < q₂.1 := hq
  rcases le_total ((K q₁).1 - q₁.1) t₁ with hle₁ | hle₁
  · rw [min_eq_left hle₁] at hx
    have hmin₂ : min ((K q₂).1 - q₂.1) t₂ ≤ (K q₂).1 - q₂.1 := min_le_left _ _
    lia
  · rw [min_eq_right hle₁] at hy
    have hmin₂ : min ((K q₂).1 - q₂.1) t₂ ≤ t₂ := min_le_right _ _
    lia

private lemma pathWeight_neWeight_nonneg {m N : ℕ} {x y : Fin m → ℝ}
    (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s) {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    0 ≤ pathWeight (neWeight x y) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathWeight_cons]; refine mul_nonneg ih ?_
    cases e <;> [exact (hxy _).1; exact (hxy _).2]

private lemma pathWeight_neWeight_pos {m N : ℕ} {x y : Fin m → ℝ}
    (hxy : ∀ s, 0 < x s ∧ 0 < y s) {u v : NEVert m N} (p : ArrowWalk (NEArrow m N) u v) :
    0 < pathWeight (neWeight x y) p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathWeight_cons]; refine mul_pos ih ?_
    cases e <;> [exact (hxy _).1; exact (hxy _).2]

theorem minor_weightedPathMat_nonneg_of_nonneg {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    0 ≤ minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; lia) (fun _ _ hab ↦ by change _ < _ at hab; lia)
    (fun q ↦ by have := (K q).2; lia) (fun q ↦ by lia)]
  exact Finset.sum_nonneg fun P _ ↦
    Finset.prod_nonneg fun q _ ↦ pathWeight_neWeight_nonneg hxy (P q)

theorem minor_weightedPathMat_pos_of_pos {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 < x s ∧ 0 < y s)
    {K : Fin (r + 1) → Fin (d - r + 1)} (hK : StrictMono K) :
    0 < minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; lia) (fun _ _ hab ↦ by change _ < _ at hab; lia)
    (fun q ↦ by have := (K q).2; lia) (fun q ↦ by lia)]
  have hmem : greedyPathTuple hr le_rfl hK ∈
      TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d)
        (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; lia))
        (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by lia)) 1 :=
    (TauCeti.mem_nonIntersectingFinset _).mpr (greedyPathTuple_isNonIntersecting hr le_rfl hK)
  have hpos : 0 < TauCeti.pathTupleWeight (neWeight x y) (greedyPathTuple hr le_rfl hK) :=
    Finset.prod_pos fun q _ ↦ pathWeight_neWeight_pos hxy _
  exact lt_of_lt_of_le hpos <|
    Finset.single_le_sum (fun P _ ↦ Finset.prod_nonneg fun q _ ↦
      pathWeight_neWeight_nonneg (fun s ↦ ⟨(hxy s).1.le, (hxy s).2.le⟩) (P q)) hmem

theorem exists_minor_weightedPathMat_pos_of_closedCone {d r : ℕ} (hr : 2 * r ≤ d)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s ∧ (x s ≠ 0 ∨ y s ≠ 0)) :
    ∃ K : Fin (r + 1) → Fin (d - r + 1), StrictMono K ∧
      0 < minor (weightedPathMat x y) (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  let S : Finset (Fin (d - 2 * r)) := Finset.univ.filter fun s ↦ 0 < x s
  have hScard : S.card ≤ d - 2 * r := by simpa [Finset.card_fin] using Finset.card_le_univ S
  let K : Fin (r + 1) → Fin (d - r + 1) := fun q ↦ ⟨S.card + q.1, by lia⟩
  have hK : StrictMono K := fun a b hab ↦ Nat.add_lt_add_left hab S.card
  refine ⟨K, hK, ?_⟩
  rw [minor_weightedPathMat_eq_sum_nonIntersecting (N := d) x y
    (fun _ _ hab ↦ by have := hK hab; lia) (fun _ _ hab ↦ by change _ < _ at hab; lia)
    (fun q ↦ by have := (K q).2; lia) (fun q ↦ by lia)]
  let P₀ : TauCeti.PathTuple (NEArrow (d - 2 * r) d)
      (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; lia))
      (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by lia)) 1 := fun q ↦
    walkOfFinset (hk := by have := (K q).2; lia) (hl := by simp; lia)
      (hlk := by simp [K]; lia) S (by simp [K]; lia)
  have hP₀_non : TauCeti.IsNonIntersecting P₀ := by
    rw [TauCeti.isNonIntersecting_iff_forall_lt]
    intro q₁ q₂ hq; rw [TauCeti.areVertexDisjoint_iff]; intro w hw₁ hw₂
    obtain ⟨t₁, _, hw₁_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₁
    obtain ⟨t₂, _, hw₂_eq⟩ := mem_vertices_walkOfFinset _ _ _ _ _ hw₂
    have hweq := hw₁_eq.symm.trans hw₂_eq
    have hx := congrArg NEVert.x hweq; have hy := congrArg NEVert.y hweq
    simp only [vertAtStep, K] at hx hy
    have ht : t₁ = t₂ := by
      have := (prefixCount_le S t₁).2; have := (prefixCount_le S t₂).2; lia
    subst ht
    have hqlt : q₁.1 < q₂.1 := hq; lia
  have hmem : P₀ ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d)
      (fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; lia))
      (fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by lia)) 1 :=
    (TauCeti.mem_nonIntersectingFinset _).mpr hP₀_non
  have hP₀_pos : 0 < TauCeti.pathTupleWeight (neWeight x y) P₀ := by
    refine Finset.prod_pos fun q _ ↦ ?_
    rw [pathWeight_neWeight_eq, eastSetOfWalk_walkOfFinset]
    refine mul_pos (Finset.prod_pos fun s hs ↦ (Finset.mem_filter.mp hs).2)
      (Finset.prod_pos fun s hs ↦ ?_)
    have hnx : ¬ 0 < x s := fun h ↦
      (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    obtain ⟨hx0, hy0, hne⟩ := hxy s
    exact lt_of_le_of_ne hy0 (hne.resolve_left (not_not.mpr (le_antisymm (not_lt.mp hnx) hx0))).symm
  exact lt_of_lt_of_le hP₀_pos <|
    Finset.single_le_sum (fun P _ ↦ Finset.prod_nonneg fun q _ ↦
      pathWeight_neWeight_nonneg (fun s ↦ ⟨(hxy s).1, (hxy s).2.1⟩) (P q)) hmem

/-- specWeightedPathMinor; adapted from `Papers.arxiv_2602_09976.MixedHessians`. -/
noncomputable def specWeightedPathMinor (d i r : ℕ)
    (K : Fin (r + 1) → Fin (d - r + 1)) : Polynomial ℝ :=
  minor
    (weightedPathMat (m := d - 2 * r)
      (fun _ ↦ (1 : Polynomial ℝ))
      (fun s ↦ if s.1 < i - r then Polynomial.X else 1))
    (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1)

theorem specWeightedPathMinor_def (d i r : ℕ) (K : Fin (r + 1) → Fin (d - r + 1)) :
    specWeightedPathMinor d i r K =
      minor
        (weightedPathMat (m := d - 2 * r)
          (fun _ ↦ (1 : Polynomial ℝ))
          (fun s ↦ if s.1 < i - r then Polynomial.X else 1))
        (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by rfl

theorem eval_specWeightedPathMinor (d i r : ℕ) (K : Fin (r + 1) → Fin (d - r + 1)) (t : ℝ) :
    (specWeightedPathMinor d i r K).eval t =
      minor
        (weightedPathMat (m := d - 2 * r)
          (fun _ ↦ (1 : ℝ))
          (fun s ↦ if s.1 < i - r then t else 1))
        (fun q ↦ (K q).1 + r) (fun q ↦ r + q.1) := by
  rw [specWeightedPathMinor_def, ← Polynomial.coe_evalRingHom, minor_weightedPathMat_map]
  congr 2
  · funext s; simp
  · funext s; by_cases h : s.1 < i - r <;> simp [h]

private lemma pathWeight_spec_eq_X_pow {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hr : 2 * r ≤ d) (q : Fin (r + 1))
    (p : ArrowWalk (NEArrow (d - 2 * r) d)
      (neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; lia))
      (neTarget (d - 2 * r) d (r + q.1) (by lia))) :
    pathWeight
        (neWeight (fun _ : Fin (d - 2 * r) ↦ (1 : Polynomial ℝ))
          (fun s ↦ if s.1 < i - r then Polynomial.X else 1)) p =
      Polynomial.X ^ (eastPrefix (d - 2 * r) (i - r) \ eastSetOfWalk p).card := by
  rw [pathWeight_neWeight_eq, Finset.prod_const_one, one_mul, Finset.prod_ite,
    Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 2; ext s; simp [eastPrefix, Finset.mem_filter, Finset.mem_sdiff, and_comm]

theorem specWeightedPathMinor_eq_X_pow_mul {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    ∃ Q : Polynomial ℝ,
      specWeightedPathMinor d i r K =
        Polynomial.X ^ (alphaStat i r (fun q ↦ (K q).1)) * Q ∧
      1 ≤ Q.eval 0 := by
  have hr : 2 * r ≤ d := by lia
  have hir : i - r ≤ d - 2 * r := by lia
  let xP : Fin (d - 2 * r) → Polynomial ℝ := fun _ ↦ 1
  let yP : Fin (d - 2 * r) → Polynomial ℝ := fun s ↦ if s.1 < i - r then Polynomial.X else 1
  let A : Fin (r + 1) → NEVert (d - 2 * r) d :=
    fun q ↦ neSource (d - 2 * r) d ((K q).1 + r) (by have := (K q).2; lia)
  let B : Fin (r + 1) → NEVert (d - 2 * r) d :=
    fun q ↦ neTarget (d - 2 * r) d (r + q.1) (by lia)
  let degP : TauCeti.PathTuple (NEArrow (d - 2 * r) d) A B 1 → ℕ :=
    fun P ↦ ∑ q : Fin (r + 1), (eastPrefix (d - 2 * r) (i - r) \ eastSetOfWalk (P q)).card
  have hdeg_ge : ∀ P : TauCeti.PathTuple (NEArrow (d - 2 * r) d) A B 1,
      alphaStat i r (fun q ↦ (K q).1) ≤ degP P := fun P ↦ by
    rw [alphaStat_def]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hKb := strictMono_K_bounds hK q
    have hcard_E : (eastSetOfWalk (P q)).card = (K q).1 - q.1 := by
      rw [eastSetOfWalk_card]; simp [A, B]; lia
    have hle := Finset.le_card_sdiff (eastSetOfWalk (P q)) (eastPrefix (d - 2 * r) (i - r))
    rw [card_eastPrefix hir, hcard_E] at hle
    lia
  let Q : Polynomial ℝ :=
    ∑ P ∈ TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d) A B 1,
      Polynomial.X ^ (degP P - alphaStat i r (fun q ↦ (K q).1))
  refine ⟨Q, ?_, ?_⟩
  · rw [specWeightedPathMinor_def,
      minor_weightedPathMat_eq_sum_nonIntersecting (N := d) xP yP
        (fun _ _ hab ↦ by have := hK hab; lia) (fun _ _ hab ↦ by change _ < _ at hab; lia)
        (fun q ↦ by have := (K q).2; lia) (fun q ↦ by lia),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [TauCeti.pathTupleWeight_def]
    have hprod : ∏ q : Fin (r + 1), pathWeight (neWeight xP yP) (P q) = Polynomial.X ^ degP P := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun q _ ↦ pathWeight_spec_eq_X_pow hr q (P q)
    rw [hprod, ← pow_add, Nat.add_sub_of_le (hdeg_ge P)]
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    have hmem : greedyPathTuple hr le_rfl hK ∈
        TauCeti.nonIntersectingFinset (neLattice_isAcyclic (d - 2 * r) d) A B 1 :=
      (TauCeti.mem_nonIntersectingFinset _).mpr (greedyPathTuple_isNonIntersecting hr le_rfl hK)
    have hdeg_greedy : degP (greedyPathTuple hr le_rfl hK) = alphaStat i r (fun q ↦ (K q).1) := by
      rw [alphaStat_def]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hKb := strictMono_K_bounds hK q
      rw [eastSetOfWalk_greedyPathTuple hr le_rfl hK q]
      rcases le_total ((K q).1 - q.1) (i - r) with hle | hle
      · have hsub : eastPrefix (d - 2 * r) ((K q).1 - q.1) ⊆ eastPrefix (d - 2 * r) (i - r) :=
          fun s hs ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hle⟩
        rw [Finset.card_sdiff_of_subset hsub, card_eastPrefix hir, card_eastPrefix hKb.2]; lia
      · have hemp : eastPrefix (d - 2 * r) (i - r) \ eastPrefix (d - 2 * r) ((K q).1 - q.1) = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr fun s hs ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ s, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hle⟩
        rw [hemp, Finset.card_empty]; lia
    have hterm_one :
        Polynomial.evalRingHom (0 : ℝ) (Polynomial.X ^ (degP (greedyPathTuple hr le_rfl hK) -
          alphaStat i r (fun q ↦ (K q).1))) = 1 := by
      rw [hdeg_greedy, Nat.sub_self, pow_zero, map_one]
    rw [← hterm_one]
    refine Finset.single_le_sum
      (f := fun P ↦ Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.X ^ (degP P - alphaStat i r (fun q ↦ (K q).1)))) ?_ hmem
    intro P _
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_nonneg le_rfl _

theorem specWeightedPathMinor_ne_zero {d i r : ℕ} {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    specWeightedPathMinor d i r K ≠ 0 := by
  obtain ⟨Q, hQ, hQ0⟩ := specWeightedPathMinor_eq_X_pow_mul hri hid hK
  rw [hQ]
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0; linarith
  exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hQne

theorem rootMultiplicity_zero_specWeightedPathMinor {d i r : ℕ}
    {K : Fin (r + 1) → Fin (d - r + 1)}
    (hri : r ≤ i) (hid : i ≤ d / 2) (hK : StrictMono K) :
    (specWeightedPathMinor d i r K).rootMultiplicity 0 =
      alphaStat i r (fun q ↦ (K q).1) := by
  obtain ⟨Q, hQ, hQ0⟩ := specWeightedPathMinor_eq_X_pow_mul hri hid hK
  have hQne : Q ≠ 0 := fun h ↦ by simp [h] at hQ0; linarith
  have hnotroot : ¬ Polynomial.IsRoot Q 0 := fun h ↦ by rw [Polynomial.IsRoot.def] at h; linarith
  have hrew : Polynomial.X ^ (alphaStat i r (fun q ↦ (K q).1)) * Q =
      Q * (Polynomial.X - Polynomial.C (0 : ℝ)) ^ (alphaStat i r (fun q ↦ (K q).1)) := by
    simp [mul_comm]
  rw [hQ, hrew, Polynomial.rootMultiplicity_mul_X_sub_C_pow hQne,
    Polynomial.rootMultiplicity_eq_zero hnotroot, zero_add]

end RealRooted.BinaryLorentzian
