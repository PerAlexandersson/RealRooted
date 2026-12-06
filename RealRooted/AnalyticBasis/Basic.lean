/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Collocation systems and infinite Wronskians

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/Defs.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace RealRooted.AnalyticBasis

/-- The **collocation matrix** `M_{f, x}` of a system of functions `f : Fin n → α → R` at nodes
`x : Fin n → α`, with `(i, j)` entry `f j (x i)`. -/
def collocationMatrix {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ f j (x i)

/-- Definitional unfolding of `collocationMatrix`. -/
theorem collocationMatrix_def {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α) :
    collocationMatrix f x = Matrix.of fun i j ↦ f j (x i) :=
  rfl

/-- Entry formula for a collocation matrix. -/
@[simp, grind =]
theorem collocationMatrix_apply {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α)
    (i j : Fin n) : collocationMatrix f x i j = f j (x i) :=
  rfl

/-- Any submatrix of a collocation matrix has entries `f (cols s) (x (rows r))`. -/
theorem collocationMatrix_submatrix {n k l : ℕ} {α R : Type*} (f : Fin n → α → R)
    (x : Fin n → α) (rows : Fin k → Fin n) (cols : Fin l → Fin n) :
    (collocationMatrix f x).submatrix rows cols =
      Matrix.of fun r s ↦ f (cols s) (x (rows r)) :=
  rfl

/-- A square submatrix of a collocation matrix is itself a collocation matrix. -/
theorem collocationMatrix_submatrix_square {n k : ℕ} {α R : Type*} (f : Fin n → α → R)
    (x : Fin n → α) (rows cols : Fin k → Fin n) :
    (collocationMatrix f x).submatrix rows cols = collocationMatrix (f ∘ cols) (x ∘ rows) :=
  rfl

/-- Permuting the nodes of a collocation matrix permutes its rows. -/
theorem collocationMatrix_comp_perm {n : ℕ} {α R : Type*} (f : Fin n → α → R) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) :
    collocationMatrix f (x ∘ σ) = (collocationMatrix f x).submatrix σ id :=
  rfl

/-- A system `f : Fin n → ℝ → ℝ` is **totally positive (TP) on `I`** (in the sense of all
minors being nonnegative) if `collocationMatrix f x` is `Matrix.IsTotallyNonneg` for every
strictly increasing tuple of nodes `x` in `I`. -/
def IsTotallyNonnegSystemOn {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyNonneg

/-- Definitional unfolding of `IsTotallyNonnegSystemOn`. -/
theorem isTotallyNonnegSystemOn_def {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsTotallyNonnegSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x → (collocationMatrix f x).IsTotallyNonneg :=
  Iff.rfl

/-- Characterization of `IsTotallyNonnegSystemOn` via `Matrix.IsTotallyNonnegRect`. -/
theorem isTotallyNonnegSystemOn_iff {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    IsTotallyNonnegSystemOn f I ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → StrictMono x →
        (collocationMatrix f x).IsTotallyNonnegRect :=
  Iff.rfl

/-- Total positivity on a set restricts to every subset. -/
theorem IsTotallyNonnegSystemOn.mono {n : ℕ} {f : Fin n → ℝ → ℝ} {I I' : Set ℝ}
    (hf : IsTotallyNonnegSystemOn f I) (hsub : I' ⊆ I) : IsTotallyNonnegSystemOn f I' :=
  fun x hx hmono ↦ hf x (fun i ↦ hsub (hx i)) hmono

/-- The collocation matrix of a TP system at strictly increasing nodes in `I` is totally
nonnegative. -/
theorem IsTotallyNonnegSystemOn.isTotallyNonneg {n : ℕ} {f : Fin n → ℝ → ℝ} {I : Set ℝ}
    (hf : IsTotallyNonnegSystemOn f I) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hmono : StrictMono x) :
    (collocationMatrix f x).IsTotallyNonneg :=
  hf x hx hmono
/-- Order embedding `Fin j ↪o Fin n` selecting the contiguous block of `j` indices ending at
`i - 1`, namely `i - j, …, i - 1` (0-indexed version of `i - j + 1, …, i`). -/
def initialRowEmb {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r ↦ ⟨i - j + r.1, by lia⟩) fun a b hab ↦ by
    change i - j + a.1 < i - j + b.1
    change a.1 < b.1 at hab
    lia

/-- Definitional value of `initialRowEmb`. -/
theorem initialRowEmb_apply {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    initialRowEmb j i hji hin r = ⟨i - j + r.1, by lia⟩ :=
  rfl

/-- Natural-number value of `initialRowEmb`. -/
@[simp, grind =]
theorem val_initialRowEmb {n : ℕ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    (initialRowEmb j i hji hin r : ℕ) = i - j + r.1 :=
  rfl

/-- Order embedding `Fin j ↪o Fin n` selecting the leading `j` indices `0, …, j - 1`
(0-indexed version of `1, …, j`). -/
def initialColEmb {n : ℕ} (j : ℕ) (hjn : j ≤ n) : Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨c.1, by lia⟩) fun _ _ hab ↦ hab

/-- Definitional value of `initialColEmb`. -/
theorem initialColEmb_apply {n : ℕ} (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    initialColEmb j hjn c = ⟨c.1, by lia⟩ :=
  rfl

/-- Natural-number value of `initialColEmb`. -/
@[simp, grind =]
theorem val_initialColEmb {n : ℕ} (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    (initialColEmb j hjn c : ℕ) = c.1 :=
  rfl

/-- When `i = j`, `initialRowEmb` coincides with `initialColEmb`. -/
@[simp]
theorem initialRowEmb_self {n : ℕ} (j : ℕ) (hjn : j ≤ n) :
    initialRowEmb j j le_rfl hjn = initialColEmb j hjn := by
  ext c
  simp

/-- The contiguous slice of nodes `(x_{i-j}, …, x_{i-1})` (1-indexed `(x_{i-j+1}, …, x_i)`). -/
def initialNodes {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    Fin j → α :=
  fun r ↦ x (initialRowEmb j i hji hin r)

/-- Definitional unfolding of `initialNodes`. -/
theorem initialNodes_def {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) :
    initialNodes x j i hji hin = fun r ↦ x ⟨i - j + r.1, by lia⟩ :=
  rfl

/-- Entry formula for `initialNodes`. -/
@[simp, grind =]
theorem initialNodes_apply {n : ℕ} {α : Type*} (x : Fin n → α) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (r : Fin j) :
    initialNodes x j i hji hin r = x ⟨i - j + r.1, by lia⟩ :=
  rfl

/-- The leading slice of nodes `(x_0, …, x_{j-1})` (1-indexed `(x_1, …, x_j)`). -/
def leadingNodes {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) : Fin j → α :=
  fun c ↦ x (initialColEmb j hjn c)

/-- Definitional unfolding of `leadingNodes`. -/
theorem leadingNodes_def {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) :
    leadingNodes x j hjn = fun c ↦ x ⟨c.1, by lia⟩ :=
  rfl

/-- Entry formula for `leadingNodes`. -/
@[simp, grind =]
theorem leadingNodes_apply {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n)
    (c : Fin j) :
    leadingNodes x j hjn c = x ⟨c.1, by lia⟩ :=
  rfl

/-- When `i = j`, `initialNodes` equals `leadingNodes`. -/
@[simp]
theorem initialNodes_self {n : ℕ} {α : Type*} (x : Fin n → α) (j : ℕ) (hjn : j ≤ n) :
    initialNodes x j j le_rfl hjn = leadingNodes x j hjn := by
  ext c
  simp

/-- Selecting all `n` leading nodes recovers the original tuple. -/
@[simp]
theorem leadingNodes_id {n : ℕ} {α : Type*} (x : Fin n → α) :
    leadingNodes x n le_rfl = x := by
  ext c
  simp

/-- Selecting all `n` initial nodes at `i = n` recovers the original tuple. -/
theorem initialNodes_id {n : ℕ} {α : Type*} (x : Fin n → α) :
    initialNodes x n n le_rfl le_rfl = x := by
  ext c
  simp

/-- `initialNodes` preserves strict monotonicity. -/
theorem strictMono_initialNodes {n : ℕ} {α : Type*} [Preorder α] {x : Fin n → α}
    (hx : StrictMono x) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    StrictMono (initialNodes x j i hji hin) :=
  hx.comp (initialRowEmb j i hji hin).strictMono

/-- `leadingNodes` preserves strict monotonicity. -/
theorem strictMono_leadingNodes {n : ℕ} {α : Type*} [Preorder α] {x : Fin n → α}
    (hx : StrictMono x) (j : ℕ) (hjn : j ≤ n) :
    StrictMono (leadingNodes x j hjn) :=
  hx.comp (initialColEmb j hjn).strictMono

/-- Set membership passes to `initialNodes`. -/
theorem initialNodes_mem {n : ℕ} {α : Type*} {I : Set α} {x : Fin n → α}
    (hx : ∀ k, x k ∈ I) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (r : Fin j) :
    initialNodes x j i hji hin r ∈ I :=
  hx _

/-- Set membership passes to `leadingNodes`. -/
theorem leadingNodes_mem {n : ℕ} {α : Type*} {I : Set α} {x : Fin n → α}
    (hx : ∀ k, x k ∈ I) (j : ℕ) (hjn : j ≤ n) (c : Fin j) :
    leadingNodes x j hjn c ∈ I :=
  hx _

/-- The **initial minor** `\det A[i - j + 1, …, i | 1, …, j]` (in 0-indexed coordinates, rows
`i - j, …, i - 1` and columns `0, …, j - 1`). -/
noncomputable def initialMinor {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : R :=
  (A.submatrix (initialRowEmb j i hji hin) (initialColEmb j (hji.trans hin))).det

/-- Definitional unfolding of `initialMinor`. -/
theorem initialMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialMinor A j i hji hin =
      (A.submatrix (initialRowEmb j i hji hin) (initialColEmb j (hji.trans hin))).det :=
  rfl

/-- The `0 × 0` initial minor is `1`. -/
@[simp]
theorem initialMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) :
    initialMinor A 0 i (Nat.zero_le i) hin = 1 := by
  simp [initialMinor_def]

/-- The full `n × n` initial minor is the determinant of `A`. -/
@[simp]
theorem initialMinor_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    initialMinor A n n le_rfl le_rfl = A.det := by
  rw [initialMinor_def]
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply]
  exact congrArg₂ A (Fin.ext (by simp)) (Fin.ext (by simp))

/-- An initial minor of a collocation matrix is the determinant of the restricted collocation
matrix on the leading functions and contiguous nodes. -/
theorem initialMinor_collocationMatrix {n : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialMinor (collocationMatrix f x) j i hji hin =
      (collocationMatrix (leadingNodes f j (hji.trans hin))
        (initialNodes x j i hji hin)).det := by
  rw [initialMinor_def]
  congr 1

/-- The **transpose initial minor** `\det A^T[i - j + 1, …, i | 1, …, j]`. -/
noncomputable def initialTransposeMinor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : R :=
  initialMinor Aᵀ j i hji hin

/-- Definitional unfolding of `initialTransposeMinor`. -/
theorem initialTransposeMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor A j i hji hin = initialMinor Aᵀ j i hji hin :=
  rfl

/-- Direct submatrix representation of `initialTransposeMinor`. -/
theorem initialTransposeMinor_eq_det_submatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor A j i hji hin =
      (A.submatrix (initialColEmb j (hji.trans hin)) (initialRowEmb j i hji hin)).det := by
  rw [initialTransposeMinor_def, initialMinor_def, ← Matrix.det_transpose,
    Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- The `0 × 0` transpose initial minor is `1`. -/
@[simp]
theorem initialTransposeMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) :
    initialTransposeMinor A 0 i (Nat.zero_le i) hin = 1 := by
  simp [initialTransposeMinor_def]

/-- The full `n × n` transpose initial minor is the determinant of `A`. -/
@[simp]
theorem initialTransposeMinor_self {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    initialTransposeMinor A n n le_rfl le_rfl = A.det := by
  rw [initialTransposeMinor_def, initialMinor_self, Matrix.det_transpose]

/-- A transpose initial minor of a collocation matrix is the determinant of the restricted
collocation matrix on the contiguous functions and leading nodes. -/
theorem initialTransposeMinor_collocationMatrix {n : ℕ} {α R : Type*} [CommRing R]
    (f : Fin n → α → R) (x : Fin n → α) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    initialTransposeMinor (collocationMatrix f x) j i hji hin =
      (collocationMatrix (initialNodes f j i hji hin)
        (leadingNodes x j (hji.trans hin))).det := by
  rw [initialTransposeMinor_eq_det_submatrix]
  congr 1

/-- All initial minors of a totally nonnegative matrix are nonnegative. -/
theorem initialMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 ≤ initialMinor A j i hji hin :=
  hA (initialRowEmb j i hji hin).strictMono (initialColEmb j (hji.trans hin)).strictMono

/-- All transpose initial minors of a totally nonnegative matrix are nonnegative. -/
theorem initialTransposeMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) : 0 ≤ initialTransposeMinor A j i hji hin :=
  initialMinor_nonneg hA.transpose j i hji hin
/-- The **infinite Wronskian matrix** `W_{f, a}` of a system `f : Fin n → ℝ → ℝ` at `a : ℝ`,
with `(k, m)` entry `iteratedDeriv k (f m) a`. -/
noncomputable def infiniteWronskianAt {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) :
    Matrix ℕ (Fin n) ℝ :=
  Matrix.of fun k m ↦ iteratedDeriv k (f m) a

/-- Definitional unfolding of `infiniteWronskianAt`. -/
theorem infiniteWronskianAt_def {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) :
    infiniteWronskianAt f a = Matrix.of fun k m ↦ iteratedDeriv k (f m) a :=
  rfl

/-- Entry formula for `infiniteWronskianAt`. -/
@[simp, grind =]
theorem infiniteWronskianAt_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k : ℕ) (m : Fin n) :
    infiniteWronskianAt f a k m = iteratedDeriv k (f m) a :=
  rfl

/-- The **infinite Wronskian matrix** `W_f := W_{f, 0}` at `0`. -/
noncomputable def infiniteWronskian {n : ℕ} (f : Fin n → ℝ → ℝ) : Matrix ℕ (Fin n) ℝ :=
  infiniteWronskianAt f 0

/-- Definitional unfolding of `infiniteWronskian`. -/
theorem infiniteWronskian_def {n : ℕ} (f : Fin n → ℝ → ℝ) :
    infiniteWronskian f = infiniteWronskianAt f 0 :=
  rfl

/-- Entry formula for `infiniteWronskian`. -/
@[simp, grind =]
theorem infiniteWronskian_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) (m : Fin n) :
    infiniteWronskian f k m = iteratedDeriv k (f m) 0 :=
  rfl

/-- Entry formula for the transpose of `infiniteWronskianAt`. -/
@[simp, grind =]
theorem infiniteWronskianAt_transpose_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (m : Fin n)
    (k : ℕ) :
    (infiniteWronskianAt f a)ᵀ m k = iteratedDeriv k (f m) a :=
  rfl

/-- Entrywise row-shift identity for the infinite Wronskian of the `k`-th derivative system. -/
theorem infiniteWronskianAt_iteratedDeriv_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k r : ℕ)
    (m : Fin n) :
    infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a r m =
      infiniteWronskianAt f a (r + k) m := by
  simp only [infiniteWronskianAt_apply, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

/-- Matrix row-shift identity for the infinite Wronskian of the `k`-th derivative system. -/
theorem infiniteWronskianAt_iteratedDeriv {n : ℕ} (f : Fin n → ℝ → ℝ) (a : ℝ) (k : ℕ) :
    infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a =
      (infiniteWronskianAt f a).submatrix (fun r ↦ r + k) id := by
  ext r m
  exact infiniteWronskianAt_iteratedDeriv_apply f a k r m

/-- Matrix row-shift identity for `infiniteWronskian` at `0`. -/
theorem infiniteWronskian_iteratedDeriv {n : ℕ} (f : Fin n → ℝ → ℝ) (k : ℕ) :
    infiniteWronskian (fun i ↦ iteratedDeriv k (f i)) =
      (infiniteWronskian f).submatrix (fun r ↦ r + k) id :=
  infiniteWronskianAt_iteratedDeriv f 0 k

/-- If `W_{f, a}` is totally nonnegative, then so is the Wronskian of every derivative system
`f_k = (f_1^{(k)}, …, f_n^{(k)})`. -/
theorem isTotallyNonnegRect_infiniteWronskianAt_iteratedDeriv {n : ℕ} {f : Fin n → ℝ → ℝ}
    {a : ℝ} (hf : (infiniteWronskianAt f a).IsTotallyNonnegRect) (k : ℕ) :
    (infiniteWronskianAt (fun i ↦ iteratedDeriv k (f i)) a).IsTotallyNonnegRect := by
  rw [infiniteWronskianAt_iteratedDeriv]
  exact hf.submatrix (fun r s hrs ↦ by lia) strictMono_id

/-- If `W_f` is totally nonnegative, then so is `W_{f_k}` for every `k : ℕ`. -/
theorem isTotallyNonnegRect_infiniteWronskian_iteratedDeriv {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : (infiniteWronskian f).IsTotallyNonnegRect) (k : ℕ) :
    (infiniteWronskian (fun i ↦ iteratedDeriv k (f i))).IsTotallyNonnegRect :=
  isTotallyNonnegRect_infiniteWronskianAt_iteratedDeriv hf k

end RealRooted.AnalyticBasis
