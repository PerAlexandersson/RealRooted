/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Admissible lower-triangular minors

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `PaperLib/Analysis/TotalPositivity/LowerTriangularFekete.lean`.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section AdmissibleAndZero

/-- A pair of `k`-tuples of row and column indices `(rows, cols)` is **admissible** (for a
lower-triangular matrix) if `cols a ≤ rows a` for every `a : Fin k`. -/
def IsAdmissibleMinor {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) : Prop :=
  ∀ a : Fin k, cols a ≤ rows a

/-- All admissible increasing minors of size at most `r` have positive determinant. -/
def HasPosAdmissibleMinors {ι R : Type*} [Preorder ι] [CommRing R] [LT R]
    (r : ℕ) (A : Matrix ι ι R) : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ r → ∀ ⦃rows cols : Fin k → ι⦄,
    StrictMono rows → StrictMono cols → IsAdmissibleMinor rows cols →
      0 < (A.submatrix rows cols).det

/-- Definitional characterization of `Matrix.IsAdmissibleMinor`. -/
theorem isAdmissibleMinor_def {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) :
    IsAdmissibleMinor rows cols ↔ ∀ a : Fin k, cols a ≤ rows a := Iff.rfl

/-- Characterization of `Matrix.IsAdmissibleMinor`. -/
@[simp, grind =]
theorem isAdmissibleMinor_iff {ι : Type*} [LE ι] {k : ℕ} (rows cols : Fin k → ι) :
    IsAdmissibleMinor rows cols ↔ ∀ a : Fin k, cols a ≤ rows a := Iff.rfl

/-- In a lower-triangular matrix `M`, any minor with strictly increasing row and column indices
satisfying `rows a < cols a` for some index `a` vanishes identically. -/
theorem IsLowerTriangular.det_submatrix_eq_zero_of_lt {ι R : Type*} [LinearOrder ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {k : ℕ} {rows cols : Fin k → ι}
    (hrows : StrictMono rows) (hcols : StrictMono cols) {a : Fin k} (ha : rows a < cols a) :
    (M.submatrix rows cols).det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i : Fin k, a ≤ i ∧ σ i ≤ a := by
    by_contra hno
    push Not at hno
    have hsub : Finset.image σ (Finset.Ici a) ⊆ Finset.Ioi a := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_Ioi.mpr (hno i (Finset.mem_Ici.mp hi))
    have hle : (Finset.Ici a).card ≤ (Finset.Ioi a).card := by
      simpa [Finset.card_image_of_injective _ σ.injective] using Finset.card_le_card hsub
    have hlt : (Finset.Ioi a).card < (Finset.Ici a).card :=
      Finset.card_lt_card ⟨fun x hx ↦ Finset.mem_Ici.mpr (le_of_lt (Finset.mem_Ioi.mp hx)),
        fun h ↦ lt_irrefl a (Finset.mem_Ioi.mp (h (Finset.mem_Ici.mpr le_rfl)))⟩
    exact not_lt_of_ge hle hlt
  obtain ⟨i, hai, hσa⟩ := hex
  have hlt : rows (σ i) < cols i :=
    lt_of_le_of_lt (hrows.monotone hσa) (lt_of_lt_of_le ha (hcols.monotone hai))
  have hzero : (M.submatrix rows cols) (σ i) i = 0 := hM hlt
  have hprod : (∏ j : Fin k, (M.submatrix rows cols) (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero
  rw [hprod, smul_zero]

/-- In a lower-triangular matrix `M`, every non-admissible minor with strictly increasing row and
column indices vanishes. -/
theorem IsLowerTriangular.det_submatrix_eq_zero_of_not_admissible {ι R : Type*}
    [LinearOrder ι] [CommRing R] {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {k : ℕ}
    {rows cols : Fin k → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hnot : ¬ IsAdmissibleMinor rows cols) :
    (M.submatrix rows cols).det = 0 := by
  rw [isAdmissibleMinor_iff] at hnot
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  exact hM.det_submatrix_eq_zero_of_lt hrows hcols ha

end AdmissibleAndZero

/-! ### 2. Zero-cut block factorization for lower-triangular minors -/

section ZeroCutFactorization

/-- If every row index in the first `a` rows is strictly smaller than every column index in the
last `b` columns, then the `(a + b) × (a + b)` minor of a lower-triangular matrix factors as the
product of the leading `a × a` and trailing `b × b` diagonal block minors. -/
theorem IsLowerTriangular.det_submatrix_eq_mul_of_cut {ι R : Type*} [LT ι] [CommRing R]
    {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {a b : ℕ} {rows cols : Fin (a + b) → ι}
    (hcut : ∀ (i : Fin a) (j : Fin b), rows (Fin.castAdd b i) < cols (Fin.natAdd a j)) :
    (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ Fin.castAdd b) (cols ∘ Fin.castAdd b)).det *
        (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.natAdd a)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv (M.submatrix rows cols)]
  have hblock :
      (M.submatrix rows cols).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks
          (M.submatrix (rows ∘ Fin.castAdd b) (cols ∘ Fin.castAdd b)) 0
          (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.castAdd b))
          (M.submatrix (rows ∘ Fin.natAdd a) (cols ∘ Fin.natAdd a)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [finSumFinEquiv_apply_left]
      | inr j =>
        simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          fromBlocks_apply₁₂]
        exact hM (hcut i j)
    | inr i =>
      cases y with
      | inl j => simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr j => simp [finSumFinEquiv_apply_right]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂]

/-- Sharp single-inequality zero-cut factorization: for strictly increasing row and column
indices, a single strict inequality `rows l < cols (l + 1)` splits the minor into the product
of the leading `(l + 1) × (l + 1)` minor and the trailing `(m + 1) × (m + 1)` minor. -/
theorem IsLowerTriangular.det_submatrix_eq_mul_of_lt_succ {ι R : Type*} [LinearOrder ι]
    [CommRing R] {M : Matrix ι ι R} (hM : M.IsLowerTriangular) {l m : ℕ}
    {rows cols : Fin ((l + 1) + (m + 1)) → ι} (hrows : StrictMono rows) (hcols : StrictMono cols)
    (hcut : rows ⟨l, by lia⟩ < cols ⟨l + 1, by lia⟩) :
    (M.submatrix rows cols).det =
      (M.submatrix (rows ∘ Fin.castAdd (m + 1)) (cols ∘ Fin.castAdd (m + 1))).det *
        (M.submatrix (rows ∘ Fin.natAdd (l + 1)) (cols ∘ Fin.natAdd (l + 1))).det := by
  refine hM.det_submatrix_eq_mul_of_cut fun i j ↦ ?_
  have hi : Fin.castAdd (m + 1) i ≤ (⟨l, by lia⟩ : Fin ((l + 1) + (m + 1))) := by
    change i.1 ≤ l; lia
  have hj : (⟨l + 1, by lia⟩ : Fin ((l + 1) + (m + 1))) ≤ Fin.natAdd (l + 1) j := by
    change l + 1 ≤ l + 1 + j.1; lia
  exact lt_of_le_of_lt (hrows.monotone hi) (lt_of_lt_of_le hcut (hcols.monotone hj))

end ZeroCutFactorization


end Matrix
