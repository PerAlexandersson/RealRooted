/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.Mathlib.Algebra.Polynomial.RootDeletion
public import RealRooted.AissenSchoenbergWhitneyBase
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.CauchyBinet
import RealRooted.Schur.ElementaryPositivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Coefficient minors and multiplication

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Reference: Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224.
Source: `Papers/arxiv_2608_29224/Defs.lean`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial
open Polynomial

namespace RealRooted.Mao

/-- Upper Toeplitz notation for coefficient multiplication, using the existing lower kernel. -/
noncomputable abbrev upperToeplitz (a : ℕ → ℝ) : Matrix ℕ ℕ ℝ := (toeplitz a).transpose

/-- Evaluation of the transpose of the existing Toeplitz matrix. -/
lemma upperToeplitz_apply (a : ℕ → ℝ) (i j : ℕ) :
    upperToeplitz a i j = if i ≤ j then a (j - i) else 0 := rfl

/-- Evaluation in the support of the upper Toeplitz matrix. -/
lemma upperToeplitz_apply_of_le (a : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    upperToeplitz a i j = a (j - i) := ite_eq_left h

/-- Finite upper Toeplitz matrix, as a submatrix of the existing kernel. -/
noncomputable abbrev finUpperToeplitz (N : ℕ) (a : ℕ → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := (upperToeplitz a).submatrix Fin.val Fin.val

/-- Entry formula for the finite upper Toeplitz kernel. -/
lemma finUpperToeplitz_apply (N : ℕ) (a : ℕ → ℝ) (i j : Fin N) :
    finUpperToeplitz N a i j = if i ≤ j then a (j.1 - i.1) else 0 := rfl

/-- The existing Cauchy--Binet formula indexed by increasing intermediate tuples. -/
private lemma det_submatrix_mul_eq_sum {m n p r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (row : Fin r → Fin m) (col : Fin r → Fin p) :
    ((A * B).submatrix row col).det =
      ∑ e : Fin r ↪o Fin n, (A.submatrix row e).det * (B.submatrix e col).det := by
  rw [Matrix.det_submatrix_mul_eq_sum_powersetCard]
  exact Fintype.sum_equiv Set.powersetCard.ofFinEmbEquiv.symm _ _ (fun _ ↦ rfl)

section CoeffMinor

/-- The `s × ℕ` coefficient matrix of a finite sequence of real polynomials `F : Fin s → ℝ[X]`,
with `(i, j)`-entry `(F i).coeff j`. -/
noncomputable def coeffMatrix {s : ℕ} (F : Fin s → ℝ[X]) : Matrix (Fin s) ℕ ℝ :=
  Matrix.of fun i j ↦ (F i).coeff j

/-- Definitional equation for `coeffMatrix`. -/
theorem coeffMatrix_def {s : ℕ} (F : Fin s → ℝ[X]) :
    coeffMatrix F = Matrix.of fun i j ↦ (F i).coeff j := by
  rw [coeffMatrix]

/-- Entrywise evaluation of `coeffMatrix`. -/
@[simp, grind =]
theorem coeffMatrix_apply {s : ℕ} (F : Fin s → ℝ[X]) (i : Fin s) (j : ℕ) :
    coeffMatrix F i j = (F i).coeff j := by
  rw [coeffMatrix_def, Matrix.of_apply]

/-- The `s × s` coefficient minor `D_K(F)` extracted from `coeffMatrix F` on columns `K`. -/
noncomputable def coeffMinor {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) : ℝ :=
  ((coeffMatrix F).submatrix id K).det

/-- Definitional equation for `coeffMinor`. -/
theorem coeffMinor_def {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor F K = ((coeffMatrix F).submatrix id K).det := by
  rw [coeffMinor]

/-- Explicit determinant formula for `coeffMinor`. -/
theorem coeffMinor_eq_det {s : ℕ} (F : Fin s → ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor F K = (Matrix.of fun i j : Fin s ↦ (F i).coeff (K j)).det := by
  rw [coeffMinor_def]
  congr 1

/-- Vanishing of a `3 × 3` coefficient minor with a zero second row. -/
theorem coeffMinor_three_zero_snd (f h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, 0, h] K = 0 := by
  rw [coeffMinor_eq_det, Matrix.det_fin_three]
  simp

/-- Vanishing of a `3 × 3` coefficient minor with a zero third row. -/
theorem coeffMinor_three_zero_thd (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, 0] K = 0 := by
  rw [coeffMinor_eq_det, Matrix.det_fin_three]
  simp

/-- Additivity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_add_snd (f g₁ g₂ h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g₁ + g₂, h] K = coeffMinor ![f, g₁, h] K + coeffMinor ![f, g₂, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Additivity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_add_thd (f g h₁ h₂ : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h₁ + h₂] K = coeffMinor ![f, g, h₁] K + coeffMinor ![f, g, h₂] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Scalar homogeneity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_C_mul_snd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, Polynomial.C c * g, h] K = c * coeffMinor ![f, g, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Scalar homogeneity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_C_mul_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, Polynomial.C c * h] K = c * coeffMinor ![f, g, h] K := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Finite-sum linearity of `coeffMinor` in the second row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_sum_snd {ι : Type*} (s : Finset ι)
    (f : ℝ[X]) (g : ι → ℝ[X]) (h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, ∑ a ∈ s, g a, h] K = ∑ a ∈ s, coeffMinor ![f, g a, h] K := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeffMinor_three_zero_snd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffMinor_three_add_snd, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `coeffMinor` in the third row of a `3`-tuple of polynomials. -/
theorem coeffMinor_three_sum_thd {ι : Type*} (s : Finset ι)
    (f g : ℝ[X]) (h : ι → ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, ∑ a ∈ s, h a] K = ∑ a ∈ s, coeffMinor ![f, g, h a] K := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeffMinor_three_zero_thd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeffMinor_three_add_thd, ih, Finset.sum_insert ha]

/-- A `3 × 3` coefficient minor with equal first and second rows vanishes. -/
theorem coeffMinor_three_self_snd_eq_zero (f h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, f, h] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- A `3 × 3` coefficient minor with equal first and third rows vanishes. -/
theorem coeffMinor_three_self_thd_eq_zero (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, f] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- A `3 × 3` coefficient minor with equal second and third rows vanishes. -/
theorem coeffMinor_three_snd_eq_thd_eq_zero (f g : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, g] K = 0 := by
  simp [coeffMinor_eq_det, Matrix.det_fin_three]
  ring

/-- Adding a scalar multiple of the first row to the second row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_fst_to_snd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g + Polynomial.C c * f, h] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_snd, coeffMinor_three_C_mul_snd, coeffMinor_three_self_snd_eq_zero,
    mul_zero, add_zero]

/-- Adding a scalar multiple of the first row to the third row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_fst_to_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h + Polynomial.C c * f] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd, coeffMinor_three_self_thd_eq_zero,
    mul_zero, add_zero]

/-- Adding a scalar multiple of the second row to the third row leaves a `3 × 3` minor unchanged. -/
theorem coeffMinor_three_add_smul_snd_to_thd (c : ℝ) (f g h : ℝ[X]) (K : Fin 3 → ℕ) :
    coeffMinor ![f, g, h + Polynomial.C c * g] K = coeffMinor ![f, g, h] K := by
  rw [coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd, coeffMinor_three_snd_eq_thd_eq_zero,
    mul_zero, add_zero]

/-- If every polynomial in `F` has vanishing coefficients from degree `N` onward and some column
index `K j` satisfies `N ≤ K j`, then `coeffMinor F K = 0`. -/
theorem coeffMinor_eq_zero_of_degree_lt {s N : ℕ} {F : Fin s → ℝ[X]}
    (hdeg : ∀ i : Fin s, ∀ j : ℕ, N ≤ j → (F i).coeff j = 0)
    {K : Fin s → ℕ} {j : Fin s} (hj : N ≤ K j) :
    coeffMinor F K = 0 := by
  rw [coeffMinor_def]
  exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ hdeg i (K j) hj

end CoeffMinor

section ToeplitzCauchyBinet

/-- **Lemma 3.3** (entrywise Toeplitz multiplication `F_g = F * T_g`): the `j`-th coefficient of
`F i * g` equals the dot product of row `i` of `coeffMatrix F` with column `j` of the upper
Toeplitz matrix `upperToeplitz g.coeff`. -/
theorem coeffMatrix_mul_apply {s : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X]) (i : Fin s) (j : ℕ) :
    coeffMatrix (fun a ↦ F a * g) i j =
      ∑ l ∈ Finset.range (j + 1), coeffMatrix F i l * upperToeplitz g.coeff l j := by
  rw [coeffMatrix_apply, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ (F i).coeff x * g.coeff y) j]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  rw [coeffMatrix_apply, upperToeplitz_apply_of_le g.coeff hle]

/-- Finite-truncation matrix product form of Lemma 3.3:
`F_g|_{[0, N)} = F|_{[0, N)} * finSeqToeplitz N g.coeff`. -/
theorem coeffMatrix_mul_fin {s N : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X]) :
    (coeffMatrix (fun a ↦ F a * g)).submatrix id (Fin.val : Fin N → ℕ) =
      (coeffMatrix F).submatrix id (Fin.val : Fin N → ℕ) *
        finUpperToeplitz N g.coeff := by
  ext i j
  change coeffMatrix (fun a ↦ F a * g) i j.1 =
    ∑ l : Fin N, coeffMatrix F i l.1 * (if l ≤ j then g.coeff (j.1 - l.1) else 0)
  rw [coeffMatrix_mul_apply]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun l : Fin N ↦ l ≤ j)]
  have hzero :
      ∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ ¬ l ≤ j),
        coeffMatrix F i l.1 * (if l ≤ j then g.coeff (j.1 - l.1) else 0) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by
      have hnot : ¬ l ≤ j := (Finset.mem_filter.mp hl).2
      simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun l _ ↦ l.1) ?_ ?_ ?_ ?_
  · intro l hl
    have hle : l.1 ≤ j.1 := (Finset.mem_filter.mp hl).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  · intro l₁ _ l₂ _ heq
    exact Fin.ext heq
  · intro l hl
    have hle : l ≤ j.1 := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    refine ⟨⟨l, lt_of_le_of_lt hle j.2⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  · intro l hl
    have hle : l ≤ j := (Finset.mem_filter.mp hl).2
    have hle' : l.1 ≤ j.1 := hle
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), upperToeplitz_apply_of_le g.coeff hle']

/-- **Lemma 3.3** (Cauchy–Binet minor expansion): for any truncation threshold `M` exceeding all
column indices `K j`, multiplying every polynomial row by `g` expands `coeffMinor` over order
embeddings `L : Fin s ↪o Fin M`. -/
theorem coeffMinor_mul_eq_sum {s M : ℕ} (F : Fin s → ℝ[X]) (g : ℝ[X])
    (K : Fin s → ℕ) (hK : ∀ j : Fin s, K j < M) :
    coeffMinor (fun i ↦ F i * g) K =
      ∑ L : Fin s ↪o Fin M,
        coeffMinor F (fun a ↦ (L a).1) *
          ((upperToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det := by
  let K' : Fin s → Fin M := fun j ↦ ⟨K j, hK j⟩
  have hsub : (coeffMatrix (fun i ↦ F i * g)).submatrix id K =
      ((coeffMatrix (fun i ↦ F i * g)).submatrix id (Fin.val : Fin M → ℕ)).submatrix id K' := by
    ext i j; rfl
  rw [coeffMinor_def, hsub, coeffMatrix_mul_fin, det_submatrix_mul_eq_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [coeffMinor_def]
  congr 1

/-- Bounded-degree specialization of Lemma 3.3: if every polynomial in `F` has vanishing
coefficients from degree `D` onward, then the Cauchy–Binet expansion restricts to order embeddings
`L : Fin s ↪o Fin D` for any column index tuple `K : Fin s → ℕ`. -/
theorem coeffMinor_mul_eq_sum_fin {s D : ℕ} {F : Fin s → ℝ[X]}
    (hdeg : ∀ i : Fin s, ∀ j : ℕ, D ≤ j → (F i).coeff j = 0)
    (g : ℝ[X]) (K : Fin s → ℕ) :
    coeffMinor (fun i ↦ F i * g) K =
      ∑ L : Fin s ↪o Fin D,
        coeffMinor F (fun a ↦ (L a).1) *
          ((upperToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det := by
  classical
  let M : ℕ := max D (Finset.univ.sup K + 1)
  have hDM : D ≤ M := le_max_left _ _
  have hK : ∀ j : Fin s, K j < M := fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := K) (Finset.mem_univ j)))
      (le_max_right _ _)
  rw [coeffMinor_mul_eq_sum F g K hK]
  let incl : Fin D ↪o Fin M := Fin.castLEOrderEmb hDM
  let emb : (Fin s ↪o Fin D) → (Fin s ↪o Fin M) := fun L ↦ L.trans incl
  have hemb_inj : Function.Injective emb := by
    intro L₁ L₂ h
    ext a
    have ha := congrArg (fun e : Fin s ↪o Fin M ↦ (e a).1) h
    simpa [emb, incl] using ha
  have hzero : ∀ L : Fin s ↪o Fin M, L ∉ Finset.univ.image emb →
      coeffMinor F (fun a ↦ (L a).1) *
        ((upperToeplitz g.coeff).submatrix (fun a ↦ (L a).1) K).det = 0 := by
    intro L hL
    have hex : ∃ a : Fin s, D ≤ (L a).1 := by
      by_contra hno
      push Not at hno
      let L' : Fin s ↪o Fin D :=
        ⟨⟨fun a ↦ ⟨(L a).1, hno a⟩,
          fun a b hab ↦ L.injective (Fin.ext (congrArg (Fin.val (n := D)) hab))⟩,
          fun {a b} ↦ L.map_rel_iff⟩
      apply hL
      refine Finset.mem_image.mpr ⟨L', Finset.mem_univ L', ?_⟩
      ext a
      rfl
    obtain ⟨a, ha⟩ := hex
    rw [coeffMinor_eq_zero_of_degree_lt hdeg ha, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun L _ hL ↦ hzero L hL),
    Finset.sum_image (fun L₁ _ L₂ _ h ↦ hemb_inj h)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rfl

end ToeplitzCauchyBinet
/-- Positive root parameters give nonnegative upper Toeplitz minors. -/
theorem rootDeletionPoly_upperToeplitz_minor_nonneg {n s : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (I : Finset (Fin n)) (rows cols : Fin s → ℕ)
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 ≤ ((upperToeplitz (rootDeletionPoly r I).coeff).submatrix rows cols).det := by
  have hpf := Schur.elementaryPolynomial_isPFPolynomial Iᶜ r (fun i _ ↦ (hr i).le)
  exact hpf.to_sequence.transpose hrows hcols

/-- Strict positivity in the alphabet-size band, from the existing Toeplitz API. -/
theorem det_upperToeplitz_rect_three_pos {n : ℕ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) {k : ℕ} (hk : k ≤ n) :
    0 < ((upperToeplitz (∏ i : Fin n, (1 + C (r i) * X)).coeff).submatrix
      ![0, 1, 2] ![k, k + 1, k + 2]).det := by
  rw [← Matrix.det_transpose]
  exact Schur.det_toeplitz_elementary_pos Finset.univ r (fun i _ ↦ hr i)
    ![k, k + 1, k + 2] ![0, 1, 2]
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
    (by intro i; fin_cases i <;> simp)
    (by
      intro i
      have hrow : (![k, k + 1, k + 2] : Fin 3 → ℕ) i = k + i.1 := by
        fin_cases i <;> rfl
      have hcol : (![0, 1, 2] : Fin 3 → ℕ) i = i.1 := by fin_cases i <;> rfl
      rw [hrow, hcol, Finset.card_univ, Fintype.card_fin]
      lia)

end RealRooted.Mao
