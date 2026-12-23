/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Border
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

/-!
# Positive diagonal tails of finite totally nonnegative matrices

This file extends a finite square matrix to natural-number indices by placing
a fixed scalar on the remaining diagonal and zero elsewhere.  Total
nonnegativity follows from finite isolated-last-coordinate extensions.
-/

@[expose] public section

namespace Matrix

open scoped BigOperators

/-- Extend a finite square matrix to natural-number indices with a constant
diagonal tail and zero cross terms. -/
def diagonalTail {R : Type*} [Zero R] {N : ℕ} (δ : R)
    (A : Matrix (Fin N) (Fin N) R) : Matrix ℕ ℕ R :=
  fun i j =>
    if hi : i < N then
      if hj : j < N then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then δ else 0

@[simp]
theorem diagonalTail_apply_of_lt {R : Type*} [Zero R] {N i j : ℕ}
    (δ : R) (A : Matrix (Fin N) (Fin N) R) (hi : i < N) (hj : j < N) :
    diagonalTail δ A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [diagonalTail, hi, hj]

@[simp]
theorem diagonalTail_apply_diagonal {R : Type*} [Zero R] {N i : ℕ}
    (δ : R) (A : Matrix (Fin N) (Fin N) R)
    (hdiag : ∀ k, A k k = δ) :
    diagonalTail δ A i i = δ := by
  by_cases hi : i < N
  · simpa [diagonalTail, hi] using hdiag ⟨i, hi⟩
  · simp [diagonalTail, hi]

/-- A diagonal-tail extension is lower triangular when its finite block is. -/
theorem diagonalTail_apply_eq_zero_of_lt
    {R : Type*} [Zero R] {N : ℕ} {δ : R}
    {A : Matrix (Fin N) (Fin N) R}
    (hA : ∀ i j, i < j → A i j = 0) :
    ∀ i j, i < j → diagonalTail δ A i j = 0 := by
  intro i j hij
  by_cases hi : i < N
  · by_cases hj : j < N
    · rw [diagonalTail_apply_of_lt δ A hi hj]
      exact hA ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)
    · simp [diagonalTail, hi, hj]
  · simp [diagonalTail, hi, Nat.ne_of_lt hij]

/-- Every finite principal truncation of a diagonal-tail extension is totally
nonnegative. -/
theorem IsTotallyNonneg.diagonalTail_fin
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {δ : R} {A : Matrix (Fin N) (Fin N) R}
    (hδ : 0 ≤ δ) (hA : A.IsTotallyNonneg) (M : ℕ) :
    ((diagonalTail δ A).submatrix (fun i : Fin M => i.val)
      (fun j : Fin M => j.val)).IsTotallyNonneg := by
  have hle : ∀ M, M ≤ N → ((diagonalTail δ A).submatrix (fun i : Fin M => i.val)
      (fun j : Fin M => j.val)).IsTotallyNonneg := fun M hMN => by
    have heq : (diagonalTail δ A).submatrix (fun i : Fin M => i.val) (fun j : Fin M => j.val) =
        A.submatrix (Fin.castLE hMN) (Fin.castLE hMN) := by
      ext i j
      simp only [Matrix.submatrix_apply, diagonalTail, dite_eq_left (i.isLt.trans_le hMN),
        dite_eq_left (j.isLt.trans_le hMN)]
      rfl
    rw [heq]
    exact hA.submatrix (Fin.strictMono_castLE hMN) (Fin.strictMono_castLE hMN)
  induction M with
  | zero => exact hle 0 (Nat.zero_le _)
  | succ M ih =>
    by_cases hMN : M + 1 ≤ N
    · exact hle _ hMN
    · have hMnot : ¬M < N := by lia
      apply IsTotallyNonneg.of_zero_last_border
      · intro j
        simp [diagonalTail, hMnot, Nat.ne_of_gt j.isLt]
      · intro i
        by_cases hiN : i.val < N
        · simp [diagonalTail, hiN, hMnot]
        · simp [diagonalTail, hiN, Nat.ne_of_lt i.isLt]
      · simpa [diagonalTail, hMnot] using hδ
      · exact ih

/-- A finite totally nonnegative matrix remains totally nonnegative after
adjoining a nonnegative constant diagonal tail. -/
theorem IsTotallyNonneg.diagonalTail
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {N : ℕ} {δ : R} {A : Matrix (Fin N) (Fin N) R}
    (hδ : 0 ≤ δ) (hA : A.IsTotallyNonneg) :
    (diagonalTail δ A).IsTotallyNonneg := by
  intro n rows cols hrows hcols
  obtain ⟨M, hM⟩ : ∃ M, ∀ i : Fin n, rows i + cols i < M := ⟨∑ k, (rows k + cols k) + 1, fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun k => rows k + cols k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  exact hA.diagonalTail_fin hδ M (rows := fun i => ⟨rows i, (Nat.le_add_right _ _).trans_lt (hM i)⟩)
    (cols := fun i => ⟨cols i, (Nat.le_add_left _ _).trans_lt (hM i)⟩) (fun i j hij => hrows hij)
    (fun i j hij => hcols hij)

end Matrix
