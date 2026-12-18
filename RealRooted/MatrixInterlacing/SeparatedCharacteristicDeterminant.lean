module

public import RealRooted.MatrixInterlacing.SeparatedCharacteristic
import RealRooted.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RealRooted.Mathlib.LinearAlgebra.Matrix.RankOneUpdate

/-!
# Characteristic polynomial of separated-characteristic matrices

This module computes the characteristic polynomial of the matrix associated
with `∏ i, (S - a i) P = X * ∏ j, (S - b j) P`.
-/

@[expose] public section

open Polynomial
open scoped Matrix

noncomputable section

namespace RealRooted

private def separatedCharacteristicCofactorTail {R : Type*} [CommRing R]
    {q m : ℕ} (c : Fin m → R) (j : Fin (m + q + 1)) : R :=
  if hj : q + 1 ≤ j then c ⟨j - (q + 1), by have := j.isLt; lia⟩ else 0

private def separatedCharacteristicCofactorMatrix {R : Type*} [CommRing R]
    (q m : ℕ) (d : Fin (m + q + 1) → R) (c : Fin m → R) :
    Matrix (Fin (m + q + 1)) (Fin (m + q + 1)) R := fun i j ↦
  if (j : ℕ) = 0 then
    if q ≤ i then 1 else 0
  else if (i : ℕ) < q then
    if i = j then d i else if (j : ℕ) = i + 1 then -1 else 0
  else if i = j then d i
  else if i < j then d j - separatedCharacteristicCofactorTail c j
  else 0

private theorem det_separatedCharacteristicCofactorMatrix_zero
    {R : Type*} [CommRing R] (m : ℕ)
    (d : Fin (m + 0 + 1) → R) (c : Fin m → R) :
    (separatedCharacteristicCofactorMatrix 0 m d c).det = ∏ j, c j := by
  rw [Matrix.det_eq_det_adjacentRowDiff_of_firstColumn_eq_one]
  · rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_congr rfl
      intro j _
      have hcast : j.castSucc ≠ j.succ := by
        intro heq
        have := congrArg Fin.val heq
        simp at this
      simp [separatedCharacteristicCofactorMatrix,
        separatedCharacteristicCofactorTail, hcast]
    · intro i j hij
      have hij' : i < j := hij
      have hcast : i.castSucc ≠ j.succ := by
        intro heq
        have := congrArg Fin.val heq
        simp at this
        lia
      simp [separatedCharacteristicCofactorMatrix,
        separatedCharacteristicCofactorTail, hij', hij'.ne, hij'.le, hcast]
  · intro i
    simp [separatedCharacteristicCofactorMatrix]

private theorem det_separatedCharacteristicCofactorMatrix
    {R : Type*} [CommRing R] (q m : ℕ)
    (d : Fin (m + q + 1) → R) (c : Fin m → R) :
    (separatedCharacteristicCofactorMatrix q m d c).det = ∏ j, c j := by
  induction q with
  | zero => exact det_separatedCharacteristicCofactorMatrix_zero m d c
  | succ q ih =>
      let A := separatedCharacteristicCofactorMatrix (q + 1) m d c
      let one : Fin (m + (q + 1) + 1) := ⟨1, by lia⟩
      let d' : Fin (m + q + 1) → R := fun i ↦ d i.succ
      have hminor : A.submatrix Fin.succ one.succAbove =
          separatedCharacteristicCofactorMatrix q m d' c := by
        ext i j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp [A, one, separatedCharacteristicCofactorMatrix]
        · simp [A, one, d', separatedCharacteristicCofactorMatrix,
            separatedCharacteristicCofactorTail]
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single one]
      · rw [hminor, ih d']
        simp [one, separatedCharacteristicCofactorMatrix]
      · intro j _ hj
        have hjval : (j : ℕ) ≠ 1 := by exact fun heq => hj (Fin.ext heq)
        by_cases hj0 : j = 0
        · simp [hj0, separatedCharacteristicCofactorMatrix]
        · have h0j : (0 : Fin (m + (q + 1) + 1)) ≠ j := Ne.symm hj0
          simp [hj0, h0j, hjval, separatedCharacteristicCofactorMatrix]
      · simp

private def separatedCharacteristicUpperFinMatrix {h m : ℕ}
    (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (h + m)) (Fin (h + m)) ℝ[X] := fun i j ↦
  if _hi : (i : ℕ) + 1 < h then
    (if j = i then C (a i) else 0) +
      if (j : ℕ) = i + 1 then 1 else 0
  else
    (if j = i then C (a i) else 0) +
      if i < j then C (a j - separatedCharacteristicTailCoeff b j) else 0

private theorem separatedCharacteristicUpperFinMatrix_isUpperTriangular
    {h m : ℕ} (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    (separatedCharacteristicUpperFinMatrix a b).IsUpperTriangular := by
  intro i j hji
  have hji' : j < i := hji
  by_cases hi : (i : ℕ) + 1 < h
  · have hsucc : ¬(j : ℕ) = i + 1 := by lia
    simp [separatedCharacteristicUpperFinMatrix, hi, hji'.ne,
      hsucc]
  · simp [separatedCharacteristicUpperFinMatrix, hi, hji'.ne,
      hji'.not_gt]

private theorem separatedCharacteristicUpperFinMatrix_charpoly
    {h m : ℕ} (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    (separatedCharacteristicUpperFinMatrix a b).charpoly =
      ∏ i, (X - C (C (a i))) := by
  rw [Matrix.charpoly_of_isUpperTriangular _
    (separatedCharacteristicUpperFinMatrix_isUpperTriangular a b)]
  apply Finset.prod_congr rfl
  intro i _
  simp [separatedCharacteristicUpperFinMatrix]

private def separatedCharacteristicTailIndicator {h m : ℕ} :
    Fin (h + m) → ℝ[X] := fun i ↦ if (i : ℕ) + 1 < h then 0 else 1

private def separatedCharacteristicXColumn {h m : ℕ} :
    Fin (h + m) → ℝ[X] := fun j ↦ if (j : ℕ) = 0 then X else 0

private theorem separatedCharacteristicFinMatrix_eq_upper_add_vecMulVec
    {h m : ℕ} (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    separatedCharacteristicFinMatrix a b =
      separatedCharacteristicUpperFinMatrix a b +
        Matrix.vecMulVec separatedCharacteristicTailIndicator
          separatedCharacteristicXColumn := by
  apply Matrix.ext
  intro i j
  by_cases hi : (i : ℕ) + 1 < h
  · simp [separatedCharacteristicFinMatrix, separatedCharacteristicUpperFinMatrix,
      separatedCharacteristicTailIndicator, separatedCharacteristicXColumn,
      Matrix.vecMulVec_apply, hi]
  · simp [separatedCharacteristicFinMatrix, separatedCharacteristicUpperFinMatrix,
      separatedCharacteristicTailIndicator, separatedCharacteristicXColumn,
      Matrix.vecMulVec_apply, hi]
    ring

private theorem separatedCharacteristicUpperFinMatrix_cramer_zero
    {h m : ℕ} (hh : 0 < h)
    (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    Matrix.cramer (separatedCharacteristicUpperFinMatrix a b).charmatrix
        (C ∘ separatedCharacteristicTailIndicator) ⟨0, by lia⟩ =
      ∏ j, (X - C (C (b j))) := by
  have hcard : h + m = m + (h - 1) + 1 := by lia
  let e : Fin (h + m) ≃ Fin (m + (h - 1) + 1) := finCongr hcard
  rw [Matrix.cramer_apply, ← Matrix.det_reindex_self e,
    ← det_separatedCharacteristicCofactorMatrix (h - 1) m (fun i ↦ X - C (C (a (e.symm i))))
      (fun j ↦ X - C (C (b j)))]
  congr 1
  refine Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_
  simp only [Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateCol_apply, Fin.ext_iff, Function.comp_apply,
    separatedCharacteristicTailIndicator, MonoidWithZeroHom.map_ite_zero_one,
    Matrix.charmatrix_apply, Matrix.diagonal, Matrix.of_apply,
    separatedCharacteristicUpperFinMatrix, Fin.lt_def, separatedCharacteristicTailCoeff, map_sub,
    dite_eq_ite, separatedCharacteristicCofactorMatrix, tsub_le_iff_right,
    separatedCharacteristicCofactorTail, Order.add_one_le_iff, e]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · split_ifs <;> lia
  rcases lt_trichotomy i j with hij | rfl | hij
  · by_cases hih : i + 1 < h
    · by_cases hs : j = i + 1 <;>
        simp [hj0.ne', hih, show i < h - 1 by lia, hij.ne, hij.ne', hs]
    · simp [hj0.ne', hih, hij, hij.ne, hij.ne', show h ≤ j by lia, show h - 1 < j by lia,
        show ¬i < h - 1 by lia, Nat.sub_add_cancel hh]
  · simp [hj0.ne']
  · by_cases hih : i + 1 < h <;>
      simp [hj0.ne', hih, hij.ne, hij.ne', hij.not_gt, show j ≠ i + 1 by lia]

/-- The characteristic polynomial of a separated-characteristic matrix is the
left characteristic product minus `X` times the right characteristic product. -/
theorem separatedCharacteristicFinMatrix_charpoly {h m : ℕ} (hh : 0 < h)
    (a : Fin (h + m) → ℝ) (b : Fin m → ℝ) :
    (separatedCharacteristicFinMatrix a b).charpoly =
      ∏ i, (X - C (C (a i))) -
        C (X : ℝ[X]) * ∏ j, (X - C (C (b j))) := by
  rw [separatedCharacteristicFinMatrix_eq_upper_add_vecMulVec,
    Matrix.charpoly_add_vecMulVec, separatedCharacteristicUpperFinMatrix_charpoly,
    ← Matrix.cramer_eq_adjugate_mulVec]
  unfold dotProduct
  rw [Finset.sum_eq_single (⟨0, by lia⟩ : Fin (h + m))]
  · simp [separatedCharacteristicXColumn,
      separatedCharacteristicUpperFinMatrix_cramer_zero hh a b]
  · intro j _ hj
    have hj0 : (j : ℕ) ≠ 0 := by
      intro hval
      apply hj
      apply Fin.ext
      exact hval
    simp [separatedCharacteristicXColumn, hj0]
  · simp

end RealRooted
