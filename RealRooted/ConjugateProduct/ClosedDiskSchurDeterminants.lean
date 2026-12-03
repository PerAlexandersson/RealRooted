/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskSchurKernel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Leading determinants under the Schur transform

The Schur-complement identity for the coefficient kernel yields the leading
minor recurrence needed in https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open Matrix
open scoped ComplexConjugate

/-- The determinant recurrence retains every power of the first pivot.
The formula also covers the empty transformed leading block. -/
theorem det_schurKernelMatrix_transform (a b : ℕ → ℂ) (k : ℕ)
    (hδ : conj (a 0) * a 0 - b 0 * conj (b 0) ≠ 0) :
    (conj (a 0) * a 0 - b 0 * conj (b 0)) *
        (schurKernelMatrix
          (fun j => conj (a 0) * a j - b 0 * conj (b j))
          (fun j => conj (a 0) * b (j + 1) - b 0 * conj (a (j + 1))) k).det =
      (conj (a 0) * a 0 - b 0 * conj (b 0)) ^ k *
        (schurKernelMatrix a b (k + 1)).det := by
  let δ := conj (a 0) * a 0 - b 0 * conj (b 0)
  let A : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ => δ
  let B : Matrix (Fin 1) (Fin k) ℂ := fun _ j => schurKernelEntry a b 0 (j.val + 1)
  let C : Matrix (Fin k) (Fin 1) ℂ := fun i _ => schurKernelEntry a b (i.val + 1) 0
  let D : Matrix (Fin k) (Fin k) ℂ :=
    fun i j => schurKernelEntry a b (i.val + 1) (j.val + 1)
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  have he0 (i : Fin 1) : e (.inl i) = 0 := by
    apply Fin.ext
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.fin_one_eq_zero, Fin.val_zero]
  have hes (j : Fin k) : e (.inr j) = j.succ := by
    apply Fin.ext
    simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, Fin.val_succ, Nat.add_comm]
  have hblock : (schurKernelMatrix a b (k + 1)).submatrix e e = fromBlocks A B C D := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · simp [Matrix.submatrix_apply, he0, schurKernelMatrix, A, δ, schurKernelEntry,
        Matrix.fromBlocks_apply₁₁,
        Fin.fin_one_eq_zero]
    · simp only [Matrix.submatrix_apply, he0, hes, schurKernelMatrix,
        Matrix.fromBlocks_apply₁₂, Fin.val_zero, Fin.val_succ]
      rfl
    · simp only [Matrix.submatrix_apply, hes, he0, schurKernelMatrix,
        Matrix.fromBlocks_apply₂₁, Fin.val_zero, Fin.val_succ]
      rfl
    · simp only [Matrix.submatrix_apply, hes, schurKernelMatrix,
        Matrix.fromBlocks_apply₂₂, Fin.val_succ]
      rfl
  have hAdet : A.det = δ := by simp only [A, det_diagonal, Fin.prod_univ_one]
  let : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.2 (by rw [hAdet]; exact hδ))
  have hAinv : ⅟A = diagonal (fun _ : Fin 1 => δ⁻¹) := by
    apply invOf_eq_right_inv
    simp only [A, diagonal_mul_diagonal, mul_inv_cancel₀ (show δ ≠ 0 from hδ), diagonal_one]
  have hSchur : schurKernelMatrix
        (fun j => conj (a 0) * a j - b 0 * conj (b j))
        (fun j => conj (a 0) * b (j + 1) - b 0 * conj (a (j + 1))) k =
      δ • (D - C * ⅟A * B) := by
    apply Matrix.ext
    intro i j
    change schurKernelEntry
        (fun j => conj (a 0) * a j - b 0 * conj (b j))
        (fun j => conj (a 0) * b (j + 1) - b 0 * conj (a (j + 1))) i.val j.val =
      δ * (schurKernelEntry a b (i.val + 1) (j.val + 1) - (C * ⅟A * B) i j)
    rw [schurKernelEntry_transform, hAinv]
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_diagonal]
    change δ * _ - _ = δ * (_ - _ * δ⁻¹ * _)
    dsimp only [C, B]
    rw [mul_sub]
    congr 1
    calc
      _ = (δ * δ⁻¹) * (schurKernelEntry a b (i.val + 1) 0 *
          schurKernelEntry a b 0 (j.val + 1)) := by
        rw [mul_inv_cancel₀ (show δ ≠ 0 from hδ), one_mul]
      _ = _ := by ring
  have hdet : (schurKernelMatrix a b (k + 1)).det = δ * (D - C * ⅟A * B).det := by
    rw [← det_submatrix_equiv_self e, hblock, det_fromBlocks₁₁, hAdet]
  rw [hSchur, det_smul, Fintype.card_fin, hdet]
  ring

end Polynomial
