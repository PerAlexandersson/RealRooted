/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Sylvester's criterion for complex Hermitian matrices

Positive leading determinants characterize positive definiteness. We use
the Schur complement of the final one-dimensional block, so singular
matrices are excluded only by the specified leading determinants.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

open Matrix
open scoped ComplexOrder

namespace Matrix

/-- A Hermitian matrix is positive definite if all its nonempty leading
principal determinants are positive. Indices start at zero. -/
theorem IsHermitian.posDef_of_leading_det_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian)
    (hdet : ∀ k (hk : k ≤ n), k ≠ 0 →
      0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) : M.PosDef := by
  classical
  induction n with
  | zero => exact PosDef.of_isEmpty M
  | succ n ih =>
    let A := M.submatrix Fin.castSucc Fin.castSucc
    have hA : A.PosDef := by
      apply ih (hM.submatrix Fin.castSucc)
      intro k hk hk0
      have he : A.submatrix (Fin.castLE hk) (Fin.castLE hk) =
          M.submatrix (Fin.castLE (hk.trans (Nat.le_succ n)))
            (Fin.castLE (hk.trans (Nat.le_succ n))) := by
        ext i j
        rfl
      rw [he]
      exact hdet k _ hk0
    let B : Matrix (Fin n) (Fin 1) ℂ := fun i _ => M i.castSucc (Fin.last n)
    let D : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => M (Fin.last n) (Fin.last n)
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    have hel (i : Fin n) : e (.inl i) = i.castSucc := rfl
    have her (i : Fin 1) : e (.inr i) = Fin.last n := by
      apply Fin.ext
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.fin_one_eq_zero,
        Fin.val_zero, add_zero, Fin.val_last]
    have he : M.submatrix e e = Matrix.fromBlocks A B Bᴴ D := by
      ext (i | i) (j | j)
      · rfl
      · change M (e (.inl i)) (e (.inr j)) = M i.castSucc (Fin.last n)
        rw [hel, her]
      · change M (e (.inr i)) (e (.inl j)) = star (M j.castSucc (Fin.last n))
        rw [hel, her]
        exact (hM.apply (Fin.last n) j.castSucc).symm
      · change M (e (.inr i)) (e (.inr j)) = M (Fin.last n) (Fin.last n)
        rw [her, her]
    have hd : 0 < M.det := by
      simpa only [Fin.castLE_rfl, submatrix_id_id] using hdet (n + 1) le_rfl (by lia)
    let := hA.isUnit.invertible
    have hid := det_fromBlocks₁₁ A B Bᴴ D
    rw [invOf_eq_nonsing_inv] at hid
    have hprod : 0 < A.det * (D - Bᴴ * A⁻¹ * B).det := by
      rw [← hid, ← he, det_submatrix_equiv_self]
      exact hd
    have hSdet : 0 < (D - Bᴴ * A⁻¹ * B).det :=
      pos_of_mul_pos_right hprod hA.det_pos.le
    have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef := by
      apply PosDef.posSemidef
      rw [posDef_fin_one_iff]
      simpa only [det_unique, Fin.fin_one_eq_zero] using hSdet
    have hp : (M.submatrix e e).PosSemidef := by
      rw [he]
      exact (PosDef.fromBlocks₁₁ B D hA).mpr hS
    exact ((posSemidef_submatrix_equiv e).mp hp).posDef_iff_det_ne_zero.mpr hd.ne'

end Matrix
