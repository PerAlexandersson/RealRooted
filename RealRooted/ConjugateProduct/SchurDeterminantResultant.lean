/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import RealRooted.ToeplitzFin
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Sylvester determinants and triangular Toeplitz factors

The full radial Schur determinant in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277
is obtained from the Sylvester determinant by a block Schur complement. We keep
the fixed degree bounds, so a degree drop of the reciprocal polynomial is allowed.
-/

public section

noncomputable section

namespace Polynomial

open Matrix RealRooted

/-- The transposed reversed-coefficient Toeplitz matrices commute. -/
theorem toeplitzFin_reverse_coeff_transpose_commute {K : Type*} [Field K]
    (p q : K[X]) (n : ℕ) :
    Commute (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ
      (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ := by
  unfold Commute SemiconjBy
  rw [← transpose_mul, ← transpose_mul, toeplitzFin_mul_coeff, toeplitzFin_mul_coeff, mul_comm]

/-- The triangular reversed-coefficient Toeplitz determinant is the top coefficient power. -/
theorem det_toeplitzFin_reverse_coeff_transpose {K : Type*} [Field K] (p : K[X]) (n : ℕ) :
    (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ.det = p.coeff (n + 1) ^ (n + 1) := by
  rw [det_transpose, det_of_isLowerTriangular]
  · simp only [toeplitzFin_apply, le_refl, ↓reduceIte, Nat.sub_self, Nat.sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    simp only [toeplitzFin_apply, not_le.2 (show i < j from hij), ↓reduceIte]

/-- The fixed-degree Sylvester matrix consists of lower and upper Toeplitz coefficient blocks. -/
theorem sylvester_eq_coefficient_blocks {K : Type*} [Field K]
    (p q : K[X]) (n : ℕ) :
    sylvester p q (n + 1) (n + 1) =
      (fromBlocks (toeplitzFin q.coeff n) (toeplitzFin p.coeff n)
        (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ
        (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd,
        Set.mem_Icc, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁,
        toeplitzFin_apply]
      congr 1
      exact propext ⟨fun h => h.1, fun h => ⟨h, by lia⟩⟩
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_castAdd,
        Set.mem_Icc, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂,
        toeplitzFin_apply]
      congr 1
      exact propext ⟨fun h => h.1, fun h => ⟨h, by lia⟩⟩
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_natAdd,
        Set.mem_Icc, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₂₁, transpose_apply, toeplitzFin_apply]
      split_ifs with h h'
      · congr 1
        lia
      · exfalso
        exact h' (by lia)
      · exfalso
        exact h ⟨by lia, by lia⟩
      · rfl
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd,
        Set.mem_Icc, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
        fromBlocks_apply₂₂, transpose_apply, toeplitzFin_apply]
      split_ifs with h h'
      · congr 1
        lia
      · exfalso
        exact h' (by lia)
      · exfalso
        exact h ⟨by lia, by lia⟩
      · rfl

/-- The fixed-degree resultant is the determinant of the difference of the
lower/upper coefficient products. Only the leading coefficient of the first
input must be nonzero; the second input may drop degree or vanish. -/
theorem resultant_eq_det_coefficient_products {K : Type*} [Field K]
    (p q : K[X]) (n : ℕ) (hp : p.coeff (n + 1) ≠ 0) :
    resultant p q (n + 1) (n + 1) =
      (toeplitzFin q.coeff n * (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ -
        toeplitzFin p.coeff n * (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ).det := by
  let A := toeplitzFin q.coeff n
  let B := toeplitzFin p.coeff n
  let C := (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ
  let D := (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ
  have hD : D.det ≠ 0 := by
    rw [det_toeplitzFin_reverse_coeff_transpose]
    exact pow_ne_zero _ hp
  let : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.2 hD)
  have hcomm : D * C = C * D := (toeplitzFin_reverse_coeff_transpose_commute p q n).eq
  have heq : (A - B * ⅟D * C) * D = A * D - B * C := by
    calc
      _ = A * D - B * (⅟D * (C * D)) := by noncomm_ring
      _ = _ := by
        rw [← hcomm, ← Matrix.mul_assoc (⅟D) D, invOf_mul_self, Matrix.one_mul]
  change resultant p q (n + 1) (n + 1) = (A * D - B * C).det
  rw [resultant, sylvester_eq_coefficient_blocks, det_submatrix_equiv_self]
  change (fromBlocks A B C D).det = (A * D - B * C).det
  rw [det_fromBlocks₂₂, mul_comm, ← det_mul, heq]

end Polynomial
