/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ToeplitzFin
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import RealRooted.ConjugateProduct.FirstOrderNullityUpperBlocks
import RealRooted.ConjugateProduct.FirstOrderNullityLowerBlocks
import RealRooted.ConjugateProduct.FirstOrderNullityUpperSylvester
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.Linarith

/-!
# Sylvester kernels and coefficient products

The fixed-degree Sylvester matrix has lower and upper Toeplitz coefficient
blocks. An invertible upper block transports the gcd nullity bound to their
coefficient product. The common coefficient scale is retained.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open Matrix RealRooted

/-- The fixed-degree Sylvester matrix in lower and upper coefficient blocks.
This exposes the block identity used privately in SchurDeterminantResultant. -/
theorem sylvester_eq_fromBlocks_toeplitz {K : Type*} [Field K]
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


/-- The coefficient-product matrix and the fixed-degree Sylvester matrix have
the same nullity when the first input has its stated degree. -/
theorem finrank_ker_coefficient_products_eq_sylvester
    {K : Type*} [Field K] {p q : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hn : p.natDegree = n + 1) :
    Module.finrank K (LinearMap.ker
      (toeplitzFin q.coeff n * (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ -
        toeplitzFin p.coeff n * (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ).mulVecLin) =
      Module.finrank K (LinearMap.ker (sylvester p q (n + 1) (n + 1)).mulVecLin) := by
  classical
  let A := toeplitzFin q.coeff n
  let B := toeplitzFin p.coeff n
  let C := (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ
  let D := (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ
  have hCD : C * D = D * C := by
    dsimp only [C, D]
    rw [← transpose_mul, ← transpose_mul, toeplitzFin_mul_coeff,
      toeplitzFin_mul_coeff, mul_comm]
  have hdet : D.det = p.coeff (n + 1) ^ (n + 1) := by
    dsimp only [D]
    rw [det_transpose, det_of_isLowerTriangular]
    · simp only [toeplitzFin_apply, le_refl, ↓reduceIte, Nat.sub_self, Nat.sub_zero,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro i j hij
      simp only [toeplitzFin_apply, not_le.2 (show i < j from hij), ↓reduceIte]
  have hD : IsUnit D := by
    apply (isUnit_iff_isUnit_det D).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [hdet, ← hn, coeff_natDegree]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp)
  have hbound := finrank_ker_mul_sub_mul_le_fromBlocks A B C D hCD hD
  have he := finrank_ker_submatrix_equiv (fromBlocks A B C D) finSumFinEquiv.symm
  have hs : (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      sylvester p q (n + 1) (n + 1) := (sylvester_eq_fromBlocks_toeplitz p q n).symm
  rw [hs] at he
  have hlower := finrank_ker_fromBlocks_le_mul_sub_mul A B C D hCD hD
  exact le_antisymm (hbound.trans_eq he.symm) (he.trans_le hlower)

/-- The coefficient-product kernel has dimension at most the gcd degree.
The leading coefficient of the first polynomial is the only required pivot. -/
theorem finrank_ker_coefficient_products_le_natDegree_gcd
    {K : Type*} [Field K] [DecidableEq K] {p q : K[X]} {n : ℕ}
    (hp : p ≠ 0) (hn : p.natDegree = n + 1) (hq : q.natDegree ≤ n + 1) :
    Module.finrank K (LinearMap.ker
      (toeplitzFin q.coeff n * (toeplitzFin (fun k => p.coeff (n + 1 - k)) n)ᵀ -
        toeplitzFin p.coeff n * (toeplitzFin (fun k => q.coeff (n + 1 - k)) n)ᵀ).mulVecLin) ≤
      (EuclideanDomain.gcd p q).natDegree := by
  rw [finrank_ker_coefficient_products_eq_sylvester hp hn]
  exact finrank_ker_sylvester_le_natDegree_gcd hp hn hq

end Polynomial
