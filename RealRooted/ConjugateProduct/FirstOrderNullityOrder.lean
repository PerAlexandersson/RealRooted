/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.ConjugateProduct.FirstOrderNullityCompression
import RealRooted.ConjugateProduct.FirstOrderNullityCongruence
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRight
import Mathlib.Logic.Equiv.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Determinant order at a positive-semidefinite boundary

For a complex Hermitian polynomial curve positive definite immediately
to the right, the determinant order is at least the constant nullity.
Equality holds exactly when the derivative compressed to that kernel is
positive definite. We express the compression in the zero-eigenvalue part
of Mathlib's orthonormal eigenvector basis. Constant invertible congruence
preserves the determinant order, including its original coefficient scale.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

@[expose] public noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative compressed to the constant kernel, in the orthonormal
eigenvector basis indexed by the zero eigenvalues of the constant matrix. -/
def kernelDerivativeCompression (G : Matrix ι ι ℂ[X]) (R : ℝ)
    (hA : (G.map (Polynomial.eval (R : ℂ))).IsHermitian) :
    Matrix {i : ι // hA.eigenvalues i = 0} {i : ι // hA.eigenvalues i = 0} ℂ :=
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  (Uᴴ * G.map (fun p => p.derivative.eval (R : ℂ)) * U).submatrix Subtype.val Subtype.val

/-- The nullity of a Hermitian matrix is the number of zero eigenvalues,
with eigenvalues indexed with their full algebraic multiplicities. -/
theorem IsHermitian.finrank_ker_eq_card_zero_eigenvalues {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
      Fintype.card {i : ι // hA.eigenvalues i = 0} := by
  classical
  have hrank := hA.rank_eq_card_non_zero_eigs
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hcard := Fintype.card_congr (Equiv.sumCompl (fun i : ι => hA.eigenvalues i = 0))
  rw [Fintype.card_sum] at hcard
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Fintype.card ι at hdim
  lia

omit [Fintype ι] [DecidableEq ι] in
/-- A polynomial matrix curve positive definite immediately to the right
has a positive semidefinite value at the endpoint. -/
theorem posSemidef_eval_of_eventually_posDef (G : Matrix ι ι ℂ[X]) (R : ℝ)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    (G.map (Polynomial.eval (R : ℂ))).PosSemidef := by
  have hc : Continuous (fun s : ℝ => G.map (Polynomial.eval (s : ℂ))) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (G i j).continuous.comp Complex.continuous_ofReal
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hpos.mono fun _ h => h.posSemidef)

/-- The determinant order is at least the endpoint nullity. Equality holds
exactly when the derivative compression to the endpoint kernel is positive
definite. Empty kernels and repeated zero eigenvalues are included. -/
theorem rootMultiplicity_det_eq_finrank_ker_iff (G : Matrix ι ι ℂ[X]) (R : ℝ)
    (hA : (G.map (Polynomial.eval (R : ℂ))).IsHermitian)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    Module.finrank ℂ (LinearMap.ker (G.map (Polynomial.eval (R : ℂ))).mulVecLin) ≤
      G.det.rootMultiplicity (R : ℂ) ∧
      (G.det.rootMultiplicity (R : ℂ) =
          Module.finrank ℂ (LinearMap.ker (G.map (Polynomial.eval (R : ℂ))).mulVecLin) ↔
        (kernelDerivativeCompression G R hA).PosDef) := by
  classical
  let A := G.map (Polynomial.eval (R : ℂ))
  let I := {i : ι // hA.eigenvalues i ≠ 0}
  let K := {i : ι // hA.eigenvalues i = 0}
  let e : I ⊕ K ≃ ι := (Equiv.sumComm I K).trans (Equiv.sumCompl (fun i => hA.eigenvalues i = 0))
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let H := Uᴴ.map Polynomial.C * G * U.map Polynomial.C
  let B := H.submatrix e e
  have hU : IsUnit U := Unitary.isUnit_coe
  have heleft (i : I) : e (.inl i) = i.val := rfl
  have heright (i : K) : e (.inr i) = i.val := rfl
  have hconst : H.map (Polynomial.eval (R : ℂ)) =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    dsimp only [H]
    rw [map_eval_conjTranspose_mul_mul]
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at h
    change Uᴴ * A * U = _ at h
    exact h
  have hB : B.map (Polynomial.eval (R : ℂ)) =
      diagonal (fun i => (hA.eigenvalues (e i) : ℂ)) := by
    change (H.map (Polynomial.eval (R : ℂ))).submatrix e e = _
    rw [hconst, submatrix_diagonal_equiv]
    rfl
  have hrow (i : K) (j : I ⊕ K) : (B (.inr i) j).eval (R : ℂ) = 0 := by
    have h := congrArg (fun M => M (.inr i) j) hB
    change (B (.inr i) j).eval (R : ℂ) = _ at h
    rw [h, diagonal_apply]
    split_ifs
    · rw [heright, i.property, Complex.ofReal_zero]
    · rfl
  have hcol (i : I) (j : K) : (B (.inl i) (.inr j)).eval (R : ℂ) = 0 := by
    have h := congrArg (fun M => M (.inl i) (.inr j)) hB
    change (B (.inl i) (.inr j)).eval (R : ℂ) = _ at h
    rw [h, diagonal_apply_ne _ Sum.inl_ne_inr]
  have htop : ((B.map (Polynomial.eval (R : ℂ))).submatrix Sum.inl Sum.inl).PosDef := by
    rw [hB, submatrix_diagonal _ _ Sum.inl_injective, posDef_diagonal_iff]
    intro i
    change 0 < (hA.eigenvalues (e (.inl i)) : ℂ)
    rw [heleft]
    have hn := (posSemidef_eval_of_eventually_posDef G R hpos).eigenvalues_nonneg i.val
    have hp : 0 < hA.eigenvalues i.val := lt_of_le_of_ne hn (Ne.symm i.property)
    exact_mod_cast hp
  have hBpos : ∀ᶠ s : ℝ in 𝓝[>] R, (B.map (Polynomial.eval (s : ℂ))).PosDef := by
    filter_upwards [hpos] with s hs
    change ((H.map (Polynomial.eval (s : ℂ))).submatrix e e).PosDef
    dsimp only [H]
    rw [map_eval_conjTranspose_mul_mul]
    exact (hs.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hU)).submatrix
      e.injective
  have hblock := rootMultiplicity_det_eq_card_iff_posDef_derivative_block B R hrow hcol htop hBpos
  have horder : B.det.rootMultiplicity (R : ℂ) = G.det.rootMultiplicity (R : ℂ) := by
    change (H.submatrix e e).det.rootMultiplicity (R : ℂ) = _
    rw [det_submatrix_equiv_self]
    exact rootMultiplicity_det_conjTranspose_mul_mul G U hU (R : ℂ)
  have hdim := hA.finrank_ker_eq_card_zero_eigenvalues
  have hderiv : ((B.map (fun p => p.derivative.eval (R : ℂ))).submatrix Sum.inr Sum.inr) =
      kernelDerivativeCompression G R hA := by
    change (((H.map Polynomial.derivative).map (Polynomial.eval (R : ℂ))).submatrix
      (e ∘ Sum.inr) (e ∘ Sum.inr)) = _
    dsimp only [H]
    rw [map_derivative_conjTranspose_mul_mul, map_eval_conjTranspose_mul_mul]
    rfl
  rw [horder, hderiv] at hblock
  rw [hdim]
  exact hblock

end Matrix
