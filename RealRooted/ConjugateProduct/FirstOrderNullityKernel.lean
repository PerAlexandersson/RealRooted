/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderNullityOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Intrinsic determinant order and positivity on the endpoint kernel

The zero-eigenvalue columns of the spectral unitary form a basis of the
actual matrix kernel. This identifies the compressed derivative criterion
with strict positivity of its quadratic form on every nonzero kernel vector.
The resulting determinant-order theorem uses no chosen coordinates in its
conclusion.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Filter Topology Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity of the compression in the zero-eigenvalue basis is exactly
strict positivity on every nonzero vector of the actual kernel. -/
theorem IsHermitian.posDef_kernel_compression_iff {A V : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hV : V.IsHermitian) :
    (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * V *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)).submatrix
      ((↑) : {i : ι // hA.eigenvalues i = 0} → ι)
      ((↑) : {i : ι // hA.eigenvalues i = 0} → ι)).PosDef ↔
      ∀ x : ι → ℂ, x ≠ 0 → A *ᵥ x = 0 → 0 < (star x ⬝ᵥ V *ᵥ x).re := by
  classical
  let K := {i : ι // hA.eigenvalues i = 0}
  let S : Matrix ι K ℂ := fun i j => (hA.eigenvectorUnitary : Matrix ι ι ℂ) i j.val
  have hinj : Function.Injective S.mulVec := mulVec_injective_iff.mpr
    ((mulVec_injective_iff.mp (mulVec_injective_iff_isUnit.mpr Unitary.isUnit_coe)).comp
      Subtype.val Subtype.val_injective)
  have hle : LinearMap.range S.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rw [range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change A *ᵥ (hA.eigenvectorUnitary : Matrix ι ι ℂ).col j.val = 0
    rw [hA.eigenvectorUnitary_col_eq, hA.mulVec_eigenvectorBasis, j.property, zero_smul]
  have hrange : LinearMap.range S.mulVecLin = LinearMap.ker A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        hA.finrank_ker_eq_card_zero_eigenvalues])
  change (Sᴴ * V * S).PosDef ↔ _
  have hq (y : K → ℂ) :
      star y ⬝ᵥ (Sᴴ * V * S) *ᵥ y = star (S *ᵥ y) ⬝ᵥ V *ᵥ (S *ᵥ y) := by
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  constructor
  · intro h x hx hk
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range S.mulVecLin := by rwa [hrange]
    simpa only [mulVecLin_apply, hq, RCLike.re_eq_complex_re] using
      h.re_dotProduct_pos fun he => hx (by rw [he, map_zero])
  · intro h
    have hc := isHermitian_conjTranspose_mul_mul S hV
    refine PosDef.of_dotProduct_mulVec_pos hc fun y hy => ?_
    have hsy : S *ᵥ y ≠ 0 := fun he => hy (hinj (he.trans (mulVec_zero S).symm))
    refine RCLike.pos_iff.mpr ⟨?_, hc.im_star_dotProduct_mulVec_self y⟩
    rw [hq]
    exact h _ hsy (hle (LinearMap.mem_range_self S.mulVecLin y))

private theorem isHermitian_derivative_eval_of_eventually_posDef
    {τ : Type*} [Finite τ] (G : Matrix τ τ ℂ[X]) (R : ℝ)
    (hA : (G.map (Polynomial.eval (R : ℂ))).IsHermitian)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    (G.map (fun p => p.derivative.eval (R : ℂ))).IsHermitian := by
  classical
  let : Fintype τ := Fintype.ofFinite τ
  let A : ℝ → Matrix τ τ ℂ := fun s => G.map (Polynomial.eval (s : ℂ))
  have hderiv : HasDerivAt A (G.map (fun p => p.derivative.eval (R : ℂ))) R := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    exact fun j => ((G i j).hasDerivAt (R : ℂ)).comp_ofReal
  have hlim := hderiv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE R)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] R, (slope A R s).IsHermitian := by
    filter_upwards [hpos] with s hs
    exact (hs.isHermitian.sub hA).smul (star_trivial (s - R)⁻¹)
  exact isClosed_setOfPred_isHermitian.mem_of_tendsto hlim hsmall

/-- For a Hermitian polynomial curve positive definite immediately to the
right, determinant order is at least nullity. Equality holds precisely when
the derivative quadratic form is positive on every nonzero endpoint kernel vector. -/
theorem rootMultiplicity_det_eq_finrank_ker_iff_pos_on_kernel
    (G : Matrix ι ι ℂ[X]) (R : ℝ)
    (hA : (G.map (Polynomial.eval (R : ℂ))).IsHermitian)
    (hpos : ∀ᶠ s : ℝ in 𝓝[>] R, (G.map (Polynomial.eval (s : ℂ))).PosDef) :
    Module.finrank ℂ (LinearMap.ker (G.map (Polynomial.eval (R : ℂ))).mulVecLin) ≤
      G.det.rootMultiplicity (R : ℂ) ∧
      (G.det.rootMultiplicity (R : ℂ) =
          Module.finrank ℂ (LinearMap.ker (G.map (Polynomial.eval (R : ℂ))).mulVecLin) ↔
        ∀ x : ι → ℂ, x ≠ 0 → (G.map (Polynomial.eval (R : ℂ))) *ᵥ x = 0 →
          0 < (star x ⬝ᵥ (G.map (fun p => p.derivative.eval (R : ℂ))) *ᵥ x).re) := by
  have h := rootMultiplicity_det_eq_finrank_ker_iff G R hA hpos
  have hV := isHermitian_derivative_eval_of_eventually_posDef G R hA hpos
  have he := hA.posDef_kernel_compression_iff hV
  change (kernelDerivativeCompression G R hA).PosDef ↔ _ at he
  exact ⟨h.1, h.2.trans he⟩

end Matrix
