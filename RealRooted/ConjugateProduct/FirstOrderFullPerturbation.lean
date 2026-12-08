/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
import RealRooted.ConjugateProduct.FirstOrderPositivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.PosDef
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Transfer from an affine tangent pencil to a Hermitian curve

If the constant matrix is positive semidefinite and one positive point on
its affine tangent pencil is positive definite, then the differentiable
Hermitian curve is positive definite immediately to the right. Positivity
is uniform on the unit sphere; no nonzero determinant is assumed at the
base point. This supplies the analytic step for the first-order Schur test.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

open Filter Topology Matrix
open scoped ComplexOrder Matrix.Norms.Elementwise

namespace Matrix

/-- Positivity of an affine tangent pencil forces positivity of the actual
differentiable Hermitian curve immediately to the right of its base point. -/
theorem eventually_posDef_of_hasDerivAt_of_posDef_add_smul
    {ι : Type*} [Finite ι] {A : ℝ → Matrix ι ι ℂ} {V : Matrix ι ι ℂ} {r δ : ℝ}
    (hA : HasDerivAt A V r) (hherm : ∀ s, (A s).IsHermitian)
    (hG : (A r).PosSemidef) (hδ : 0 < δ) (hpos : (A r + δ • V).PosDef) :
    ∀ᶠ s in 𝓝[>] r, (A s).PosDef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hslope := hA.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)
  have hc : Continuous (fun B : Matrix ι ι ℂ => A r + δ • B) := by fun_prop
  have hlim := (hc.tendsto V).comp hslope
  have hquad : ∀ᶠ s in 𝓝[>] r, ∀ x : ι → ℂ, x ≠ 0 →
      0 < (star x ⬝ᵥ (A r + δ • slope A r s) *ᵥ x).re :=
    hlim.eventually (TauCeti.isOpen_setOfPred_re_dotProduct_pos.mem_nhds
      (fun x hx => hpos.re_dotProduct_pos hx))
  filter_upwards [hquad, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith : r < r + δ))] with s hq hrs hsδ
  have hs : 0 < s - r := sub_pos.mpr hrs
  have ht : 0 < (s - r) / δ := div_pos hs hδ
  have htle : (s - r) / δ < 1 := (div_lt_one hδ).mpr (by linarith)
  have hBherm : (A r + δ • slope A r s).IsHermitian := by
    apply (hherm r).add
    apply IsHermitian.smul _ (star_trivial δ)
    exact ((hherm s).sub (hherm r)).smul (star_trivial (s - r)⁻¹)
  have hB : (A r + δ • slope A r s).PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos hBherm
    intro x hx
    exact RCLike.pos_iff.mpr ⟨hq x hx, hBherm.im_star_dotProduct_mulVec_self x⟩
  have he : (1 - (s - r) / δ) • A r +
      ((s - r) / δ) • (A r + δ • slope A r s) = A s := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hδ.ne', ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul, slope_def_module, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  rw [← he]
  exact (hB.smul ht).posSemidef_add (hG.smul (sub_nonneg.mpr htle.le))

/-- A Hermitian congruence correction has zero quadratic form on the kernel
of its constant term. Thus a positive corrected affine pencil controls the
uncorrected tangent of the matrix curve. -/
theorem eventually_posDef_of_corrected_affine_pencil
    {ι : Type*} [Fintype ι] {A : ℝ → Matrix ι ι ℂ} {V J L : Matrix ι ι ℂ} {r a : ℝ}
    (hA : HasDerivAt A V r) (hherm : ∀ s, (A s).IsHermitian) (hV : V.IsHermitian)
    (ha : 0 < a) (hL : L.IsHermitian)
    (he : L = a • V - J * A r - A r * J)
    (hpencil : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo 0 δ, (A r + ε • L).PosDef) :
    ∀ᶠ s in 𝓝[>] r, (A s).PosDef := by
  classical
  obtain ⟨hG, hker⟩ :=
    (exists_pos_forall_posDef_add_smul_iff (A r) L hL).mp hpencil
  have hkerV (x : ι → ℂ) (hx : x ≠ 0) (hGx : A r *ᵥ x = 0) :
      0 < (star x ⬝ᵥ V *ᵥ x).re := by
    have hright : star x ⬝ᵥ A r *ᵥ (J *ᵥ x) = 0 := by
      have h := (hherm r).star_dotProduct_mulVec_comm x (J *ᵥ x)
      rw [hGx, dotProduct_zero] at h
      exact star_eq_zero.mp h
    have hq := hker x hx hGx
    rw [he, sub_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, hGx, mulVec_zero, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_zero, hright, sub_zero, sub_zero, RCLike.smul_re] at hq
    exact (mul_pos_iff_of_pos_left ha).mp hq
  obtain ⟨δ, hδ, htangent⟩ :=
    (exists_pos_forall_posDef_add_smul_iff (A r) V hV).mpr ⟨hG, hkerV⟩
  apply eventually_posDef_of_hasDerivAt_of_posDef_add_smul hA hherm hG
    (by linarith : 0 < δ / 2)
  exact htangent (δ / 2) ⟨by linarith, by linarith⟩

end Matrix
