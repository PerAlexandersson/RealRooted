/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive definiteness of an affine Hermitian pencil at a boundary

The linear-algebra step of the first-order Schur boundary theorem in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
A Hermitian pencil `G + ε L` is positive definite for all sufficiently small
positive `ε` exactly when `G` is positive semidefinite and the quadratic form
of `L` is strictly positive on nonzero vectors in `ker G`. Repeated eigenvalues
and a zero-dimensional kernel are both allowed.
-/

public section

open scoped ComplexOrder
open Matrix Filter Topology

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

private theorem re_quadratic_add_smul (G L : Matrix ι ι 𝕜) (ε : ℝ) (x : ι → 𝕜) :
    RCLike.re (star x ⬝ᵥ (G + ε • L) *ᵥ x) =
      RCLike.re (star x ⬝ᵥ G *ᵥ x) + ε * RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    map_add, RCLike.smul_re]

private theorem re_quadratic_smul (G : Matrix ι ι 𝕜) (a : ℝ) (x : ι → 𝕜) :
    RCLike.re (star (a • x) ⬝ᵥ G *ᵥ (a • x)) =
      a ^ 2 * RCLike.re (star x ⬝ᵥ G *ᵥ x) := by
  simp only [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul,
    RCLike.smul_re, pow_two, mul_assoc]

private theorem exists_pos_posDef_add_smul {G L : Matrix ι ι 𝕜}
    (hG : G.PosSemidef) (hL : L.IsHermitian)
    (hker : ∀ x : ι → 𝕜, x ≠ 0 → G *ᵥ x = 0 →
      0 < RCLike.re (star x ⬝ᵥ L *ᵥ x)) :
    ∃ ε : ℝ, 0 < ε ∧ (G + ε • L).PosDef := by
  classical
  let S : Set (ι → 𝕜) := {x | ‖x‖ = 1}
  have hSc : IsCompact S := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ι → 𝕜) 1
  have hqG : Continuous fun x : ι → 𝕜 => RCLike.re (star x ⬝ᵥ G *ᵥ x) := by fun_prop
  have hqL : Continuous fun x : ι → 𝕜 => RCLike.re (star x ⬝ᵥ L *ᵥ x) := by fun_prop
  obtain ⟨M, hM⟩ := hSc.exists_bound_of_continuousOn hqL.continuousOn
  let T : Set (ι → 𝕜) := S ∩ {x | RCLike.re (star x ⬝ᵥ L *ᵥ x) ≤ 0}
  have hTc : IsCompact T := hSc.inter_right (isClosed_le hqL continuous_const)
  have hkey : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S,
      0 < RCLike.re (star x ⬝ᵥ G *ᵥ x) + ε * RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hp : 0 < RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
        by_contra! hn
        have hxT : x ∈ T := ⟨hx, hn⟩
        rw [hT] at hxT
        exact hxT
      linarith [hG.re_dotProduct_nonneg x]
    · obtain ⟨x₀, hx₀, hmin⟩ := hTc.exists_isMinOn hT hqG.continuousOn
      have hm : 0 < RCLike.re (star x₀ ⬝ᵥ G *ᵥ x₀) := by
        apply lt_of_le_of_ne (hG.re_dotProduct_nonneg x₀)
        intro hz
        have hquad : star x₀ ⬝ᵥ G *ᵥ x₀ = 0 := by
          apply RCLike.ext
          · simpa only [map_zero] using hz.symm
          · simpa only [map_zero] using hG.isHermitian.im_star_dotProduct_mulVec_self x₀
        have hk := (hG.dotProduct_mulVec_zero_iff).mp hquad
        have hxne : x₀ ≠ 0 := by
          intro he
          have := hx₀.1
          simp only [S, Set.mem_ofPred_eq, he, norm_zero, zero_ne_one] at this
        exact (not_lt_of_ge hx₀.2) (hker x₀ hxne hk)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀.1)
      let m := RCLike.re (star x₀ ⬝ᵥ G *ᵥ x₀)
      have hε : 0 < m / (M + 1) := by positivity
      refine ⟨m / (M + 1), hε, fun x hx => ?_⟩
      by_cases hp : 0 < RCLike.re (star x ⬝ᵥ L *ᵥ x)
      · exact add_pos_of_nonneg_of_pos (hG.re_dotProduct_nonneg x) (mul_pos hε hp)
      · have hxT : x ∈ T := ⟨hx, le_of_not_gt hp⟩
        have hlow : m ≤ RCLike.re (star x ⬝ᵥ G *ᵥ x) := hmin hxT
        have hbound : |RCLike.re (star x ⬝ᵥ L *ᵥ x)| ≤ M := by
          simpa only [Real.norm_eq_abs] using hM x hx
        have hprod := mul_le_mul_of_nonneg_left (abs_le.mp hbound).1 hε.le
        have hstrict : m / (M + 1) * M < m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M + 1)]
          nlinarith
        linarith
  obtain ⟨ε, hε, hkey⟩ := hkey
  refine ⟨ε, hε, PosDef.of_dotProduct_mulVec_pos
    (hG.isHermitian.add (hL.smul (show IsSelfAdjoint ε from star_trivial ε))) ?_⟩
  intro x hx
  apply RCLike.pos_iff.mpr
  have hherm := hG.isHermitian.add (hL.smul (show IsSelfAdjoint ε from star_trivial ε))
  refine ⟨?_, hherm.im_star_dotProduct_mulVec_self x⟩
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : ‖x‖⁻¹ • x ∈ S := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxnorm.ne']
  have hp := hkey _ hs
  rw [← re_quadratic_add_smul] at hp
  rw [re_quadratic_smul] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The constant term and its kernel completely determine whether an affine
Hermitian pencil is positive definite immediately to the right of zero. -/
theorem exists_pos_forall_posDef_add_smul_iff (G L : Matrix ι ι 𝕜)
    (hL : L.IsHermitian) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo 0 δ, (G + ε • L).PosDef) ↔
      G.PosSemidef ∧ ∀ x : ι → 𝕜, x ≠ 0 → G *ᵥ x = 0 →
        0 < RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
  constructor
  · rintro ⟨δ, hδ, hpos⟩
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, (G + ε • L).PosSemidef := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with ε hε hεδ
      exact (hpos ε ⟨hε, hεδ⟩).posSemidef
    have hc : Continuous (fun ε : ℝ => G + ε • L) := by fun_prop
    have hlim : Tendsto (fun ε : ℝ => G + ε • L) (𝓝[>] 0) (𝓝 G) := by
      simpa only [zero_smul, add_zero] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨isClosed_setOfPred_posSemidef.mem_of_tendsto hlim hevent, ?_⟩
    intro x hx hGx
    have hp := (hpos (δ / 2) ⟨by linarith, by linarith⟩).re_dotProduct_pos hx
    rw [re_quadratic_add_smul, hGx, dotProduct_zero, map_zero, zero_add] at hp
    exact (mul_pos_iff_of_pos_left (by linarith : 0 < δ / 2)).mp hp
  · rintro ⟨hG, hker⟩
    obtain ⟨δ, hδ, hpos⟩ := exists_pos_posDef_add_smul hG hL hker
    refine ⟨δ, hδ, fun ε hε => ?_⟩
    have hleft := hG.smul (sub_nonneg.mpr (le_of_lt (div_lt_one hδ |>.mpr hε.2)))
    have hright := hpos.smul (div_pos hε.1 hδ)
    have he : (1 - ε / δ) • G + (ε / δ) • (G + δ • L) = G + ε • L := by
      rw [smul_add, smul_smul, div_mul_cancel₀ ε hδ.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    rw [← he]
    exact hright.posSemidef_add hleft

end Matrix
