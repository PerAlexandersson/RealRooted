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
  let S : Set (ι → 𝕜) := Metric.sphere 0 1
  have hqG : Continuous fun x : ι → 𝕜 => RCLike.re (star x ⬝ᵥ G *ᵥ x) := by fun_prop
  have hqL : Continuous fun x : ι → 𝕜 => RCLike.re (star x ⬝ᵥ L *ᵥ x) := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ι → 𝕜) 1).exists_bound_of_continuousOn hqL.continuousOn
  have hTc : IsCompact (S ∩ {x | RCLike.re (star x ⬝ᵥ L *ᵥ x) ≤ 0}) :=
    (isCompact_sphere (0 : ι → 𝕜) 1).inter_right (isClosed_le hqL continuous_const)
  have hkey : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S,
      0 < RCLike.re (star x ⬝ᵥ G *ᵥ x) + ε * RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
    rcases (S ∩ {x | RCLike.re (star x ⬝ᵥ L *ᵥ x) ≤ 0}).eq_empty_or_nonempty with hT | hT
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hp : 0 < RCLike.re (star x ⬝ᵥ L *ᵥ x) := by
        by_contra! hn
        exact Set.eq_empty_iff_forall_notMem.1 hT x ⟨hx, hn⟩
      linarith [hG.re_dotProduct_nonneg x]
    · obtain ⟨x₀, hx₀, hmin⟩ := hTc.exists_isMinOn hT hqG.continuousOn
      have hm : 0 < RCLike.re (star x₀ ⬝ᵥ G *ᵥ x₀) := by
        refine lt_of_le_of_ne (hG.re_dotProduct_nonneg x₀) fun hz => ?_
        have hk := (hG.dotProduct_mulVec_zero_iff).mp (RCLike.ext
          (by simpa only [map_zero] using hz.symm)
          (by simpa only [map_zero] using hG.isHermitian.im_star_dotProduct_mulVec_self x₀))
        exact (not_lt_of_ge hx₀.2) (hker x₀ (by rintro rfl; simp [S] at hx₀) hk)
      set m := RCLike.re (star x₀ ⬝ᵥ G *ᵥ x₀)
      have hε : 0 < m / (|M| + 1) := by positivity
      refine ⟨_, hε, fun x hx => ?_⟩
      by_cases hp : 0 < RCLike.re (star x ⬝ᵥ L *ᵥ x)
      · exact add_pos_of_nonneg_of_pos (hG.re_dotProduct_nonneg x) (mul_pos hε hp)
      · have hlow : m ≤ _ := hmin ⟨hx, le_of_not_gt hp⟩
        have hb := (abs_le.mp (by simpa using (hM x hx).trans (le_abs_self M))).1
        have he := div_mul_cancel₀ m (by positivity : |M| + 1 ≠ 0)
        nlinarith [mul_le_mul_of_nonneg_left hb hε.le]
  obtain ⟨ε, hε, hkey⟩ := hkey
  have hherm := hG.isHermitian.add (hL.smul (show IsSelfAdjoint ε from star_trivial ε))
  refine ⟨ε, hε, PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_⟩
  refine RCLike.pos_iff.mpr ⟨?_, hherm.im_star_dotProduct_mulVec_self x⟩
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp := hkey (‖x‖⁻¹ • x) (by simp [S, norm_smul, hxnorm.ne'])
  rw [← re_quadratic_add_smul, re_quadratic_smul] at hp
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
