/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Cauchy transform of a finite measure on the real line

For a measure `μ` on `ℝ` we write `G μ z = ∫ 1 / (z - x) dμ(x)` (`cauchyTransform`).  This is
the sign convention of RealRooted issue #2114, §3–§4: `G` maps the upper half-plane into the
lower half-plane.  It is the negative of Mathlib's `resolventTransform` (Stieltjes transform).

* `cauchyTransform_eq_neg_resolventTransform`: `G μ = -resolventTransform μ`;
* `analyticOnNhd_cauchyTransform`, `analyticAt_cauchyTransform`: for finite `μ`, `G` is
  holomorphic off the support of `μ` (in particular off the real axis);
* `im_cauchyTransform`, `im_cauchyTransform_neg`, `im_cauchyTransform_pos`:
  `Im G z = -Im z ∫ |z - x|⁻² dμ`, so `Im G < 0` on the upper half-plane and `Im G > 0` on the
  lower half-plane when `μ ≠ 0`;
* `hasSum_cauchyTransform`: the Laurent expansion `G z = ∑ m_k / z ^ (k + 1)` at infinity, with
  `m_k = ∫ x ^ k dμ`, for `|z| > R` when `μ` lives on `[-R, R]`;
* `cauchyTransform_ofReal`, `tendsto_cauchyTransform_of_measure_Ioo_eq_zero`: across a gap
  `(c, d)` of `μ` (an interval of zero mass), `G` is continuous with the real boundary values
  `∫ (y - x)⁻¹ dμ`.  This is the form of the Stieltjes–Perron principle used to exclude gaps in
  RealRooted issue #2114, §3: a point at which the boundary values of `G` cannot be real lies
  in the support.
-/

public section

open Complex Filter Topology Set

namespace MeasureTheory

/-- The Cauchy (Stieltjes) transform `G μ z = ∫ 1 / (z - x) dμ(x)` of a measure `μ` on `ℝ`.
It is the negative of Mathlib's `resolventTransform μ z = ∫ (x - z)⁻¹ dμ(x)`
(`cauchyTransform_eq_neg_resolventTransform`). -/
noncomputable def cauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x, (z - x)⁻¹ ∂μ

variable {μ : Measure ℝ}

private lemma resolvent_eq (z : ℂ) (x : ℝ) : resolvent z x = -(z - x)⁻¹ := by
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg, neg_sub]

/-- The Cauchy transform is the negative of the resolvent (Stieltjes) transform. -/
theorem cauchyTransform_eq_neg_resolventTransform (μ : Measure ℝ) :
    cauchyTransform μ = -resolventTransform μ := by
  funext z
  simp only [cauchyTransform, Pi.neg_apply, resolventTransform_apply, resolvent_eq,
    integral_neg, neg_neg]

/-- The complement of the support of `μ`, viewed in `ℂ`, is open. -/
theorem isOpen_compl_image_support (μ : Measure ℝ) :
    IsOpen (((↑) '' μ.support : Set ℂ)ᶜ) :=
  isOpen_compl_iff.2 <|
    (isometry_ofReal.isClosedEmbedding.isClosed_iff_image_isClosed).1 Measure.isClosed_support

/-- A nonreal point is not in the support of `μ`. -/
theorem notMem_image_support_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ ((↑) '' μ.support : Set ℂ) := by
  rintro ⟨x, -, rfl⟩
  exact hz (ofReal_im x)

/-- A real point outside the support of `μ` is outside its image in `ℂ`. -/
theorem ofReal_notMem_image_support {y : ℝ} (hy : y ∉ μ.support) :
    (y : ℂ) ∉ ((↑) '' μ.support : Set ℂ) := by
  rintro ⟨x, hx, hxy⟩
  exact hy (ofReal_injective hxy ▸ hx)

/-- A point of an interval of zero mass is not in the support. -/
theorem notMem_support_of_measure_Ioo_eq_zero {c d y : ℝ} (h : μ (Ioo c d) = 0)
    (hy : y ∈ Ioo c d) : y ∉ μ.support :=
  Measure.notMem_support_iff_exists.2 ⟨_, Ioo_mem_nhds hy.1 hy.2, h⟩

/-- **The Cauchy transform is holomorphic off the support.** -/
theorem analyticOnNhd_cauchyTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (cauchyTransform μ) ((↑) '' μ.support)ᶜ := by
  have h := analyticOn_resolventTransform (μ := μ)
  rw [Complex.coe_algebraMap] at h
  rw [cauchyTransform_eq_neg_resolventTransform]
  exact ((IsOpen.analyticOn_iff_analyticOnNhd (isOpen_compl_image_support μ)).1 h).neg

/-- The Cauchy transform is analytic at every point outside the support. -/
theorem analyticAt_cauchyTransform [IsFiniteMeasure μ] {z : ℂ}
    (hz : z ∉ ((↑) '' μ.support : Set ℂ)) : AnalyticAt ℂ (cauchyTransform μ) z :=
  analyticOnNhd_cauchyTransform μ z hz

/-- The integrand `x ↦ (z - x)⁻¹` is integrable for `z` off the support. -/
theorem integrable_inv_sub [IsFiniteMeasure μ] {z : ℂ}
    (hz : z ∉ ((↑) '' μ.support : Set ℂ)) : Integrable (fun x : ℝ => (z - x)⁻¹) μ := by
  have h := integrable_resolvent (μ := μ) (a := z) (by rwa [Complex.coe_algebraMap])
  exact h.neg.congr (Eventually.of_forall fun x => by simp [resolvent_eq])

/-- **The Cauchy transform is real on the real axis.**  (It is meaningful off the support.) -/
theorem cauchyTransform_ofReal (μ : Measure ℝ) (y : ℝ) :
    cauchyTransform μ y = ((∫ x, (y - x)⁻¹ ∂μ : ℝ) : ℂ) := by
  rw [cauchyTransform, ← integral_complex_ofReal]
  congr 1
  funext x
  push_cast
  rfl

/-- `|z - x|⁻²` is integrable and has positive integral for `z ∉ ℝ` and `μ ≠ 0`. -/
theorem integral_inv_normSq_pos [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : z.im ≠ 0) :
    0 < ∫ x, (normSq (z - x))⁻¹ ∂μ := by
  have hlow : ∀ x : ℝ, z.im ^ 2 ≤ normSq (z - x) := fun x => by
    rw [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    nlinarith [mul_self_nonneg (z.re - x)]
  have him : 0 < z.im ^ 2 := by positivity
  have hpos : ∀ x : ℝ, 0 < (normSq (z - x))⁻¹ := fun x => inv_pos.2 (him.trans_le (hlow x))
  have hint : Integrable (fun x : ℝ => (normSq (z - x))⁻¹) μ := by
    refine Integrable.of_bound ((continuous_normSq.comp
      (continuous_const.sub continuous_ofReal)).measurable.inv.aestronglyMeasurable)
      (z.im ^ 2)⁻¹ (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpos x).le]
    exact inv_anti₀ him (hlow x)
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) hint]
  have hsupp : Function.support (fun x : ℝ => (normSq (z - x))⁻¹) = univ :=
    eq_univ_of_forall fun x => (hpos x).ne'
  rw [hsupp, Measure.measure_univ_pos]
  exact hμ

/-- `Im G z = -Im z ∫ |z - x|⁻² dμ(x)` for `z ∉ ℝ`. -/
theorem im_cauchyTransform [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    (cauchyTransform μ z).im = -z.im * ∫ x, (normSq (z - x))⁻¹ ∂μ := by
  have hint := integrable_inv_sub (notMem_image_support_of_im_ne_zero (μ := μ) hz)
  have h := imCLM.integral_comp_comm hint
  simp only [imCLM_apply] at h
  rw [cauchyTransform, ← h, ← integral_const_mul]
  congr 1
  funext x
  rw [inv_im, sub_im, ofReal_im, sub_zero]
  ring

/-- **`G` maps the upper half-plane into the lower half-plane** (for `μ ≠ 0`). -/
theorem im_cauchyTransform_neg [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    (cauchyTransform μ z).im < 0 := by
  rw [im_cauchyTransform hz.ne']
  have := integral_inv_normSq_pos hμ hz.ne'
  nlinarith

/-- `G` maps the lower half-plane into the upper half-plane (for `μ ≠ 0`). -/
theorem im_cauchyTransform_pos [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : z.im < 0) :
    0 < (cauchyTransform μ z).im := by
  rw [im_cauchyTransform hz.ne]
  have := integral_inv_normSq_pos hμ hz.ne
  nlinarith

/-- **The Laurent expansion at infinity.**  If `μ` lives on `[-R, R]` and `|z| > R`, then
`G z = ∑ m_k / z ^ (k + 1)` with the moments `m_k = ∫ x ^ k dμ`. -/
theorem hasSum_cauchyTransform [IsFiniteMeasure μ] {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ᵐ x ∂μ, |x| ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun k : ℕ => ((∫ x, x ^ k ∂μ : ℝ) : ℂ) / z ^ (k + 1)) (cauchyTransform μ z) := by
  have hzn : 0 < ‖z‖ := hR0.trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  set F : ℕ → ℝ → ℂ := fun k x => (x : ℂ) ^ k / z ^ (k + 1) with hF
  have hbound : ∀ k, ∀ᵐ x ∂μ, ‖F k x‖ ≤ R ^ k / ‖z‖ ^ (k + 1) := fun k => hR.mono fun x hx => by
    simp only [hF, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hint : ∀ k, Integrable (F k) μ := fun k =>
    Integrable.of_bound ((continuous_ofReal.pow k).div_const _).aestronglyMeasurable _
      (hbound k)
  have hgeom : Summable fun k : ℕ => μ.real univ * (R ^ k / ‖z‖ ^ (k + 1)) := by
    refine Summable.mul_left _ ?_
    refine ((summable_geometric_of_lt_one (div_nonneg hR0 hzn.le)
      ((div_lt_one hzn).2 hz)).mul_left ‖z‖⁻¹).congr fun k => ?_
    rw [div_pow, pow_succ]
    field_simp
  have hsum : Summable fun k => ∫ x, ‖F k x‖ ∂μ := by
    refine hgeom.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) fun k => ?_
    calc ∫ x, ‖F k x‖ ∂μ ≤ ∫ _, R ^ k / ‖z‖ ^ (k + 1) ∂μ :=
          integral_mono_ae (hint k).norm (integrable_const _) (hbound k)
      _ = μ.real univ * (R ^ k / ‖z‖ ^ (k + 1)) := by rw [integral_const, smul_eq_mul]
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  convert h using 1
  · funext k
    rw [hF, integral_div, ← integral_complex_ofReal]
    push_cast
    rfl
  · rw [cauchyTransform]
    refine integral_congr_ae (hR.mono fun x hx => ?_)
    have hxz : ‖(x : ℂ) / z‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_lt_one hzn]
      linarith
    have hg := (hasSum_geometric_of_norm_lt_one hxz).mul_left z⁻¹
    refine (HasSum.tsum_eq ?_).symm
    convert hg using 1
    · funext k
      simp only [hF]
      rw [div_pow, pow_succ]
      field_simp
    · rw [← mul_inv, mul_sub, mul_one, mul_div_cancel₀ _ hz0]

/-- **Real boundary values across a gap.**  If `μ` gives `(c, d)` zero mass, then at each
`y ∈ (c, d)` the Cauchy transform is continuous with the real value `∫ (y - x)⁻¹ dμ(x)`. -/
theorem tendsto_cauchyTransform_of_measure_Ioo_eq_zero [IsFiniteMeasure μ] {c d y : ℝ}
    (h : μ (Ioo c d) = 0) (hy : y ∈ Ioo c d) :
    Tendsto (cauchyTransform μ) (𝓝 (y : ℂ)) (𝓝 ((∫ x, (y - x)⁻¹ ∂μ : ℝ) : ℂ)) := by
  rw [← cauchyTransform_ofReal]
  exact (analyticAt_cauchyTransform (ofReal_notMem_image_support
    (notMem_support_of_measure_Ioo_eq_zero h hy))).continuousAt.tendsto

end MeasureTheory
