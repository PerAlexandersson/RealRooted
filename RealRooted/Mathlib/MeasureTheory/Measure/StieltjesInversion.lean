/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Mathlib.MeasureTheory.Measure.CauchyTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ExtendFrom

/-!
# Stieltjes inversion for the Cauchy transform

For a finite measure `μ` on `ℝ` with Cauchy transform `G z = ∫ 1 / (z - x) dμ(x)`
(`cauchyTransform`), the Stieltjes–Perron inversion formula recovers `μ` from the boundary
values of `G` on the real axis.  This file proves it on an open interval `(c, d)` to which `G`
extends continuously from the upper half-plane, in the form used in RealRooted issue #2114, §4
(with the sign convention of the issue, `Im G < 0` on the upper half-plane).

* `im_cauchyTransform_ofReal_add`: `Im G(x + i ε) = -ε ∫ ((x - t)² + ε²)⁻¹ dμ(t)`;
* `measure_singleton_eq_zero_of_tendsto`: if `G` has a finite limit at a real point `x` from
  the upper half-plane, then `μ` has no atom at `x`;
* `im_nonpos_of_tendsto`: such a boundary value lies in the closed lower half-plane;
* `measureReal_Ioc_eq_integral_im` (**Stieltjes inversion**): if `G(z) → g(x)` as `z → x`
  from the upper half-plane for every `x ∈ (c, d)`, then
  `μ (a, b] = -(1 / π) ∫_a^b Im g(x) dx` for `c < a ≤ b < d`;
* `intervalIntegrable_im_of_tendsto`, `restrict_Ioc_eq_withDensity`: under the same hypothesis
  `Im g` is integrable on compact subintervals and `μ` restricted to `(a, b]` is
  `-(1 / π) Im g` times Lebesgue measure (absolute continuity on `(c, d)`);
* `cauchyDensity`, `cauchyDensity_eq`, `cauchyDensity_nonneg`,
  `measureReal_Ioc_eq_integral_cauchyDensity`: the density `-(1 / π) Im G(x + i0)`, defined
  through `limUnder`, and the inversion formula for it.

## Proof

With the Poisson kernel, `-(1 / π) Im G(x + i ε) = ∫ ε / (π ((x - t)² + ε²)) dμ(t)`, and by
Fubini `-∫_a^b Im G(x + i ε) dx = ∫ (arctan ((b - t) / ε) - arctan ((a - t) / ε)) dμ(t)`.  As
`ε ↓ 0` the integrand tends to `π` on `(a, b)` and to `0` off `[a, b]`, and it is bounded by
`π`.  The endpoints carry no mass (a finite boundary value excludes atoms, since
`-ε Im G(x + i ε) ≥ μ {x}`), so dominated convergence gives `π μ (a, b)`.  On the other side,
`extendFrom` turns the boundary limits into a continuous function on the compact box
`[a, b] × [0, 1]`; it bounds `Im G(x + i ε)` uniformly, and dominated convergence in `x` gives
`∫_a^b Im g(x) dx`.
-/

public section

open Complex Filter Topology Set
open scoped Real

namespace MeasureTheory

variable {μ : Measure ℝ}

/-- `Im G(x + i ε) = -ε ∫ ((x - t)² + ε²)⁻¹ dμ(t)` for `ε ≠ 0`. -/
theorem im_cauchyTransform_ofReal_add [IsFiniteMeasure μ] (x : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (cauchyTransform μ (x + ε * I)).im = -ε * ∫ t, ((x - t) ^ 2 + ε ^ 2)⁻¹ ∂μ := by
  have hz : ((x : ℂ) + ε * I).im = ε := by simp
  rw [im_cauchyTransform (by rw [hz]; exact hε), hz]
  congr 2
  funext t
  congr 1
  rw [normSq_apply]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
  ring

/-- The kernel `t ↦ ((x - t)² + ε²)⁻¹` is integrable for `ε ≠ 0`. -/
private lemma integrable_inv_sq_add [IsFiniteMeasure μ] (x : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun t => ((x - t) ^ 2 + ε ^ 2)⁻¹) μ := by
  have hpos : ∀ t : ℝ, 0 < (x - t) ^ 2 + ε ^ 2 := fun t => by positivity
  refine Integrable.of_bound ((Continuous.inv₀ (by fun_prop) fun t => (hpos t).ne')
    |>.aestronglyMeasurable) (ε ^ 2)⁻¹ (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.2 (hpos t).le)]
  exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

/-- `x + i ε → x` within the upper half-plane as `ε ↓ 0`. -/
private lemma tendsto_ofReal_add_mul_I (x : ℝ) :
    Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => ?_⟩
  · have : Continuous fun ε : ℝ => (x : ℂ) + ε * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · simpa using hε

/-- `G` is analytic at every nonreal point. -/
private lemma analyticAt_cauchyTransform_of_im [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    AnalyticAt ℂ (cauchyTransform μ) z :=
  analyticAt_cauchyTransform (notMem_image_support_of_im_ne_zero hz)

/-- `x ↦ G(x + i ε)` is continuous for `ε ≠ 0`. -/
private lemma continuous_cauchyTransform_add [IsFiniteMeasure μ] {ε : ℝ} (hε : ε ≠ 0) :
    Continuous fun x : ℝ => cauchyTransform μ (x + ε * I) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hz : ((x : ℂ) + ε * I).im ≠ 0 := by simpa using hε
  exact (analyticAt_cauchyTransform_of_im hz).continuousAt.comp (f := fun x : ℝ => (x : ℂ) + ε * I)
    (by fun_prop)

/-- **No atoms where `G` has a boundary value.**  If `G(z)` has a finite limit as `z → x`
within the upper half-plane, then `μ {x} = 0`: indeed `μ {x} ≤ -ε Im G(x + i ε) → 0`. -/
theorem measure_singleton_eq_zero_of_tendsto [IsFiniteMeasure μ] {x : ℝ} {L : ℂ}
    (h : Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L)) : μ {x} = 0 := by
  have him : Tendsto (fun ε : ℝ => ε * (cauchyTransform μ (x + ε * I)).im) (𝓝[>] 0)
      (𝓝 (0 * L.im)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul
      ((continuous_im.tendsto L).comp (h.comp (tendsto_ofReal_add_mul_I x)))
  rw [zero_mul] at him
  have hle : μ.real {x} ≤ 0 := by
    have h' := him.neg
    rw [neg_zero] at h'
    refine ge_of_tendsto h' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint := integrable_inv_sq_add (μ := μ) x hε.ne'
    have hset := setIntegral_le_integral (s := {x}) hint
      (ae_of_all _ fun t => inv_nonneg.2 (by positivity))
    rw [integral_singleton, sub_self, smul_eq_mul] at hset
    rw [im_cauchyTransform_ofReal_add x hε.ne']
    have hε2 : 0 < ε ^ 2 := by positivity
    have h0 : (0 : ℝ) ^ 2 + ε ^ 2 = ε ^ 2 := by ring
    rw [h0] at hset
    have := mul_le_mul_of_nonneg_left hset hε2.le
    rw [mul_comm (μ.real {x}), ← mul_assoc, mul_inv_cancel₀ hε2.ne', one_mul] at this
    nlinarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hle measureReal_nonneg)

/-- The Poisson kernel integrates to a difference of arctangents:
`∫_a^b ε ((x - t)² + ε²)⁻¹ dx = arctan ((b - t) / ε) - arctan ((a - t) / ε)`. -/
private lemma integral_poisson {ε : ℝ} (hε : 0 < ε) (t a b : ℝ) :
    ∫ x in a..b, ε * ((x - t) ^ 2 + ε ^ 2)⁻¹ =
      Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε) := by
  have hpos : ∀ x : ℝ, 0 < (x - t) ^ 2 + ε ^ 2 := fun x => by positivity
  have hc : Continuous fun x : ℝ => ε * ((x - t) ^ 2 + ε ^ 2)⁻¹ :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => (hpos x).ne')
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan ((x - t) / ε))
    (fun x _ => ?_) (hc.intervalIntegrable _ _)
  have h : HasDerivAt (fun x => Real.arctan ((x - t) / ε)) _ x :=
    (((hasDerivAt_id' x).sub_const t).div_const ε).arctan
  refine h.congr_deriv ?_
  have := (hpos x).ne'
  field_simp
  ring

/-- `arctan (c / ε) → π / 2` as `ε ↓ 0`, for `c > 0`. -/
private lemma tendsto_arctan_div_of_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε => Real.arctan (c / ε)) (𝓝[>] 0) (𝓝 (π / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr fun ε => (div_eq_mul_inv c ε).symm)

/-- `arctan (c / ε) → -π / 2` as `ε ↓ 0`, for `c < 0`. -/
private lemma tendsto_arctan_div_of_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun ε => Real.arctan (c / ε)) (𝓝[>] 0) (𝓝 (-(π / 2))) :=
  (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hc).congr fun ε =>
      (div_eq_mul_inv c ε).symm)

/-- Off the endpoints, `arctan ((b - t) / ε) - arctan ((a - t) / ε)` tends to `π` on `(a, b)`
and to `0` off `[a, b]`. -/
private lemma tendsto_arctan_sub {a b t : ℝ} (hab : a < b) (ha : t ≠ a) (hb : t ≠ b) :
    Tendsto (fun ε => Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) (𝓝[>] 0)
      (𝓝 ((Ioo a b).indicator (fun _ => π) t)) := by
  rcases lt_or_gt_of_ne ha with hta | hta
  · have hb' : t < b ∨ b < t := lt_or_gt_of_ne hb
    rw [indicator_of_notMem fun h : t ∈ Ioo a b => absurd h.1 (not_lt.2 hta.le)]
    rcases hb' with htb | htb
    · simpa using (tendsto_arctan_div_of_pos (sub_pos.2 htb)).sub
        (tendsto_arctan_div_of_pos (sub_pos.2 hta))
    · exact absurd (htb.trans hta) (not_lt.2 hab.le)
  · rcases lt_or_gt_of_ne hb with htb | htb
    · rw [indicator_of_mem (show t ∈ Ioo a b from ⟨hta, htb⟩)]
      have h := (tendsto_arctan_div_of_pos (sub_pos.2 htb)).sub
        (tendsto_arctan_div_of_neg (sub_neg.2 hta))
      rwa [sub_neg_eq_add, add_halves] at h
    · rw [indicator_of_notMem fun h : t ∈ Ioo a b => absurd h.2 (not_lt.2 htb.le)]
      simpa using (tendsto_arctan_div_of_neg (sub_neg.2 htb)).sub
        (tendsto_arctan_div_of_neg (sub_neg.2 hta))

/-- **Fubini for the Poisson kernel.**  For `ε > 0` and `a ≤ b`,
`∫_a^b Im G(x + i ε) dx = -∫ (arctan ((b - t) / ε) - arctan ((a - t) / ε)) dμ(t)`. -/
private lemma integral_im_cauchyTransform [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, (cauchyTransform μ (x + ε * I)).im =
      -∫ t, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂μ := by
  have hpos : ∀ x t : ℝ, 0 < (x - t) ^ 2 + ε ^ 2 := fun x t => by positivity
  have hint : Integrable (Function.uncurry fun x t : ℝ => ε * ((x - t) ^ 2 + ε ^ 2)⁻¹)
      ((volume.restrict (Ioc a b)).prod μ) := by
    have hc : Continuous fun p : ℝ × ℝ => ε * ((p.1 - p.2) ^ 2 + ε ^ 2)⁻¹ :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop) fun p => (hpos p.1 p.2).ne')
    refine Integrable.of_bound hc.aestronglyMeasurable ε⁻¹ (ae_of_all _ fun p => ?_)
    change ‖ε * ((p.1 - p.2) ^ 2 + ε ^ 2)⁻¹‖ ≤ ε⁻¹
    rw [Real.norm_of_nonneg (mul_nonneg hε.le (inv_nonneg.2 (hpos _ _).le))]
    calc ε * ((p.1 - p.2) ^ 2 + ε ^ 2)⁻¹ ≤ ε * (ε ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (le_add_of_nonneg_left (sq_nonneg _))) hε.le
      _ = ε⁻¹ := by field_simp
  calc ∫ x in a..b, (cauchyTransform μ (x + ε * I)).im
      = -∫ x in a..b, ∫ t, ε * ((x - t) ^ 2 + ε ^ 2)⁻¹ ∂μ := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        funext x
        rw [im_cauchyTransform_ofReal_add x hε.ne', integral_const_mul]
        ring
    _ = -∫ t, (∫ x in a..b, ε * ((x - t) ^ 2 + ε ^ 2)⁻¹) ∂μ := by
        congr 1
        simp_rw [intervalIntegral.integral_of_le hab]
        exact integral_integral_swap hint
    _ = _ := by
        rw [neg_inj]
        exact integral_congr_ae (ae_of_all _ fun t => integral_poisson hε t a b)

/-- **Uniform bound near the axis.**  If `G` has boundary values from the upper half-plane at
every point of `[a, b]`, then `G(x + i ε)` is bounded for `x ∈ [a, b]` and `0 < ε ≤ 1`. -/
private lemma exists_bound_of_tendsto [IsFiniteMeasure μ] {g : ℝ → ℂ} {a b : ℝ}
    (hg : ∀ x ∈ Icc a b,
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (g x))) :
    ∃ C, ∀ x ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) 1, ‖cauchyTransform μ (x + ε * I)‖ ≤ C := by
  set A : Set ℂ := {z : ℂ | 0 < z.im} with hA
  have hcont : ∀ z ∈ A, Tendsto (cauchyTransform μ) (𝓝[A] z) (𝓝 (cauchyTransform μ z)) :=
    fun z hz => (analyticAt_cauchyTransform_of_im (ne_of_gt hz)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hB : Icc a b ×ℂ Icc 0 1 ⊆ closure A := by
    rw [hA, closure_setOfPred_lt_im]
    exact fun z hz => (mem_reProdIm.1 hz).2.1
  have hlim : ∀ z ∈ Icc a b ×ℂ Icc 0 1, ∃ y, Tendsto (cauchyTransform μ) (𝓝[A] z) (𝓝 y) := by
    intro z hz
    obtain ⟨hre, him⟩ := mem_reProdIm.1 hz
    rcases him.1.eq_or_lt with h0 | h0
    · have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
      rw [hz']
      exact ⟨_, hg _ hre⟩
    · exact ⟨_, hcont z h0⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_extendFrom hB hlim)
  refine ⟨C, fun x hx ε hε => ?_⟩
  have hzA : (x : ℂ) + ε * I ∈ A := by simpa [hA] using hε.1
  rw [← extendFrom_eq (subset_closure hzA) (hcont _ hzA)]
  exact hC _ (mem_reProdIm.2 ⟨by simpa using hx, by simpa using ⟨hε.1.le, hε.2⟩⟩)

/-- **Stieltjes inversion (RealRooted issue #2114, §4).**  Let `μ` be a finite measure on `ℝ`
whose Cauchy transform `G` has boundary values `g x = lim G(z)` as `z → x` within the upper
half-plane, for every `x` in an open interval `(c, d)`.  Then on `(c, d)` the measure `μ` has
density `-(1 / π) Im g`: `μ (a, b] = -(1 / π) ∫_a^b Im g(x) dx` for `c < a ≤ b < d`. -/
theorem measureReal_Ioc_eq_integral_im [IsFiniteMeasure μ] {c d : ℝ} {g : ℝ → ℂ}
    (hg : ∀ x ∈ Ioo c d,
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (g x)))
    {a b : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    μ.real (Ioc a b) = -π⁻¹ * ∫ x in a..b, (g x).im := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hsub : Icc a b ⊆ Ioo c d := Icc_subset_Ioo hca hbd
  have hatom : ∀ x ∈ Icc a b, μ {x} = 0 := fun x hx =>
    measure_singleton_eq_zero_of_tendsto (hg x (hsub hx))
  obtain ⟨C, hC⟩ := exists_bound_of_tendsto fun x hx => hg x (hsub hx)
  have h1 : Tendsto (fun ε : ℝ => ∫ x in a..b, (cauchyTransform μ (x + ε * I)).im) (𝓝[>] 0)
      (𝓝 (∫ x in a..b, (g x).im)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (continuous_im.comp (continuous_cauchyTransform_add hε.ne')).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with ε (hε : 0 < ε) hε1
      refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le hab.le] at hx
      exact (abs_im_le_norm _).trans (hC x ⟨hx.1.le, hx.2⟩ ε ⟨hε, hε1.2⟩)
    · refine ae_of_all _ fun x hx => ?_
      rw [uIoc_of_le hab.le] at hx
      exact (continuous_im.tendsto _).comp
        ((hg x (hsub ⟨hx.1.le, hx.2⟩)).comp (tendsto_ofReal_add_mul_I x))
  have hne : ∀ y ∈ Icc a b, ∀ᵐ t ∂μ, t ≠ y := fun y hy =>
    (measure_eq_zero_iff_ae_notMem.1 (hatom y hy)).mono fun t ht => ht
  have h3 : Tendsto (fun ε => ∫ t, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ t, (Ioo a b).indicator (fun _ => π) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => π) ?_ ?_
      (integrable_const π) ?_
    · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
      exact (Real.continuous_arctan.comp (by fun_prop)).sub
        (Real.continuous_arctan.comp (by fun_prop))
    · refine Eventually.of_forall fun ε => ae_of_all _ fun t => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ((b - t) / ε),
        Real.arctan_lt_pi_div_two ((b - t) / ε), Real.neg_pi_div_two_lt_arctan ((a - t) / ε),
        Real.arctan_lt_pi_div_two ((a - t) / ε)]
    · filter_upwards [hne a ⟨le_rfl, hab.le⟩, hne b ⟨hab.le, le_rfl⟩] with t hta htb
      exact tendsto_arctan_sub hab hta htb
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul] at h3
  have h13 : Tendsto (fun ε => -∫ t, (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x in a..b, (g x).im)) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact integral_im_cauchyTransform hε hab.le
  have h4 := tendsto_nhds_unique h13 h3.neg
  have hIoc : μ.real (Ioc a b) = μ.real (Ioo a b) := by
    rw [← Ioo_union_right hab, measureReal_union
      (disjoint_singleton_right.2 fun h : b ∈ Ioo a b => h.2.false) (measurableSet_singleton b),
      measureReal_def μ {b}, hatom b ⟨hab.le, le_rfl⟩, ENNReal.toReal_zero, add_zero]
  rw [hIoc, h4]
  field_simp


/-- The filter of approach to a real point from the upper half-plane is nontrivial. -/
private lemma neBot_nhdsWithin_upper (x : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot :=
  (tendsto_ofReal_add_mul_I x).neBot

/-- **Boundary values lie in the closed lower half-plane.**  A limit of `G` at a real point
from the upper half-plane has nonpositive imaginary part. -/
theorem im_nonpos_of_tendsto [IsFiniteMeasure μ] {x : ℝ} {L : ℂ}
    (h : Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L)) : L.im ≤ 0 := by
  refine le_of_tendsto ((continuous_im.tendsto L).comp (h.comp (tendsto_ofReal_add_mul_I x)))
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  change (cauchyTransform μ (x + ε * I)).im ≤ 0
  rw [im_cauchyTransform_ofReal_add x hε.ne']
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (integral_nonneg fun t => inv_nonneg.2 (by positivity))

/-- The density `-(1 / π) Im G(x + i0)` of `μ` at `x ∈ ℝ`, where `G(x + i0)` is the limit of the
Cauchy transform `G = cauchyTransform μ` at `x` from the upper half-plane (`limUnder`; a junk
value where this limit does not exist).  By Stieltjes inversion it is a density of `μ` on every
open interval where these limits exist (`measureReal_Ioc_eq_integral_cauchyDensity`). -/
noncomputable def cauchyDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -π⁻¹ * (limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (cauchyTransform μ)).im

/-- Where `G(z) → L` as `z → x` from the upper half-plane, `cauchyDensity μ x = -(1 / π) Im L`. -/
theorem cauchyDensity_eq {x : ℝ} {L : ℂ}
    (h : Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L)) :
    cauchyDensity μ x = -π⁻¹ * L.im := by
  have := neBot_nhdsWithin_upper x
  rw [cauchyDensity, h.limUnder_eq]

/-- The density is nonnegative where the boundary value of `G` exists. -/
theorem cauchyDensity_nonneg [IsFiniteMeasure μ] {x : ℝ} {L : ℂ}
    (h : Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L)) :
    0 ≤ cauchyDensity μ x := by
  rw [cauchyDensity_eq h]
  have := im_nonpos_of_tendsto h
  have := Real.pi_pos
  have : 0 ≤ -L.im * π⁻¹ := mul_nonneg (by linarith) (by positivity)
  linarith

/-- **Stieltjes inversion with the density `cauchyDensity` (RealRooted issue #2114, §4).**  If
the Cauchy transform of a finite measure `μ` has a limit from the upper half-plane at every point
of `(c, d)`, then `μ (a, b] = ∫_a^b cauchyDensity μ x dx` for `c < a ≤ b < d`. -/
theorem measureReal_Ioc_eq_integral_cauchyDensity [IsFiniteMeasure μ] {c d : ℝ}
    (hg : ∀ x ∈ Ioo c d,
      ∃ L, Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L))
    {a b : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    μ.real (Ioc a b) = ∫ x in a..b, cauchyDensity μ x := by
  rw [measureReal_Ioc_eq_integral_im
      (g := fun x => limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (cauchyTransform μ))
      (fun x hx => tendsto_nhds_limUnder (hg x hx)) hca hab hbd,
    ← intervalIntegral.integral_const_mul]
  rfl


/-- **The boundary values are integrable.**  If `G` has boundary values `g` from the upper
half-plane on `(c, d)`, then `Im g` is interval integrable on every `[a, b] ⊆ (c, d)`: it is
bounded there (`exists_bound_of_tendsto`) and a pointwise limit of continuous functions. -/
theorem intervalIntegrable_im_of_tendsto [IsFiniteMeasure μ] {c d : ℝ} {g : ℝ → ℂ}
    (hg : ∀ x ∈ Ioo c d,
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (g x)))
    {a b : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    IntervalIntegrable (fun x => (g x).im) volume a b := by
  have hsub : Icc a b ⊆ Ioo c d := Icc_subset_Ioo hca hbd
  obtain ⟨C, hC⟩ := exists_bound_of_tendsto fun x hx => hg x (hsub hx)
  have hgC : ∀ x ∈ Icc a b, ‖g x‖ ≤ C := fun x hx =>
    le_of_tendsto ((hg x (hsub hx)).comp (tendsto_ofReal_add_mul_I x)).norm (by
      filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT one_pos] with ε (hε : 0 < ε) hε1
      exact hC x hx ε ⟨hε, hε1.2⟩)
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Nat.one_div_pos_of_nat⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      (abs_im_le_norm _).trans (hgC x (Ioc_subset_Icc_self hx)))
  refine continuous_im.comp_aestronglyMeasurable (aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (x : ℝ) => cauchyTransform μ (x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I))
    (fun n => (continuous_cauchyTransform_add
      (one_div_pos.2 (by positivity : (0 : ℝ) < n + 1)).ne').aestronglyMeasurable) ?_)
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
    (hg x (hsub (Ioc_subset_Icc_self hx))).comp ((tendsto_ofReal_add_mul_I x).comp hn)

/-- **Absolute continuity (RealRooted issue #2114, §4).**  If `G` has boundary values `g` from
the upper half-plane on `(c, d)`, then on every `(a, b]` with `c < a`, `b < d` the measure `μ` is
`-(1 / π) Im g` times Lebesgue measure. -/
theorem restrict_Ioc_eq_withDensity [IsFiniteMeasure μ] {c d : ℝ} {g : ℝ → ℂ}
    (hg : ∀ x ∈ Ioo c d,
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (g x)))
    {a b : ℝ} (hca : c < a) (hbd : b < d) :
    μ.restrict (Ioc a b) =
      (volume.restrict (Ioc a b)).withDensity fun x => ENNReal.ofReal (-π⁻¹ * (g x).im) := by
  refine Measure.ext_of_Ioc _ _ fun p q _ => ?_
  rw [Measure.restrict_apply measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
  rcases le_or_gt (max p a) (min q b) with hpq | hpq
  · have hca' : c < max p a := hca.trans_le (le_max_right _ _)
    have hbd' : min q b < d := (min_le_right _ _).trans_lt hbd
    have hint : IntegrableOn (fun x => -π⁻¹ * (g x).im) (Ioc (max p a) (min q b)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).1
        (intervalIntegrable_im_of_tendsto hg hca' hpq hbd')).const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (max p a) (min q b))] fun x => -π⁻¹ * (g x).im :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        have hx' : x ∈ Ioo c d := ⟨hca'.trans hx.1, hx.2.trans_lt hbd'⟩
        have h1 := im_nonpos_of_tendsto (hg x hx')
        have h2 : 0 ≤ -(g x).im * π⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 Real.pi_pos.le)
        change 0 ≤ -π⁻¹ * (g x).im
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hpq,
      intervalIntegral.integral_const_mul, ← measureReal_Ioc_eq_integral_im hg hca' hpq hbd',
      ofReal_measureReal]
  · rw [Ioc_eq_empty (not_lt.2 hpq.le), measure_empty, Measure.restrict_empty,
      lintegral_zero_measure]

end MeasureTheory
