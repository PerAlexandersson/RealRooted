/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitDensity
import all RealRooted.Mathlib.MeasureTheory.Measure.StieltjesInversion
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The limiting root measure of a quadratic differential orbit is absolutely continuous

For `ρ > 2` and `0 ≤ γ` the empirical root measures of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` converge weakly to a probability measure `μ_ρ`
on `[0, b(ρ)]` with moments `m_k = quadraticOrbitLimitMoment ρ k`.  `QuadraticOrbitDensity`
proves the Stieltjes inversion formula `μ (c, d] = ∫_c^d f` with the density
`f = cauchyDensity μ = -(1 / π) Im G(y + i0)` for `0 < c ≤ d < b(ρ)`, together with the edge
asymptotics of RealRooted issue #2114, §4.  This file extends the inversion formula up to and
across the endpoints, so that `μ_ρ` is absolutely continuous with density `f` on all of `ℝ`.

* `MeasureTheory.cauchyDensity_eq_zero_of_measure_Ioo_eq_zero`,
  `MeasureTheory.cauchyDensity_eq_zero_of_notMem_Icc`: the density vanishes across a gap, in
  particular off `[c, d]` for a measure living on `[c, d]`;
* `MeasureTheory.aestronglyMeasurable_cauchyDensity`: the density is almost everywhere strongly
  measurable as soon as `G` has boundary values almost everywhere;
* `eq_withDensity_cauchyDensity_of_quadraticOrbit`: `μ = volume.withDensity f` for every
  probability measure `μ` on `[0, b(ρ)]` with the moments `m_k`, and
  `absolutelyContinuous_of_quadraticOrbit`: `μ ≪ volume`;
* `integrable_cauchyDensity_of_quadraticOrbit`: `f` is integrable on `ℝ` (in particular near
  the edge singularity `1 / (π √(h y))` at `0`);
* `measureReal_eq_setIntegral_of_quadraticOrbit`: `μ s = ∫_s f` for every measurable `s`;
* `measureReal_Icc_eq_integral_of_quadraticOrbit`, `measureReal_Icc_zero_eq_integral`,
  `measureReal_Icc_endpoint_eq_integral`: `μ [c, d] = ∫_c^d f`, in particular
  `μ [0, c] = ∫_0^c f` and `μ [c, b] = ∫_c^b f`;
* `IsQuadraticDifferentialOrbit.limit_eq_withDensity`: the same for every weak limit of the
  empirical root measures.

## Proof

Write `(0, b) = ⋃ₙ (b / (n + 2), b - b / (n + 2)]`.  On each of these intervals `μ` and
`volume.withDensity f` agree (`restrict_Ioc_eq_withDensity`), hence they agree on `(0, b)`
(`Measure.restrict_iUnion_congr`); no integrability of the edge singularities is needed for
this.  The complement of `(0, b)` is `μ`-null, because `μ` lives on `[0, b]` and has no atoms
at `0` and `b` (`QuadraticOrbitEdges`), and it is null for `volume.withDensity f`, because `f`
vanishes off `[0, b]` (there `G` is analytic and real on the real axis).  Integrability of `f`
follows: it is almost everywhere a limit of the continuous functions
`y ↦ -(1 / π) Im G(y + i / (n + 1))`, nonnegative, and `∫⁻ f = μ ℝ = 1`.
-/

public section

open Complex Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace MeasureTheory

variable {μ ν : Measure ℝ}

/-- **The density vanishes across a gap.**  If a finite measure `μ` gives `(c, d)` zero mass,
then `cauchyDensity μ y = 0` for `y ∈ (c, d)`: there `G` is continuous with a real value. -/
theorem cauchyDensity_eq_zero_of_measure_Ioo_eq_zero [IsFiniteMeasure μ] {c d y : ℝ}
    (h : μ (Ioo c d) = 0) (hy : y ∈ Ioo c d) : cauchyDensity μ y = 0 := by
  rw [cauchyDensity_eq ((tendsto_cauchyTransform_of_measure_Ioo_eq_zero h hy).mono_left
    nhdsWithin_le_nhds), ofReal_im, mul_zero]

/-- Off the interval `[c, d]` carrying `μ`, the Cauchy transform has a real boundary value. -/
private lemma tendsto_of_notMem_Icc [IsFiniteMeasure μ] {c d y : ℝ} (h : μ (Icc c d)ᶜ = 0)
    (hy : y ∉ Icc c d) :
    Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))
      (𝓝 ((∫ x, (y - x)⁻¹ ∂μ : ℝ) : ℂ)) := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hy | hy
  · exact (tendsto_cauchyTransform_of_measure_Ioo_eq_zero (c := y - 1) (d := c)
      (measure_mono_null (t := (Icc c d)ᶜ)
        (fun x hx (hx' : x ∈ Icc c d) => (not_le.2 hx.2) hx'.1) h)
      ⟨by linarith, hy⟩).mono_left nhdsWithin_le_nhds
  · exact (tendsto_cauchyTransform_of_measure_Ioo_eq_zero (c := d) (d := y + 1)
      (measure_mono_null (t := (Icc c d)ᶜ)
        (fun x hx (hx' : x ∈ Icc c d) => (not_le.2 hx.1) hx'.2) h)
      ⟨hy, by linarith⟩).mono_left nhdsWithin_le_nhds

/-- **The density vanishes off the support interval.**  If a finite measure `μ` lives on
`[c, d]`, then `cauchyDensity μ y = 0` for `y ∉ [c, d]`. -/
theorem cauchyDensity_eq_zero_of_notMem_Icc [IsFiniteMeasure μ] {c d y : ℝ}
    (h : μ (Icc c d)ᶜ = 0) (hy : y ∉ Icc c d) : cauchyDensity μ y = 0 := by
  rw [cauchyDensity_eq (tendsto_of_notMem_Icc h hy), ofReal_im, mul_zero]

/-- **Measurability of the density.**  If the Cauchy transform of a finite measure `μ` has a
limit from the upper half-plane at `ν`-almost every real point, then `cauchyDensity μ` is
`ν`-almost everywhere strongly measurable: it is the almost everywhere limit of the continuous
functions `x ↦ -(1 / π) Im G(x + i / (n + 1))`. -/
theorem aestronglyMeasurable_cauchyDensity [IsFiniteMeasure μ]
    (h : ∀ᵐ (x : ℝ) ∂ν, ∃ L, Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 L)) :
    AEStronglyMeasurable (cauchyDensity μ) ν := by
  have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Nat.one_div_pos_of_nat⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) (x : ℝ) =>
      -π⁻¹ * (cauchyTransform μ (x + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I)).im)
    (fun n => (continuous_const.mul (continuous_im.comp (continuous_cauchyTransform_add
      (one_div_pos.2 (by positivity : (0 : ℝ) < n + 1)).ne'))).aestronglyMeasurable) ?_
  filter_upwards [h] with x ⟨L, hL⟩
  rw [cauchyDensity_eq hL]
  exact ((continuous_im.tendsto _).comp (hL.comp ((tendsto_ofReal_add_mul_I x).comp hn))).const_mul
    (-π⁻¹)

end MeasureTheory

namespace RealRooted

variable {ρ : ℝ} {μ : Measure ℝ}

/-- `(0, b) = ⋃ₙ (b / (n + 2), b - b / (n + 2)]`. -/
private lemma Ioo_eq_iUnion {b : ℝ} (hb : 0 < b) :
    Ioo 0 b = ⋃ n : ℕ, Ioc (b / ((n : ℝ) + 2)) (b - b / ((n : ℝ) + 2)) := by
  ext y
  simp only [mem_Ioo, mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨hy0, hyb⟩
    have hm : 0 < min y (b - y) := lt_min hy0 (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (b / min y (b - y))
    rw [div_lt_iff₀ hm] at hn
    have hlt : b / ((n : ℝ) + 2) < min y (b - y) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact ⟨n, by linarith [min_le_left y (b - y)], by linarith [min_le_right y (b - y)]⟩
  · rintro ⟨n, h1, h2⟩
    have : 0 < b / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- Lebesgue-almost every point differs from `0` and `b(ρ)`. -/
private lemma ae_ne_zero_endpoint (ρ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 ∧ x ≠ quadraticOrbitEndpoint ρ := by
  filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := 0)),
    compl_mem_ae_iff.2 (Real.volume_singleton (a := quadraticOrbitEndpoint ρ))] with x h0 hb
  exact ⟨h0, hb⟩

/-- Off `{0, b(ρ)}` the Cauchy transform has a boundary value from the upper half-plane. -/
private lemma exists_tendsto_of_ne (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (h0 : y ≠ 0)
    (hb : y ≠ quadraticOrbitEndpoint ρ) :
    ∃ L, Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 L) := by
  by_cases hy : y ∈ Icc 0 (quadraticOrbitEndpoint ρ)
  · obtain ⟨u, -, -, h⟩ := exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom
      (lt_of_le_of_ne hy.1 h0.symm) (lt_of_le_of_ne hy.2 hb)
    exact ⟨u, h⟩
  · exact ⟨_, tendsto_of_notMem_Icc hsupp hy⟩

/-- The density is almost everywhere nonnegative. -/
private lemma ae_nonneg (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    0 ≤ᵐ[volume] cauchyDensity μ := by
  filter_upwards [ae_ne_zero_endpoint ρ] with x hx
  obtain ⟨L, hL⟩ := exists_tendsto_of_ne hρ hsupp hmom hx.1 hx.2
  exact cauchyDensity_nonneg hL

/-- The complement of `(0, b(ρ))` is `μ`-null (no atoms at the endpoints). -/
private lemma measure_compl_Ioo (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ (Ioo 0 (quadraticOrbitEndpoint ρ))ᶜ = 0 := by
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hsupp (measure_union_null
    (measure_singleton_zero_eq_zero hρ hsupp hmom)
    (measure_singleton_endpoint_eq_zero hρ hsupp hmom)))
  by_cases h : x ∈ Icc 0 (quadraticOrbitEndpoint ρ)
  · right
    rcases h.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm h.2 (not_lt.1 fun hb => hx ⟨h0, hb⟩))
  · exact Or.inl h

/-- On `(0, b(ρ))`, `μ` agrees with `volume.withDensity f`. -/
private lemma restrict_Ioo_eq (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ.restrict (Ioo 0 (quadraticOrbitEndpoint ρ)) =
      (volume.withDensity fun y => ENNReal.ofReal (cauchyDensity μ y)).restrict
        (Ioo 0 (quadraticOrbitEndpoint ρ)) := by
  rw [Ioo_eq_iUnion (quadraticOrbitEndpoint_pos hρ.le), Measure.restrict_iUnion_congr]
  intro n
  rw [restrict_withDensity measurableSet_Ioc]
  have hpos : 0 < quadraticOrbitEndpoint ρ / ((n : ℝ) + 2) := by
    have := quadraticOrbitEndpoint_pos hρ.le
    positivity
  have hlim : ∀ x ∈ Ioo 0 (quadraticOrbitEndpoint ρ), Tendsto (cauchyTransform μ)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (cauchyTransform μ))) := fun x hx =>
    tendsto_nhds_limUnder (exists_tendsto_of_ne hρ hsupp hmom hx.1.ne' hx.2.ne)
  rw [restrict_Ioc_eq_withDensity hlim hpos (by linarith)]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
  change _ = ENNReal.ofReal (cauchyDensity μ x)
  rw [cauchyDensity_eq (hlim x ⟨hpos.trans hx.1, by linarith [hx.2]⟩)]

/-- **The limiting root measure is absolutely continuous (issue #2114, §§3–4).**  For `ρ > 2`
and a probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`,
`μ = volume.withDensity f` on all of `ℝ`, where `f = cauchyDensity μ = -(1 / π) Im G(y + i0)`
(zero off `[0, b(ρ)]`, positive on `(0, b(ρ))`). -/
theorem eq_withDensity_cauchyDensity_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ = volume.withDensity fun y => ENNReal.ofReal (cauchyDensity μ y) := by
  set ν := volume.withDensity fun y => ENNReal.ofReal (cauchyDensity μ y) with hν
  have hνc : ν (Ioo 0 (quadraticOrbitEndpoint ρ))ᶜ = 0 := by
    rw [hν, withDensity_apply _ measurableSet_Ioo.compl]
    refine (lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo.compl).2 ?_)).trans
      lintegral_zero
    filter_upwards [ae_ne_zero_endpoint ρ] with x hx hxc
    rw [cauchyDensity_eq_zero_of_notMem_Icc hsupp fun h =>
      hxc ⟨lt_of_le_of_ne h.1 hx.1.symm, lt_of_le_of_ne h.2 hx.2⟩, ENNReal.ofReal_zero]
  calc μ = μ.restrict (Ioo 0 (quadraticOrbitEndpoint ρ)) :=
        (Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (measure_compl_Ioo hρ hsupp hmom))).symm
    _ = ν.restrict (Ioo 0 (quadraticOrbitEndpoint ρ)) := restrict_Ioo_eq hρ hsupp hmom
    _ = ν := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hνc)

/-- **Absolute continuity (issue #2114, §§3–4).**  For `ρ > 2`, a probability measure on
`[0, b(ρ)]` with the limiting moments `m_k` is absolutely continuous with respect to Lebesgue
measure. -/
theorem absolutelyContinuous_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) : μ ≪ volume := by
  rw [eq_withDensity_cauchyDensity_of_quadraticOrbit hρ hsupp hmom]
  exact withDensity_absolutelyContinuous _ _

/-- **The density is integrable (issue #2114, §4).**  For `ρ > 2` and a probability measure `μ`
on `[0, b(ρ)]` with the limiting moments `m_k`, `f = cauchyDensity μ` is integrable on `ℝ`; in
particular its edge singularity `f(y) ~ 1 / (π √(h y))` at `0` is integrable. -/
theorem integrable_cauchyDensity_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Integrable (cauchyDensity μ) := by
  refine ⟨aestronglyMeasurable_cauchyDensity ((ae_ne_zero_endpoint ρ).mono fun x hx =>
    exists_tendsto_of_ne hρ hsupp hmom hx.1 hx.2),
    (hasFiniteIntegral_iff_ofReal (ae_nonneg hρ hsupp hmom)).2 ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← eq_withDensity_cauchyDensity_of_quadraticOrbit hρ hsupp hmom]
  exact measure_lt_top μ univ

/-- **Stieltjes inversion on all of `ℝ` (issue #2114, §4).**  For `ρ > 2`, a probability measure
`μ` on `[0, b(ρ)]` with the limiting moments `m_k` and every measurable `s ⊆ ℝ`,
`μ s = ∫_s f` with `f = cauchyDensity μ = -(1 / π) Im G(y + i0)`. -/
theorem measureReal_eq_setIntegral_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {s : Set ℝ}
    (hs : MeasurableSet s) : μ.real s = ∫ x in s, cauchyDensity μ x := by
  have hnn := ae_nonneg hρ hsupp hmom
  have h : μ s = ∫⁻ x in s, ENNReal.ofReal (cauchyDensity μ x) := by
    rw [← withDensity_apply (fun x => ENNReal.ofReal (cauchyDensity μ x)) hs,
      ← eq_withDensity_cauchyDensity_of_quadraticOrbit hρ hsupp hmom]
  rw [measureReal_def, h, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_cauchyDensity_of_quadraticOrbit hρ hsupp hmom).integrableOn
    (ae_restrict_of_ae hnn), ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hnn))]

/-- **Stieltjes inversion on closed intervals (issue #2114, §4).**  For `ρ > 2`, a probability
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `c ≤ d`,
`μ [c, d] = ∫_c^d f` with `f = cauchyDensity μ`. -/
theorem measureReal_Icc_eq_integral_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {c d : ℝ} (hcd : c ≤ d) :
    μ.real (Icc c d) = ∫ y in c..d, cauchyDensity μ y := by
  rw [measureReal_eq_setIntegral_of_quadraticOrbit hρ hsupp hmom measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hcd]

/-- **Inversion up to the lower edge (issue #2114, §4).**  For `ρ > 2`, a probability measure
`μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `0 ≤ c`, `μ [0, c] = ∫_0^c f` with
`f = cauchyDensity μ`. -/
theorem measureReal_Icc_zero_eq_integral (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {c : ℝ} (hc : 0 ≤ c) :
    μ.real (Icc 0 c) = ∫ y in 0..c, cauchyDensity μ y :=
  measureReal_Icc_eq_integral_of_quadraticOrbit hρ hsupp hmom hc

/-- **Inversion up to the upper edge (issue #2114, §4).**  For `ρ > 2`, a probability measure
`μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `c ≤ b(ρ)`, `μ [c, b(ρ)] = ∫_c^b f` with
`f = cauchyDensity μ`. -/
theorem measureReal_Icc_endpoint_eq_integral (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {c : ℝ}
    (hc : c ≤ quadraticOrbitEndpoint ρ) :
    μ.real (Icc c (quadraticOrbitEndpoint ρ)) =
      ∫ y in c..quadraticOrbitEndpoint ρ, cauchyDensity μ y :=
  measureReal_Icc_eq_integral_of_quadraticOrbit hρ hsupp hmom hc

/-! ### Weak limits of the empirical root measures -/

variable {P : ℕ → ℝ[X]} {γ : ℝ}

/-- **The limiting root measure has the density `f` on all of `ℝ` (issue #2114, §§3–4).**  For
`ρ > 2`, `0 ≤ γ` and ranks `m k → ∞`, every weak limit `μ` of the empirical root measures
satisfies `μ = volume.withDensity f` with the integrable density
`f = cauchyDensity μ = -(1 / π) Im G(y + i0)`, which vanishes off `[0, b(ρ)]`, and
`μ [c, d] = ∫_c^d f` for all `c ≤ d`. -/
theorem IsQuadraticDifferentialOrbit.limit_eq_withDensity
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 < ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) = volume.withDensity (fun y => ENNReal.ofReal (cauchyDensity μ y)) ∧
      Integrable (cauchyDensity μ) ∧
      (∀ y ∉ Icc 0 (quadraticOrbitEndpoint ρ), cauchyDensity μ y = 0) ∧
      ∀ c d, c ≤ d → (μ : Measure ℝ).real (Icc c d) = ∫ y in c..d, cauchyDensity μ y := by
  have hc := hP.limit_compl_Icc_endpoint hρ.le hγ ν hm hν hlim
  have hmom := hP.integral_pow_limit hρ.le hγ ν hm hν hlim
  exact ⟨eq_withDensity_cauchyDensity_of_quadraticOrbit hρ hc hmom,
    integrable_cauchyDensity_of_quadraticOrbit hρ hc hmom,
    fun _ hy => cauchyDensity_eq_zero_of_notMem_Icc hc hy,
    fun _ _ hcd => measureReal_Icc_eq_integral_of_quadraticOrbit hρ hc hmom hcd⟩

end RealRooted
