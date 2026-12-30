/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitEdges
public import RealRooted.Mathlib.MeasureTheory.Measure.StieltjesInversion
public import Mathlib.Topology.ExtendFrom
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import all RealRooted.Interlacing.QuadraticOrbitEdges
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Order.Compact

/-!
# The density of the limiting root measure of a quadratic differential orbit

For `ρ > 2` and `0 ≤ γ` the empirical root measures of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` converge weakly to a probability measure `μ_ρ`
with moments `m_k = quadraticOrbitLimitMoment ρ k` and support exactly `[0, b(ρ)]`
(`IsQuadraticDifferentialOrbit.tendsto_rootMeasure_support`).  RealRooted issue #2114, §4,
states that `μ_ρ` has a density with edge asymptotics `τ / (π √A) √(b - y)` at `b = b(ρ)` and
`1 / (π √(h y))` at `0`, where `τ = 1 / b(ρ)`, `A = quadraticOrbitEdgeCurvature ρ` and
`h = quadraticOrbitLowerEdgeConst ρ`.  This file proves this for every probability measure `μ`
on `[0, b(ρ)]` with the moments `m_k`, with the density
`cauchyDensity μ y = -(1 / π) Im G(y + i0)` of `StieltjesInversion`.

* `exists_tendsto_cauchyTransform_of_quadraticOrbit`: for `0 < y < b(ρ)` the Cauchy transform
  `G = cauchyTransform μ` extends continuously from the upper half-plane to `y`, with a boundary
  value `u` such that `Im u < 0` and `φ(u) = 1 / y` (`φ = quadraticOrbitComplexInverse ρ`);
* `continuousOn_extendFrom_cauchyTransform`: hence `G`, extended by these boundary values, is
  continuous on the union of the upper half-plane and `(0, b(ρ))`;
* `tendsto_cauchyTransform_endpoint`: `G(z) → a` as `z → b(ρ)` from the upper half-plane, where
  `a = quadraticOrbitCriticalPoint ρ`;
* `measureReal_Ioc_eq_integral_of_quadraticOrbit`: `μ (c, d] = ∫_c^d cauchyDensity μ` for
  `0 < c ≤ d < b(ρ)` (Stieltjes inversion);
* `cauchyDensity_pos_of_quadraticOrbit`: the density is positive on `(0, b(ρ))`;
* `tendsto_cauchyDensity_div_sqrt`: **upper edge**,
  `cauchyDensity μ y / √(b - y) → τ / (π √A)` as `y ↑ b`;
* `tendsto_sqrt_mul_cauchyDensity`: **lower edge**, `√y cauchyDensity μ y → 1 / (π √h)` as
  `y ↓ 0`;
* `IsQuadraticDifferentialOrbit.limit_density`: the same statements for every weak limit of the
  empirical root measures.

## Proof

By `quadraticOrbitComplexInverse_cauchyTransform`, `φ (G z) = 1 / z` on the upper half-plane,
where `G` takes values in the lower half-plane.  There `‖φ(u)‖ → ∞` as `u → ∞`, since
`φ(u) / u² → -h` (for `Im u < 0`, `κ H(u) = log ((1 - u / r₊) / (1 - u / r₋))`).  So at a real
point `y ≠ 0`, `G` is bounded near `y` and has a cluster value `u₀`; by continuity of `φ` on the
closed lower half-plane, `Im u₀ ≤ 0` and `φ(u₀) = 1 / y`.  The value `u₀` is an isolated solution
of `φ(u) = 1 / y` (otherwise `φ` would be constant on the lower half-plane by the identity
theorem, against `φ(0) = 0`).  The image under `G` of a small upper half-disc at `y` is
connected, meets every small disc around `u₀` and cannot cross its boundary circle, on which `φ`
stays away from `1 / y`; hence `G → u₀`.  For `0 < y < b(ρ)` the cluster value is not real, as
in the no-gap argument of `QuadraticOrbitFullSupport`; at `y = b(ρ)` it is the limit `a` of `G`
along the real axis from the right (`tendsto_integral_inv_sub_endpoint`).

Upper edge: `φ(a) = 1 / b`, `φ'(a) = 0` and `φ''(a) = -2 A`, so the mean value inequality gives
`(φ(u) - 1 / b) / (u - a)² → -A` as `u → a` in `ℂ`.  The boundary values `g(y) = G(y + i0)` tend
to `a` as `y ↑ b`, and `φ(g(y)) = 1 / y` gives `(g(y) - a)² / (b - y) → -τ² / A`.  Since
`Im g(y) < 0`, the square root branch is `(g(y) - a) / √(b - y) → -i τ / √A`.

Lower edge: `φ(g(y)) = 1 / y → ∞` forces `g(y) → ∞`, and `φ(u) / u² → -h` gives
`y g(y)² → -1 / h`, so `√y g(y) → -i / √h`.

The real-variable facts about `φ`, `edgeH` and the critical point are the private API of
`QuadraticOrbitEndpoint`, `QuadraticOrbitPringsheim`, `QuadraticOrbitFullSupport` and
`QuadraticOrbitEdges`, imported with `import all`.

The boundary value is the unique lower solution of `φ(u) = 1 / y` (`QuadraticOrbitLowerSolution`),
which exists without reference to a limit measure (`QuadraticOrbitLowerExistence`).
-/

public section

open Bornology Complex Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### The analytic inverse `φ` on the closed lower half-plane -/

/-- `φ(0) = 0`. -/
private lemma complexInverse_zero (ρ : ℝ) : quadraticOrbitComplexInverse ρ 0 = 0 := by
  simp [quadraticOrbitComplexInverse, quadraticOrbitLogPrimitive]

/-- `φ` is continuous on the closed lower half-plane. -/
private lemma continuousOn_complexInverse {ρ : ℝ} (hρ : 2 < ρ) :
    ContinuousOn (quadraticOrbitComplexInverse ρ) {u : ℂ | u.im ≤ 0} := by
  intro u hu
  rcases (show u.im ≤ 0 from hu).lt_or_eq with h | h
  · exact (analyticAt_quadraticOrbitComplexInverse hρ
      (Or.inr h.ne)).continuousAt.continuousWithinAt
  · have hu' : u = (u.re : ℂ) := Complex.ext rfl (by simp [h])
    rw [hu']
    exact continuousWithinAt_quadraticOrbitComplexInverse hρ u.re

/-- For `Im u < 0`, `κ H(u) = log ((1 - u / r₊) / (1 - u / r₋))`: both logarithms have
arguments in `(0, π)`. -/
private lemma logPrimitive_eq_log_div {ρ : ℝ} (hρ : 2 < ρ) {u : ℂ} (hu : u.im < 0) :
    quadraticOrbitLogPrimitive ρ u = log ((1 - u / (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) /
      (1 - u / (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ))) / (√(ρ ^ 2 - 4) : ℂ) := by
  obtain ⟨hm, hlt, -⟩ := rootFacts hρ
  have him : ∀ r : ℝ, 0 < r → 0 < (1 - u / (r : ℂ)).im := fun r hr => by
    simp only [sub_im, one_im, div_ofReal_im, zero_sub]
    exact neg_pos.2 (div_neg_of_neg_of_pos hu hr)
  set A := 1 - u / (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ) with hAdef
  set B := 1 - u / (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ) with hBdef
  have hA : 0 < A.im := him _ (hm.trans hlt)
  have hB : 0 < B.im := him _ hm
  have hA0 : A ≠ 0 := fun h => by rw [h, zero_im] at hA; exact lt_irrefl _ hA
  have hB0 : B ≠ 0 := fun h => by rw [h, zero_im] at hB; exact lt_irrefl _ hB
  have h1 := arg_nonneg_iff.2 hA.le
  have h2 := arg_lt_pi_iff.2 (Or.inr hA.ne')
  have h3 := arg_nonneg_iff.2 hB.le
  have h4 := arg_lt_pi_iff.2 (Or.inr hB.ne')
  have h : log A - log B = log (A / B) := by
    have hexp : exp (log A - log B) = A / B := by rw [exp_sub, exp_log hA0, exp_log hB0]
    rw [← hexp, log_exp] <;> rw [sub_im, log_im, log_im] <;> linarith
  rw [quadraticOrbitLogPrimitive, h]

/-- `H(u) → -h` as `u → ∞` in the lower half-plane. -/
private lemma tendsto_logPrimitive_cobounded {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (quadraticOrbitLogPrimitive ρ) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0})
      (𝓝 ((-quadraticOrbitLowerEdgeConst ρ : ℝ) : ℂ)) := by
  obtain ⟨hκ, -, hκρ⟩ := sqrt_facts hρ
  obtain ⟨hm, hlt, -⟩ := rootFacts hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  set rp := (ρ + κ) / 2 with hrp
  set rm := (ρ - κ) / 2 with hrm
  have hrp0 : 0 < rp := hm.trans hlt
  have hinv : Tendsto (fun u : ℂ => u⁻¹) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0}) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hratio : Tendsto (fun u : ℂ => (u⁻¹ - (rp : ℂ)⁻¹) / (u⁻¹ - (rm : ℂ)⁻¹))
      (cobounded ℂ ⊓ 𝓟 {u | u.im < 0}) (𝓝 ((rm / rp : ℝ) : ℂ)) := by
    have h := (hinv.sub_const ((rp : ℂ)⁻¹)).div (hinv.sub_const ((rm : ℂ)⁻¹))
      (by simpa using hm.ne')
    convert h using 2
    rw [zero_sub, zero_sub, neg_div_neg_eq, inv_div_inv, ofReal_div]
  have hslit : ((rm / rp : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (div_pos hm hrp0)
  have hlog := ((continuousAt_clog hslit).tendsto.comp hratio).div_const (κ : ℂ)
  have hval : log ((rm / rp : ℝ) : ℂ) / (κ : ℂ) =
      ((-quadraticOrbitLowerEdgeConst ρ : ℝ) : ℂ) := by
    rw [← ofReal_log (div_pos hm hrp0).le, ← ofReal_div]
    congr 1
    have hv0 : 1 < ρ / κ := (one_lt_div hκ).2 hκρ
    have h1 := logRatio_rho_div hρ
    rw [logRatio_eq hv0] at h1
    have hq : (ρ / κ + 1) / (ρ / κ - 1) = rp / rm := by
      have : ρ - κ ≠ 0 := by linarith
      rw [hrp, hrm]
      field_simp
    rw [hq] at h1
    rw [quadraticOrbitLowerEdgeConst, ← hκdef, ← h1,
      show rm / rp = (rp / rm)⁻¹ by rw [inv_div], Real.log_inv]
    ring
  rw [hval] at hlog
  refine hlog.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self {u : ℂ | u.im < 0})] with u (hu : u.im < 0)
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_im] at hu; exact lt_irrefl _ hu
  rw [Function.comp_apply, logPrimitive_eq_log_div hρ hu]
  congr 2
  have e : ∀ r : ℂ, 1 - u / r = u * (u⁻¹ - r⁻¹) := fun r => by
    rw [mul_sub, mul_inv_cancel₀ hu0, div_eq_mul_inv]
  rw [e, e, mul_div_mul_left _ _ hu0]

/-- `φ(u) / u² → -h` as `u → ∞` in the lower half-plane. -/
private lemma tendsto_complexInverse_div_sq {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (fun u => quadraticOrbitComplexInverse ρ u / u ^ 2)
      (cobounded ℂ ⊓ 𝓟 {u | u.im < 0}) (𝓝 ((-quadraticOrbitLowerEdgeConst ρ : ℝ) : ℂ)) := by
  have hinv : Tendsto (fun u : ℂ => u⁻¹) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0}) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left inf_le_left
  have hq : Tendsto (fun u : ℂ => 1 - ρ * u⁻¹ + u⁻¹ ^ 2) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0})
      (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℂ))).sub (hinv.const_mul (ρ : ℂ))).add (hinv.pow 2)
    simpa using h
  have h := hq.mul (tendsto_logPrimitive_cobounded hρ)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left]
    with u hu
  have hu0 : u ≠ 0 := norm_pos_iff.1 hu
  rw [quadraticOrbitComplexInverse]
  field_simp
  ring

/-- `‖φ(u)‖ → ∞` as `u → ∞` in the lower half-plane. -/
private lemma tendsto_norm_complexInverse {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (fun u => ‖quadraticOrbitComplexInverse ρ u‖) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0})
      atTop := by
  have hh := quadraticOrbitLowerEdgeConst_pos hρ
  have h1 := (tendsto_complexInverse_div_sq hρ).norm
  rw [norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hh] at h1
  have h2 : Tendsto (fun u : ℂ => ‖u‖ ^ 2) (cobounded ℂ ⊓ 𝓟 {u | u.im < 0}) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  refine tendsto_atTop_mono' _ ?_ (h2.const_mul_atTop (half_pos hh))
  filter_upwards [h1.eventually (lt_mem_nhds (half_lt_self hh)),
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).filter_mono inf_le_left] with u hu hu0
  rw [norm_div, norm_pow] at hu
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  rw [lt_div_iff₀ hu2] at hu
  exact hu.le

/-! ### Isolated solutions and convergence of the Cauchy transform -/

/-- **Isolated solutions.**  If `φ` is holomorphic at `u₀` (that is, `Re u₀ < r₋` or
`Im u₀ ≠ 0`), `Im u₀ ≤ 0` and `c ≠ 0`, then `u₀` is an isolated solution of `φ(u) = c`.
Otherwise `φ = c` near `u₀`, hence on the lower half-plane by the identity theorem, and
`φ(0) = 0` would give `c = 0` by continuity. -/
private lemma isolated_complexInverse {ρ : ℝ} (hρ : 2 < ρ) {u₀ c : ℂ}
    (hu₀ : u₀.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u₀.im ≠ 0) (him : u₀.im ≤ 0) (hc : c ≠ 0) :
    ∃ r > 0, ∀ u : ℂ, ‖u - u₀‖ ≤ r → u ≠ u₀ → quadraticOrbitComplexInverse ρ u ≠ c := by
  have han : AnalyticAt ℂ (fun u => quadraticOrbitComplexInverse ρ u - c) u₀ :=
    (analyticAt_quadraticOrbitComplexInverse hρ hu₀).sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
    set u₁ := u₀ - ((r / 2 : ℝ) : ℂ) * I with hu₁def
    have hu₁ : u₁.im < 0 := by
      simp only [hu₁def, sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero,
        mul_one]
      linarith
    have hev : quadraticOrbitComplexInverse ρ =ᶠ[𝓝 u₁] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds u₁ (half_pos hr)] with u hu
      have hd : dist u₁ u₀ = r / 2 := by
        rw [dist_eq_norm, hu₁def, sub_sub_cancel_left, norm_neg, norm_mul, norm_real, norm_I,
          mul_one, Real.norm_of_nonneg (by linarith)]
      have hu' : u ∈ Metric.ball u₀ r := by
        rw [Metric.mem_ball] at hu ⊢
        linarith [dist_triangle u u₁ u₀]
      exact sub_eq_zero.1 (hball u hu')
    have hLHP : EqOn (quadraticOrbitComplexInverse ρ) (fun _ => c) {u : ℂ | u.im < 0} :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun u (hu : u.im < 0) => analyticAt_quadraticOrbitComplexInverse hρ (Or.inr hu.ne))
        analyticOnNhd_const (convex_halfSpace_im_lt 0).isPreconnected hu₁ hev
    have hne : (𝓝[{u : ℂ | u.im < 0}] (0 : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_setOfPred_im_lt]; simp)
    have h1 : Tendsto (quadraticOrbitComplexInverse ρ) (𝓝[{u : ℂ | u.im < 0}] 0)
        (𝓝 (quadraticOrbitComplexInverse ρ 0)) :=
      ((continuousOn_complexInverse hρ 0 (by simp)).mono
        (show {u : ℂ | u.im < 0} ⊆ {u : ℂ | u.im ≤ 0} from
          fun u hu => show u.im ≤ 0 from le_of_lt (show u.im < 0 from hu))).tendsto
    have h2 : Tendsto (quadraticOrbitComplexInverse ρ) (𝓝[{u : ℂ | u.im < 0}] 0) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu => (hLHP hu).symm)
    rw [complexInverse_zero] at h1
    exact hc (tendsto_nhds_unique h2 h1)
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
    refine ⟨r / 2, half_pos hr, fun u hu hne => ?_⟩
    have := hball u (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hne
    exact fun h' => this (sub_eq_zero.2 h')

/-- **Convergence at an isolated cluster value.**  Let `G` be continuous on the upper half-plane
with values in the lower half-plane and `φ (G z) = 1 / z` there, where `φ` is continuous on the
closed lower half-plane.  If `u₀` is a cluster value of `G` at a real point `y ≠ 0` (from the
upper half-plane) and an isolated solution of `φ(u) = 1 / y` in the closed lower half-plane,
then `G(z) → u₀` as `z → y`: the image of a small upper half-disc at `y` is connected, meets
every small disc around `u₀`, and cannot cross its boundary circle, on which `φ` stays away
from `1 / y`. -/
private lemma tendsto_of_clusterPt {G φ : ℂ → ℂ} {y : ℝ} {u₀ : ℂ} (hy : y ≠ 0)
    (hG : ContinuousOn G {z | 0 < z.im}) (hGim : ∀ z : ℂ, 0 < z.im → (G z).im < 0)
    (hφG : ∀ z : ℂ, 0 < z.im → φ (G z) = z⁻¹) (hφ : ContinuousOn φ {u | u.im ≤ 0})
    (hclus : ClusterPt u₀ (map G (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)))) {r : ℝ} (hr : 0 < r)
    (hiso : ∀ u : ℂ, u.im ≤ 0 → ‖u - u₀‖ ≤ r → u ≠ u₀ → φ u ≠ (y : ℂ)⁻¹) :
    Tendsto G (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 u₀) := by
  have key : ∀ ε, 0 < ε → ε ≤ r →
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ), G z ∈ Metric.ball u₀ ε := by
    intro ε hε hεr
    set S := Metric.sphere u₀ ε ∩ {u : ℂ | u.im ≤ 0} with hS
    have hScpt : IsCompact S :=
      (isCompact_sphere u₀ ε).inter_right (isClosed_le continuous_im continuous_const)
    have hSne : ∀ u ∈ S, φ u ≠ (y : ℂ)⁻¹ := fun u hu => by
      have hd : ‖u - u₀‖ = ε := by rw [← dist_eq_norm]; exact hu.1
      refine hiso u hu.2 (hd.le.trans hεr) fun h => ?_
      rw [h, sub_self, norm_zero] at hd
      exact hε.ne hd
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ u ∈ S, δ ≤ ‖φ u - (y : ℂ)⁻¹‖ := by
      rcases S.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun u hu => by rw [he] at hu; exact absurd hu (notMem_empty u)⟩
      · obtain ⟨u₁, hu₁, hmin⟩ := hScpt.exists_isMinOn hne
          ((hφ.mono inter_subset_right).sub continuousOn_const).norm
        exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hSne u₁ hu₁)), fun u hu => hmin hu⟩
    have hinv : ∀ᶠ z in 𝓝 (y : ℂ), ‖z⁻¹ - (y : ℂ)⁻¹‖ < δ :=
      (Metric.tendsto_nhds.1 (continuousAt_inv₀ (ofReal_ne_zero.2 hy)).tendsto δ hδ).mono
        fun z hz => by rwa [dist_eq_norm] at hz
    obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 hinv
    set U := {z : ℂ | 0 < z.im} ∩ Metric.ball (y : ℂ) s with hU
    have hUmem : U ∈ 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ) :=
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hs)
    have hconn : IsPreconnected (G '' U) :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image G
        (hG.mono inter_subset_left)
    have hsub : G '' U ⊆ Metric.ball u₀ ε ∪ (Metric.closedBall u₀ ε)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      have hne : dist (G z) u₀ ≠ ε := by
        intro hd
        have h1 := hδS _ ⟨hd, (hGim z hz.1).le⟩
        rw [hφG z hz.1] at h1
        exact absurd (hball z hz.2) (not_lt.2 h1)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr fun h' => absurd (Metric.mem_closedBall.1 h') (not_le.2 h)
    have hnonempty : (G '' U ∩ Metric.ball u₀ ε).Nonempty := by
      have := clusterPt_iff_nonempty.1 hclus (Metric.ball_mem_nhds u₀ hε) (image_mem_map hUmem)
      rwa [inter_comm] at this
    have hin := hconn.subset_left_of_subset_union Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left Metric.ball_subset_closedBall) hsub hnonempty
    filter_upwards [hUmem] with z hz using hin (mem_image_of_mem G hz)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [key (min ε r) (lt_min hε hr) (min_le_right _ _)] with z hz
  exact lt_of_lt_of_le hz (min_le_left _ _)

/-! ### Boundary values of the Cauchy transform -/

variable {ρ : ℝ} {μ : Measure ℝ}

/-- `G` is continuous on the upper half-plane. -/
private lemma continuousOn_cauchyTransform_upper [IsFiniteMeasure μ] :
    ContinuousOn (cauchyTransform μ) {z : ℂ | 0 < z.im} := fun _ hz =>
  (analyticAt_cauchyTransform (notMem_image_support_of_im_ne_zero
    (ne_of_gt hz))).continuousAt.continuousWithinAt

/-- The approach filter to a real point from the upper half-plane is nontrivial. -/
private lemma neBot_upper (y : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_setOfPred_lt_im]; simp)

/-- **Cluster values of `G` at real points.**  For `ρ > 2`, a probability measure on `[0, b(ρ)]`
with the limiting moments and a real `y ≠ 0`, the Cauchy transform stays bounded as `z → y`
from the upper half-plane (since `‖φ(u)‖ → ∞` as `u → ∞` in the lower half-plane), so it has a
cluster value `u₀`; and `Im u₀ ≤ 0`, `φ(u₀) = 1 / y` by continuity of `φ`. -/
private lemma exists_clusterPt (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy : y ≠ 0) :
    ∃ u₀ : ℂ, u₀.im ≤ 0 ∧ quadraticOrbitComplexInverse ρ u₀ = (y : ℂ)⁻¹ ∧
      ClusterPt u₀ (map (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))) := by
  set F := 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ) with hF
  have hμ := IsProbabilityMeasure.ne_zero μ
  have := neBot_upper y
  have hinvF : Tendsto (fun z : ℂ => z⁻¹) F (𝓝 (y : ℂ)⁻¹) :=
    (continuousAt_inv₀ (ofReal_ne_zero.2 hy)).tendsto.mono_left nhdsWithin_le_nhds
  have hφG : ∀ᶠ z in F, quadraticOrbitComplexInverse ρ (cauchyTransform μ z) = z⁻¹ :=
    eventually_nhdsWithin_of_forall fun z hz =>
      quadraticOrbitComplexInverse_cauchyTransform hρ hsupp hmom hz
  have hS : ∀ᶠ z in F, cauchyTransform μ z ∈ {u : ℂ | u.im ≤ 0} :=
    eventually_nhdsWithin_of_forall fun z hz => (im_cauchyTransform_neg hμ hz).le
  have hy' : 0 < ‖(y : ℂ)⁻¹‖ := by simpa using hy
  obtain ⟨R, hR⟩ : ∃ R, ∀ u : ℂ, u.im < 0 → R < ‖u‖ →
      2 * ‖(y : ℂ)⁻¹‖ < ‖quadraticOrbitComplexInverse ρ u‖ := by
    have h := (tendsto_norm_complexInverse hρ).eventually_gt_atTop (2 * ‖(y : ℂ)⁻¹‖)
    rw [eventually_inf_principal] at h
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 h
    exact ⟨R, fun u hu hRu => hR (by simpa using hRu) hu⟩
  have hbound : ∀ᶠ z in F, cauchyTransform μ z ∈ Metric.closedBall (0 : ℂ) R := by
    have hnear : ∀ᶠ z in F, ‖z⁻¹‖ < 2 * ‖(y : ℂ)⁻¹‖ :=
      hinvF.norm.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hnear, hφG, self_mem_nhdsWithin] with z hz hφz (hzim : 0 < z.im)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have h := hR _ (im_cauchyTransform_neg hμ hzim) hlt
    rw [hφz] at h
    linarith
  obtain ⟨u₀, -, hclus⟩ := (isCompact_closedBall (0 : ℂ) R).exists_clusterPt
    (f := map (cauchyTransform μ) F) (le_principal_iff.2 hbound)
  have hmapS : map (cauchyTransform μ) F ≤ 𝓟 {u : ℂ | u.im ≤ 0} := le_principal_iff.2 hS
  have hu₀ : u₀.im ≤ 0 := by
    have h := mem_closure_iff_clusterPt.2 (hclus.mono hmapS)
    rwa [(isClosed_le continuous_im continuous_const).closure_eq] at h
  refine ⟨u₀, hu₀, ?_, hclus⟩
  have := hclus.neBot
  have h1 : Tendsto (quadraticOrbitComplexInverse ρ) (𝓝 u₀ ⊓ map (cauchyTransform μ) F)
      (𝓝 (quadraticOrbitComplexInverse ρ u₀)) :=
    ((continuousOn_complexInverse hρ) u₀ hu₀).tendsto.mono_left (inf_le_inf_left _ hmapS)
  have h2 : Tendsto (quadraticOrbitComplexInverse ρ) (𝓝 u₀ ⊓ map (cauchyTransform μ) F)
      (𝓝 (y : ℂ)⁻¹) :=
    (tendsto_map'_iff.2 (hinvF.congr' (hφG.mono fun z hz => hz.symm))).mono_left inf_le_right
  exact tendsto_nhds_unique h1 h2

/-- **Boundary values of `G` on `(0, b(ρ))` (issue #2114, §§3–4).**  For `ρ > 2`, a probability
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `0 < y < b(ρ)`, the Cauchy
transform `G = cauchyTransform μ` has a limit `u` as `z → y` from the upper half-plane, with
`Im u < 0` and `φ(u) = 1 / y`.  A cluster value `u` is not real (`φ` takes no real value above
`1 / b(ρ)` on the real axis), so it is an isolated solution of `φ(u) = 1 / y`, and the image of a
small half-disc is connected. -/
theorem exists_tendsto_cauchyTransform_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    ∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = (y : ℂ)⁻¹ ∧
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 u) := by
  obtain ⟨u₀, hu₀, hφ, hclus⟩ := exists_clusterPt hρ hsupp hmom hy0.ne'
  have him : u₀.im ≠ 0 := by
    intro h0
    have hu : u₀ = (u₀.re : ℂ) := Complex.ext rfl (by simp [h0])
    rw [hu, ← ofReal_inv] at hφ
    rcases lt_or_ge u₀.re ((ρ - √(ρ ^ 2 - 4)) / 2) with hgr | hgr
    · rw [complexInverse_ofReal hρ hgr, ofReal_inj] at hφ
      exact (phi_lt_inv hρ hgr hy0 hyb).ne hφ
    · exact complexInverse_ne_of_le hρ hgr (inv_pos.2 hy0) hφ
  obtain ⟨r, hr, hiso⟩ := isolated_complexInverse hρ (Or.inr him) hu₀
    (inv_ne_zero (ofReal_ne_zero.2 hy0.ne'))
  exact ⟨u₀, lt_of_le_of_ne hu₀ him, hφ, tendsto_of_clusterPt hy0.ne'
    continuousOn_cauchyTransform_upper
    (fun z hz => im_cauchyTransform_neg (IsProbabilityMeasure.ne_zero μ) hz)
    (fun z hz => quadraticOrbitComplexInverse_cauchyTransform hρ hsupp hmom hz)
    (continuousOn_complexInverse hρ) hclus hr fun u _ hu hne => hiso u hu hne⟩

/-- **The continuous extension of `G` to `(0, b(ρ))` (issue #2114, §§3–4).**  For `ρ > 2` and a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`, the extension of the
Cauchy transform from the upper half-plane by its boundary values is continuous on the union of
the upper half-plane and the real interval `(0, b(ρ))`. -/
theorem continuousOn_extendFrom_cauchyTransform (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    ContinuousOn (extendFrom {z : ℂ | 0 < z.im} (cauchyTransform μ))
      ({z : ℂ | 0 < z.im} ∪ (↑) '' Ioo 0 (quadraticOrbitEndpoint ρ)) := by
  refine continuousOn_extendFrom ?_ fun z hz => ?_
  · rw [closure_setOfPred_lt_im]
    rintro z (hz | ⟨y, -, rfl⟩)
    · exact le_of_lt (show 0 < z.im from hz)
    · simp
  · rcases hz with hz | ⟨y, hy, rfl⟩
    · exact ⟨_, (continuousOn_cauchyTransform_upper z hz).mono_of_mem_nhdsWithin
        self_mem_nhdsWithin⟩
    · obtain ⟨u, -, -, h⟩ :=
        exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom hy.1 hy.2
      exact ⟨u, h⟩

/-- **Transfer of limits to boundary values.**  If `G(z) → L` as `z → x₀` from the upper
half-plane and `g y` is the boundary value of `G` at the real points `y` near `x₀` (within `s`),
then `g y → L` as `y → x₀` within `s`. -/
private lemma tendsto_of_boundary {G : ℂ → ℂ} {g : ℝ → ℂ} {x₀ : ℝ} {L : ℂ} {s : Set ℝ}
    (hG : Tendsto G (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 L))
    (hg : ∀ᶠ y : ℝ in 𝓝[s] x₀, Tendsto G (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 (g y))) :
    Tendsto g (𝓝[s] x₀) (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hG (ε / 2) (half_pos hε)))
  have hy : ∀ᶠ y : ℝ in 𝓝[s] x₀, y ∈ Metric.ball x₀ δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ)
  filter_upwards [hg, hy] with y hgy hyd
  have := neBot_upper y
  have hyb : (y : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := by
    rwa [Metric.mem_ball, isometry_ofReal.dist_eq]
  have hev : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (y : ℂ), dist (G z) L ≤ ε / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hyb), self_mem_nhdsWithin]
      with z hz hzim
    exact (hball z hz hzim).le
  have := le_of_tendsto (hgy.dist tendsto_const_nhds) hev
  linarith

/-- **`G → a` at the upper edge (issue #2114, §4).**  For `ρ > 2` and a probability measure `μ`
on `[0, b(ρ)]` with the limiting moments `m_k`, the Cauchy transform tends to the critical point
`a = quadraticOrbitCriticalPoint ρ` as `z → b(ρ)` from the upper half-plane.  A cluster value is
an isolated solution of `φ(u) = 1 / b(ρ)`, hence the limit, and it agrees with the limit `a`
along the real axis from the right (`tendsto_integral_inv_sub_endpoint`). -/
theorem tendsto_cauchyTransform_endpoint (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (quadraticOrbitEndpoint ρ : ℂ))
      (𝓝 (quadraticOrbitCriticalPoint ρ : ℂ)) := by
  have hb := quadraticOrbitEndpoint_pos hρ.le
  obtain ⟨u₀, hu₀, hφ, hclus⟩ := exists_clusterPt hρ hsupp hmom hb.ne'
  have hcond : u₀.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u₀.im ≠ 0 := by
    by_contra h
    push Not at h
    have hu : u₀ = (u₀.re : ℂ) := Complex.ext rfl (by simp [h.2])
    rw [hu, ← ofReal_inv] at hφ
    exact complexInverse_ne_of_le hρ h.1 (inv_pos.2 hb) hφ
  obtain ⟨r, hr, hiso⟩ := isolated_complexInverse hρ hcond hu₀
    (inv_ne_zero (ofReal_ne_zero.2 hb.ne'))
  have hG := tendsto_of_clusterPt hb.ne' continuousOn_cauchyTransform_upper
    (fun z hz => im_cauchyTransform_neg (IsProbabilityMeasure.ne_zero μ) hz)
    (fun z hz => quadraticOrbitComplexInverse_cauchyTransform hρ hsupp hmom hz)
    (continuousOn_complexInverse hρ) hclus hr fun u _ hu hne => hiso u hu hne
  have hsuppsub : μ.support ⊆ Icc 0 (quadraticOrbitEndpoint ρ) :=
    Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 hsupp)
  have hright : Tendsto (fun y : ℝ => cauchyTransform μ y) (𝓝[>] quadraticOrbitEndpoint ρ)
      (𝓝 u₀) := by
    refine tendsto_of_boundary hG (eventually_nhdsWithin_of_forall fun (y : ℝ)
      (hy : quadraticOrbitEndpoint ρ < y) => ?_)
    have hy' : y ∉ μ.support := fun h => by linarith [(hsuppsub h).2]
    exact (analyticAt_cauchyTransform
      (ofReal_notMem_image_support hy')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun y : ℝ => cauchyTransform μ y) (𝓝[>] quadraticOrbitEndpoint ρ)
      (𝓝 (quadraticOrbitCriticalPoint ρ : ℂ)) := by
    have h := (continuous_ofReal.tendsto _).comp
      ((tendsto_integral_inv_sub_endpoint hρ hsupp hmom).mono_right nhdsWithin_le_nhds)
    refine h.congr fun y => ?_
    rw [Function.comp_apply, cauchyTransform_ofReal]
  rw [← tendsto_nhds_unique hright hreal]
  exact hG

/-! ### Local inversion at the critical point -/

/-- `q(u) ≠ 0` off the ray `[r₋, ∞)`. -/
private lemma q_ne_zero (hρ : 2 < ρ) {u : ℂ}
    (hu : u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0) : 1 - ρ * u + u ^ 2 ≠ 0 := by
  obtain ⟨-, hlt, -⟩ := rootFacts hρ
  have hne : ∀ r : ℝ, (ρ - √(ρ ^ 2 - 4)) / 2 ≤ r → u - (r : ℂ) ≠ 0 := fun r hr h0 => by
    have hu' : u = r := sub_eq_zero.1 h0
    rcases hu with hu | hu
    · rw [hu', ofReal_re] at hu
      linarith
    · rw [hu', ofReal_im] at hu
      exact hu rfl
  rw [q_factor hρ u]
  exact mul_ne_zero (hne _ hlt.le) (hne _ le_rfl)

/-- **`φ' = (2 u - ρ) H + 1`** off the ray `[r₋, ∞)`, since `H' = 1 / q`. -/
private lemma hasDerivAt_complexInverse (hρ : 2 < ρ) {u : ℂ}
    (hu : u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0) :
    HasDerivAt (quadraticOrbitComplexInverse ρ)
      ((2 * u - ρ) * quadraticOrbitLogPrimitive ρ u + 1) u := by
  have hq : HasDerivAt (fun u : ℂ => 1 - ρ * u + u ^ 2) (2 * u - ρ) u := by
    have h := (((hasDerivAt_id' u).const_mul (ρ : ℂ)).const_sub 1).add ((hasDerivAt_id' u).pow 2)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, mul_one]
    ring
  have h := hq.mul (hasDerivAt_quadraticOrbitLogPrimitive hρ hu)
  refine h.congr_deriv ?_
  rw [mul_one_div_cancel (q_ne_zero hρ hu)]

/-- **`φ''(a) = -2 A` (issue #2114, §4), complex form.**  `ψ = (2 u - ρ) H + 1` has complex
derivative `-2 A` at the critical point `a`; this is the real computation
`hasDerivAt_phi_deriv` of `QuadraticOrbitEdges`, since `H = edgeH` on `(-∞, r₋)`. -/
private lemma hasDerivAt_complexInverse_deriv (hρ : 2 < ρ) :
    HasDerivAt (fun u : ℂ => (2 * u - ρ) * quadraticOrbitLogPrimitive ρ u + 1)
      ((-2 * quadraticOrbitEdgeCurvature ρ : ℝ) : ℂ) (quadraticOrbitCriticalPoint ρ) := by
  obtain ⟨-, har, -, -, -, -⟩ := critical_point hρ
  have hH := isPrimitive_edgeH hρ
  have ha : ((quadraticOrbitCriticalPoint ρ : ℝ) : ℂ).re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨
      ((quadraticOrbitCriticalPoint ρ : ℝ) : ℂ).im ≠ 0 := Or.inl (by rwa [ofReal_re])
  have h := ((((hasDerivAt_id' ((quadraticOrbitCriticalPoint ρ : ℝ) : ℂ)).const_mul 2).sub_const
    (ρ : ℂ)).mul (hasDerivAt_quadraticOrbitLogPrimitive hρ ha)).add_const 1
  refine h.congr_deriv ?_
  have hreal := ((((hasDerivAt_id' (quadraticOrbitCriticalPoint ρ)).const_mul 2).sub_const
    ρ).mul (hH.hasDerivAt _ har)).add_const 1
  have heq := (hasDerivAt_phi_deriv hρ).unique hreal
  rw [logPrimitive_ofReal hρ har, heq]
  push_cast
  ring

/-- **Square-root local inversion at the critical point, complex form (issue #2114, §4).**
`(φ(u) - 1 / b) / (u - a)² → -A` as `u → a`, `u ≠ a`, from `φ(a) = 1 / b`, `φ'(a) = 0`,
`φ''(a) = -2 A` and the mean value inequality for `φ(u) - 1 / b + A (u - a)²`. -/
private lemma tendsto_complexInverse_sub_div_sq (hρ : 2 < ρ) :
    Tendsto (fun u => (quadraticOrbitComplexInverse ρ u - ((quadraticOrbitEndpoint ρ)⁻¹ : ℝ)) /
        (u - quadraticOrbitCriticalPoint ρ) ^ 2) (𝓝[≠] (quadraticOrbitCriticalPoint ρ : ℂ))
      (𝓝 ((-quadraticOrbitEdgeCurvature ρ : ℝ) : ℂ)) := by
  obtain ⟨-, har, -, hcrit, hφa, -⟩ := critical_point hρ
  set a := quadraticOrbitCriticalPoint ρ with hadef
  set A := quadraticOrbitEdgeCurvature ρ with hAdef
  set ψ : ℂ → ℂ := fun u => (2 * u - ρ) * quadraticOrbitLogPrimitive ρ u + 1 with hψdef
  have hψa : ψ a = 0 := by
    simp only [hψdef]
    rw [logPrimitive_ofReal hρ har]
    exact_mod_cast hcrit
  have hφa' : quadraticOrbitComplexInverse ρ a = ((quadraticOrbitEndpoint ρ)⁻¹ : ℝ) := by
    rw [complexInverse_ofReal hρ har, hφa]
  set E : ℂ → ℂ := fun u => quadraticOrbitComplexInverse ρ u -
    ((quadraticOrbitEndpoint ρ)⁻¹ : ℝ) + A * (u - a) ^ 2 with hEdef
  have hE : ∀ u : ℂ, u.re < (ρ - √(ρ ^ 2 - 4)) / 2 →
      HasDerivAt E (ψ u - ψ a - (u - a) • ((-2 * A : ℝ) : ℂ)) u := fun u hu => by
    have h1 := ((hasDerivAt_complexInverse hρ (Or.inl hu)).sub_const
      (((quadraticOrbitEndpoint ρ)⁻¹ : ℝ) : ℂ)).add
      ((((hasDerivAt_id' u).sub_const (a : ℂ)).pow 2).const_mul (A : ℂ))
    refine h1.congr_deriv ?_
    rw [hψa, smul_eq_mul]
    push_cast
    ring
  have hlo := (hasDerivAt_complexInverse_deriv hρ).isLittleO
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hev := hlo.def (half_pos hε)
  have hre : ∀ᶠ u in 𝓝 (a : ℂ), u.re < (ρ - √(ρ ^ 2 - 4)) / 2 :=
    (continuous_re.tendsto _).eventually (gt_mem_nhds (by rwa [ofReal_re]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hre)
  refine ⟨δ, hδ, fun u hu hud => ?_⟩
  have hua : u - a ≠ 0 := sub_ne_zero.2 hu
  set r := ‖u - (a : ℂ)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hua
  have hsub : Metric.closedBall (a : ℂ) r ⊆ Metric.ball (a : ℂ) δ :=
    Metric.closedBall_subset_ball (by rwa [hr, ← dist_eq_norm])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := E) (fun v hv => (hE v (hball v (hsub hv)).2).hasDerivWithinAt)
    (fun v hv => ((hball v (hsub hv)).1).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hv) (half_pos hε).le))
    (convex_closedBall _ _) (Metric.mem_closedBall_self hr0.le)
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  have hEa : E a = 0 := by
    simp only [hEdef]
    rw [hφa']
    ring
  rw [hEa, sub_zero] at hmvt
  have hkey : (quadraticOrbitComplexInverse ρ u - ((quadraticOrbitEndpoint ρ)⁻¹ : ℝ)) /
      (u - a) ^ 2 - ((-A : ℝ) : ℂ) = E u / (u - a) ^ 2 := by
    simp only [hEdef]
    push_cast
    field_simp
    ring
  rw [dist_eq_norm, hkey, norm_div, norm_pow, div_lt_iff₀ (by positivity)]
  rw [← hr] at hmvt
  have : 0 < ε * r ^ 2 := by positivity
  calc ‖E u‖ ≤ ε / 2 * r * r := hmvt
    _ < ε * r ^ 2 := by nlinarith

/-! ### The density and its edge asymptotics -/

/-- **The square-root branch in the lower half-plane.**  If `w² → -c²` with `c > 0` and
`Im w ≤ 0`, then `w → -i c`: indeed `‖w + i c‖ ‖w - i c‖ = ‖w² + c²‖` and `‖w - i c‖ ≥ c`. -/
private lemma tendsto_of_sq_tendsto {α : Type*} {l : Filter α} {w : α → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : Tendsto (fun x => w x ^ 2) l (𝓝 (-(c : ℂ) ^ 2))) (him : ∀ᶠ x in l, (w x).im ≤ 0) :
    Tendsto w l (𝓝 (-(c * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun x => ‖w x ^ 2 - -(c : ℂ) ^ 2‖ / c) l (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hw).div_const c
    rwa [zero_div] at h
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ h0
  filter_upwards [him] with x hx
  rw [le_div_iff₀ hc]
  have hfac : w x ^ 2 - -(c : ℂ) ^ 2 = (w x - -(c * I)) * (w x - c * I) := by
    linear_combination (c : ℂ) ^ 2 * I_sq
  have hlow : c ≤ ‖w x - c * I‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one]
    rw [abs_of_nonpos (by linarith)]
    linarith
  rw [hfac, norm_mul]
  exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _)

/-- The boundary value `G(y + i0)` on `(0, b(ρ))`: `G` tends to it, it lies in the open lower
half-plane and solves `φ(u) = 1 / y`. -/
private lemma boundary_data (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))
        (𝓝 (limUnder (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (cauchyTransform μ))) ∧
      (limUnder (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (cauchyTransform μ)).im < 0 ∧
      quadraticOrbitComplexInverse ρ (limUnder (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))
        (cauchyTransform μ)) = (y : ℂ)⁻¹ := by
  obtain ⟨u, hu, hφ, ht⟩ := exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom hy0 hyb
  have := neBot_upper y
  rw [ht.limUnder_eq]
  exact ⟨ht, hu, hφ⟩

/-- **Stieltjes inversion for the limiting root measure (issue #2114, §4).**  For `ρ > 2` and a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`,
`μ (c, d] = ∫_c^d f` for `0 < c ≤ d < b(ρ)`, where `f = cauchyDensity μ = -(1 / π) Im G(y + i0)`.
So `μ` is absolutely continuous on `(0, b(ρ))`. -/
theorem measureReal_Ioc_eq_integral_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {c d : ℝ} (hc : 0 < c)
    (hcd : c ≤ d) (hd : d < quadraticOrbitEndpoint ρ) :
    μ.real (Ioc c d) = ∫ y in c..d, cauchyDensity μ y :=
  measureReal_Ioc_eq_integral_cauchyDensity (fun _ hy =>
    ⟨_, (boundary_data hρ hsupp hmom hy.1 hy.2).1⟩) hc hcd hd

/-- **The density is positive on `(0, b(ρ))` (issue #2114, §§3–4).**  For `ρ > 2` and a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`, the density
`cauchyDensity μ y = -(1 / π) Im G(y + i0)` is positive for `0 < y < b(ρ)`. -/
theorem cauchyDensity_pos_of_quadraticOrbit (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) : 0 < cauchyDensity μ y := by
  obtain ⟨u, hu, -, h⟩ := exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom hy0 hyb
  rw [cauchyDensity_eq h]
  have : 0 < -u.im * π⁻¹ := mul_pos (by linarith) (inv_pos.2 Real.pi_pos)
  linarith

/-- **The density at the upper edge (issue #2114, §4).**  For `ρ > 2` and a probability measure
`μ` on `[0, b(ρ)]` with the limiting moments `m_k`, the density `f = cauchyDensity μ` satisfies
`f(y) ~ τ / (π √A) √(b - y)` as `y ↑ b = b(ρ)`, where `τ = 1 / b(ρ)` and
`A = quadraticOrbitEdgeCurvature ρ`. -/
theorem tendsto_cauchyDensity_div_sqrt (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun y => cauchyDensity μ y / √(quadraticOrbitEndpoint ρ - y))
      (𝓝[<] quadraticOrbitEndpoint ρ)
      (𝓝 ((quadraticOrbitEndpoint ρ)⁻¹ / (π * √(quadraticOrbitEdgeCurvature ρ)))) := by
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hA := quadraticOrbitEdgeCurvature_pos hρ
  set b := quadraticOrbitEndpoint ρ with hbdef
  set a := quadraticOrbitCriticalPoint ρ with hadef
  set A := quadraticOrbitEdgeCurvature ρ with hAdef
  set g : ℝ → ℂ := fun y => limUnder (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (cauchyTransform μ)
    with hgdef
  have hdata : ∀ᶠ y in 𝓝[<] b, (0 < y ∧ y < b) ∧
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 (g y)) ∧ (g y).im < 0 ∧
        quadraticOrbitComplexInverse ρ (g y) = (y : ℂ)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT hb] with y hy
    exact ⟨hy, boundary_data hρ hsupp hmom hy.1 hy.2⟩
  have hga : Tendsto g (𝓝[<] b) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_boundary (tendsto_cauchyTransform_endpoint hρ
      hsupp hmom) (hdata.mono fun y hy => hy.2.1), hdata.mono fun y hy h => ?_⟩
    have h' := congrArg im h
    rw [ofReal_im] at h'
    exact hy.2.2.1.ne h'
  have h1 := (tendsto_complexInverse_sub_div_sq hρ).comp hga
  rw [← hbdef, ← hadef, ← hAdef] at h1
  have hyb : Tendsto (fun y : ℝ => ((y : ℂ) * b)⁻¹) (𝓝[<] b) (𝓝 (((b : ℂ) * b)⁻¹)) := by
    have h : Continuous fun y : ℝ => (y : ℂ) * b := by fun_prop
    exact ((h.tendsto b).inv₀ (by simpa using hb.ne')).mono_left nhdsWithin_le_nhds
  set c := b⁻¹ / √A with hcdef
  have hc : 0 < c := by positivity
  have hsqA : ((√A : ℝ) : ℂ) ^ 2 = A := by rw [← ofReal_pow, Real.sq_sqrt hA.le]
  have h2 : Tendsto (fun y => (g y - a) ^ 2 / ((b - y : ℝ) : ℂ)) (𝓝[<] b)
      (𝓝 (-(c : ℂ) ^ 2)) := by
    have h := hyb.div h1 (by simpa using hA.ne')
    have hval : ((b : ℂ) * b)⁻¹ / ((-A : ℝ) : ℂ) = -(c : ℂ) ^ 2 := by
      rw [hcdef]
      push_cast
      rw [div_pow, hsqA]
      have : (A : ℂ) ≠ 0 := by simpa using hA.ne'
      have : (b : ℂ) ≠ 0 := by simpa using hb.ne'
      field_simp
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hdata] with y hy
    rw [Pi.div_apply, Function.comp_apply, hy.2.2.2]
    have hy0 : (y : ℂ) ≠ 0 := by simpa using hy.1.1.ne'
    have hb0 : (b : ℂ) ≠ 0 := by simpa using hb.ne'
    have hby : (b : ℂ) - y ≠ 0 := by
      rw [← ofReal_sub]
      exact ofReal_ne_zero.2 (by linarith [hy.1.2])
    have hga0 : g y - a ≠ 0 := fun h0 => by
      have h' := congrArg im (sub_eq_zero.1 h0)
      rw [ofReal_im] at h'
      exact hy.2.2.1.ne h'
    push_cast
    field_simp
  set w : ℝ → ℂ := fun y => (g y - a) / (√(b - y) : ℂ) with hwdef
  have hw2 : Tendsto (fun y => w y ^ 2) (𝓝[<] b) (𝓝 (-(c : ℂ) ^ 2)) := by
    refine h2.congr' ?_
    filter_upwards [hdata] with y hy
    rw [hwdef, div_pow, ← ofReal_pow, Real.sq_sqrt (by linarith [hy.1.2])]
  have hwim : ∀ᶠ y in 𝓝[<] b, (w y).im ≤ 0 := by
    filter_upwards [hdata] with y hy
    rw [hwdef, div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hy.2.2.1.le (Real.sqrt_nonneg _)
  have hw := (continuous_im.tendsto _).comp (tendsto_of_sq_tendsto hc hw2 hwim)
  have hlim := hw.const_mul (-π⁻¹)
  have hval : -π⁻¹ * (-((c : ℂ) * I)).im = b⁻¹ / (π * √A) := by
    simp only [neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one,
      hcdef]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hdata] with y hy
  rw [Function.comp_apply, cauchyDensity_eq hy.2.1, hwdef, div_ofReal_im, sub_im, ofReal_im,
    sub_zero]
  ring

/-- **The density at the lower edge (issue #2114, §4).**  For `ρ > 2` and a probability measure
`μ` on `[0, b(ρ)]` with the limiting moments `m_k`, the density `f = cauchyDensity μ` satisfies
`f(y) ~ 1 / (π √(h y))` as `y ↓ 0`, where `h = quadraticOrbitLowerEdgeConst ρ`. -/
theorem tendsto_sqrt_mul_cauchyDensity (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun y => √y * cauchyDensity μ y) (𝓝[>] 0)
      (𝓝 (π * √(quadraticOrbitLowerEdgeConst ρ))⁻¹) := by
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hh := quadraticOrbitLowerEdgeConst_pos hρ
  set h := quadraticOrbitLowerEdgeConst ρ with hhdef
  set g : ℝ → ℂ := fun y => limUnder (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (cauchyTransform μ)
    with hgdef
  have hdata : ∀ᶠ y in 𝓝[>] 0, (0 < y ∧ y < quadraticOrbitEndpoint ρ) ∧
      Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ)) (𝓝 (g y)) ∧ (g y).im < 0 ∧
        quadraticOrbitComplexInverse ρ (g y) = (y : ℂ)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    exact ⟨hy, boundary_data hρ hsupp hmom hy.1 hy.2⟩
  have hgc : Tendsto g (𝓝[>] 0) (cobounded ℂ ⊓ 𝓟 {u : ℂ | u.im < 0}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (hdata.mono fun y hy => hy.2.2.1)⟩
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 fun R => ?_
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le continuous_im continuous_const)).exists_bound_of_continuousOn
      ((continuousOn_complexInverse hρ).mono inter_subset_right)
    filter_upwards [hdata, tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop M)] with y hy
      hyM
    by_contra hlt
    push Not at hlt
    have h' := hM (g y) ⟨by simpa using hlt.le, hy.2.2.1.le⟩
    rw [hy.2.2.2, norm_inv, norm_real, Real.norm_of_nonneg hy.1.1.le] at h'
    linarith
  have h1 := (tendsto_complexInverse_div_sq hρ).comp hgc
  set c := (√h)⁻¹ with hcdef
  have hc : 0 < c := by positivity
  have hsqh : ((√h : ℝ) : ℂ) ^ 2 = h := by rw [← ofReal_pow, Real.sq_sqrt hh.le]
  have h2 : Tendsto (fun y => (g y) ^ 2 * y) (𝓝[>] 0) (𝓝 (-(c : ℂ) ^ 2)) := by
    have h' := h1.inv₀ (by simpa using hh.ne')
    have hval : (((-h : ℝ)) : ℂ)⁻¹ = -(c : ℂ) ^ 2 := by
      rw [hcdef]
      push_cast
      rw [inv_pow, hsqh, inv_neg]
    rw [hval] at h'
    refine h'.congr' ?_
    filter_upwards [hdata] with y hy
    simp only [Function.comp_apply]
    rw [hy.2.2.2, div_eq_mul_inv, mul_inv, inv_inv, inv_inv, mul_comm]
  set w : ℝ → ℂ := fun y => (√y : ℂ) * g y with hwdef
  have hw2 : Tendsto (fun y => w y ^ 2) (𝓝[>] 0) (𝓝 (-(c : ℂ) ^ 2)) := by
    refine h2.congr' ?_
    filter_upwards [hdata] with y hy
    rw [hwdef, mul_pow, ← ofReal_pow, Real.sq_sqrt hy.1.1.le, mul_comm]
  have hwim : ∀ᶠ y in 𝓝[>] 0, (w y).im ≤ 0 := by
    filter_upwards [hdata] with y hy
    rw [hwdef, im_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hy.2.2.1.le
  have hw := (continuous_im.tendsto _).comp (tendsto_of_sq_tendsto hc hw2 hwim)
  have hlim := hw.const_mul (-π⁻¹)
  have hval : -π⁻¹ * (-((c : ℂ) * I)).im = (π * √h)⁻¹ := by
    simp only [neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero, mul_one,
      hcdef]
    rw [mul_inv]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hdata] with y hy
  rw [Function.comp_apply, cauchyDensity_eq hy.2.1, hwdef, im_ofReal_mul]
  ring

/-! ### Weak limits of the empirical root measures -/

variable {P : ℕ → ℝ[X]} {γ : ℝ}

/-- **The limiting density and its edge behaviour (issue #2114, §§3–4).**  For `ρ > 2`,
`0 ≤ γ` and ranks `m k → ∞`, every weak limit `μ` of the empirical root measures has on
`(0, b(ρ))` the density `f = cauchyDensity μ = -(1 / π) Im G(y + i0)`:
`μ (c, d] = ∫_c^d f` for `0 < c ≤ d < b(ρ)`, `f > 0` on `(0, b(ρ))`,
`f(y) ~ τ / (π √A) √(b - y)` as `y ↑ b = b(ρ)` (`τ = 1 / b(ρ)`,
`A = quadraticOrbitEdgeCurvature ρ`) and `f(y) ~ 1 / (π √(h y))` as `y ↓ 0`
(`h = quadraticOrbitLowerEdgeConst ρ`). -/
theorem IsQuadraticDifferentialOrbit.limit_density (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 < ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (∀ c d, 0 < c → c ≤ d → d < quadraticOrbitEndpoint ρ →
      (μ : Measure ℝ).real (Ioc c d) = ∫ y in c..d, cauchyDensity μ y) ∧
    (∀ y ∈ Ioo 0 (quadraticOrbitEndpoint ρ), 0 < cauchyDensity μ y) ∧
    Tendsto (fun y => cauchyDensity μ y / √(quadraticOrbitEndpoint ρ - y))
      (𝓝[<] quadraticOrbitEndpoint ρ)
      (𝓝 ((quadraticOrbitEndpoint ρ)⁻¹ / (π * √(quadraticOrbitEdgeCurvature ρ)))) ∧
    Tendsto (fun y => √y * cauchyDensity μ y) (𝓝[>] 0)
      (𝓝 (π * √(quadraticOrbitLowerEdgeConst ρ))⁻¹) := by
  have hc := hP.limit_compl_Icc_endpoint hρ.le hγ ν hm hν hlim
  have hmom := hP.integral_pow_limit hρ.le hγ ν hm hν hlim
  exact ⟨fun _ _ hc0 hcd hd => measureReal_Ioc_eq_integral_of_quadraticOrbit hρ hc hmom hc0 hcd hd,
    fun _ hy => cauchyDensity_pos_of_quadraticOrbit hρ hc hmom hy.1 hy.2,
    tendsto_cauchyDensity_div_sqrt hρ hc hmom, tendsto_sqrt_mul_cauchyDensity hρ hc hmom⟩

end RealRooted
