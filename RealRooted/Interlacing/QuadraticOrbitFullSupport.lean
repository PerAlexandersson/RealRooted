module

public import RealRooted.Interlacing.QuadraticOrbitEndpoint
public import RealRooted.Mathlib.MeasureTheory.Measure.CauchyTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import RealRooted.Interlacing.QuadraticOrbitMarchenkoPastur
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Full support of the limiting root measure of a quadratic differential orbit

For `2 ≤ ρ` and `0 ≤ γ` the empirical root measures of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` converge weakly to a probability measure `μ_ρ`
with moments `m_k = quadraticOrbitLimitMoment ρ k` living on `[0, b(ρ)]`, and `b(ρ)` is the
top of its support (`IsQuadraticDifferentialOrbit.tendsto_rootMeasure_endpoint`).  RealRooted
issue #2114, §3, states that the support is the whole interval `[0, b(ρ)]`: there is no gap.
At `ρ = 2` this follows from the explicit Marchenko–Pastur density
(`IsQuadraticDifferentialOrbit.limit_Ioo_pos_of_two`); this file proves it for `ρ > 2` by the
analytic continuation argument of the issue.

* `quadraticOrbitLogPrimitive`, `quadraticOrbitComplexInverse`: the complex logarithmic primitive
  `H(u) = (log (1 - u / r₊) - log (1 - u / r₋)) / κ` of `1 / q`, `q(u) = 1 - ρ u + u²`,
  `r_± = (ρ ± κ) / 2`, `κ = √(ρ² - 4)`, and `φ = q H`;
  `hasDerivAt_quadraticOrbitLogPrimitive`: `H' = 1 / q` off the ray `[r₋, ∞)`;
  `analyticAt_quadraticOrbitComplexInverse`: `φ` is holomorphic off that ray;
  `continuousWithinAt_quadraticOrbitComplexInverse`: `φ` extends continuously from the lower
  half-plane to every real point (with the value `0` at `r_±`);
* `quadraticOrbitComplexInverse_cauchyTransform`: for every probability measure `μ` on
  `[0, b(ρ)]` with the moments `m_k`, the Cauchy transform `G = cauchyTransform μ` satisfies
  `φ (G z) = 1 / z` on the whole upper half-plane;
* `mem_support_of_quadraticOrbitLimitMoment`: such a measure has every point of `(0, b(ρ))` in its
  support;
* `IsQuadraticDifferentialOrbit.limit_Ioo_pos`, `IsQuadraticDifferentialOrbit.support_limit`,
  `IsQuadraticDifferentialOrbit.tendsto_rootMeasure_support`: for `ρ ≥ 2` every weak limit of the
  empirical root measures charges every open subinterval of `[0, b(ρ)]`, and its support is
  exactly `[0, b(ρ)]` (issue #2114, §3).

## Proof

On `(b, ∞)` the Laurent expansion of `G` (`hasSum_cauchyTransform`) is the inverse series
`u(1 / y) = ∑ m_k y ^ -(k + 1)` of #2110, and `φ (u t) = t` for `0 ≤ t < 1 / b`
(`IsPrimitive.phi_ev` of `QuadraticOrbitEndpoint`), with `u t` below the first critical point `a`
of `φ`.  Both `φ ∘ G` and `z ↦ 1 / z` are holomorphic on the connected union of the upper
half-plane (where `Im G < 0`, so `G` avoids the cut of `φ`) and a small disc around `b + 1`, and
they agree on real points; the identity theorem gives `φ (G z) = 1 / z` on the upper half-plane.

If some `y ∈ (0, b)` were outside the support, `G` would be holomorphic at `y` with a real value
`g = G y`.  Letting `z = y + i ε → y` gives `φ (G z) → φ(g)` (boundary value from the lower
half-plane) and `1 / z → 1 / y > 1 / b`.  But for real `g`:
* `g < r₋`: `φ(g)` is the real function of `QuadraticOrbitEndpoint`, which is negative for
  `g < 0`, increases on `[0, a]` to `φ(a) = 1 / b` and decreases on `[a, r₋)`;
* `g ∈ {r₋, r₊}`: `φ(g) = 0`;
* `r₋ < g < r₊`: `Im φ(g) = -π q(g) / κ ≠ 0`;
* `g > r₊`: `φ(g) = q(g) (log (g / r₊ - 1) - log (g / r₋ - 1)) / κ < 0`.

The real-variable facts about `φ`, `edgeH`, `edgeF`, the inverse series and `OnDisc` are the
private API of `QuadraticOrbitEndpoint` and `QuadraticOrbitPringsheim`, imported with
`import all`.  The edge behaviour (§4) and the critical strip (§5) are in
`QuadraticOrbitEdges` and `QuadraticOrbitCriticalStrip`.
-/

public section

open Complex Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### The complex primitive and `φ = q H` -/

/-- The complex logarithmic primitive of `1 / q(u)`, `q(u) = 1 - ρ u + u²` (RealRooted issue
#2114, §3): `H(u) = (log (1 - u / r₊) - log (1 - u / r₋)) / κ` with `κ = √(ρ² - 4)` and
`r_± = (ρ ± κ) / 2` the roots of `q`, using the principal branch of `Complex.log`.  For `ρ > 2`
it is holomorphic off the ray `[r₋, ∞)` with `H' = 1 / q`
(`hasDerivAt_quadraticOrbitLogPrimitive`), and it vanishes at `0`. -/
def quadraticOrbitLogPrimitive (ρ : ℝ) (u : ℂ) : ℂ :=
  (log (1 - u / (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) -
    log (1 - u / (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ))) / (√(ρ ^ 2 - 4) : ℂ)

/-- The complex form `φ(u) = q(u) H(u)` of the analytic inverse of the moment series of the
quadratic differential orbit (RealRooted issue #2114, §2–§3), with `q(u) = 1 - ρ u + u²` and
`H = quadraticOrbitLogPrimitive ρ`. -/
def quadraticOrbitComplexInverse (ρ : ℝ) (u : ℂ) : ℂ :=
  (1 - ρ * u + u ^ 2) * quadraticOrbitLogPrimitive ρ u

/-- `0 < r₋ < r₊` and `r₋ r₊ = 1`. -/
private lemma rootFacts {ρ : ℝ} (hρ : 2 < ρ) :
    0 < (ρ - √(ρ ^ 2 - 4)) / 2 ∧ (ρ - √(ρ ^ 2 - 4)) / 2 < (ρ + √(ρ ^ 2 - 4)) / 2 ∧
      (ρ - √(ρ ^ 2 - 4)) / 2 * ((ρ + √(ρ ^ 2 - 4)) / 2) = 1 := by
  obtain ⟨hκ, hκsq, hκρ⟩ := sqrt_facts hρ
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination (-1 / 4 : ℝ) * hκsq

/-- `q(u) = (u - r₊) (u - r₋)`. -/
private lemma q_factor {ρ : ℝ} (hρ : 2 < ρ) (u : ℂ) :
    1 - ρ * u + u ^ 2 =
      (u - (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) * (u - (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) := by
  obtain ⟨-, hκsq, -⟩ := sqrt_facts hρ
  have h : ((√(ρ ^ 2 - 4) : ℝ) : ℂ) ^ 2 = (ρ : ℂ) ^ 2 - 4 := by exact_mod_cast hκsq
  push_cast
  linear_combination (1 / 4 : ℂ) * h

/-- Off the ray `[r₋, ∞)`, `1 - u / r` lies in the slit plane for every `r ≥ r₋`. -/
private lemma slit_of {ρ : ℝ} (hρ : 2 < ρ) {u : ℂ}
    (hu : u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0) {r : ℝ} (hr : (ρ - √(ρ ^ 2 - 4)) / 2 ≤ r) :
    1 - u / (r : ℂ) ∈ slitPlane := by
  obtain ⟨hm, -, -⟩ := rootFacts hρ
  have hr0 : 0 < r := hm.trans_le hr
  rw [mem_slitPlane_iff]
  rcases hu with hu | hu
  · left
    simp only [sub_re, one_re, div_ofReal_re]
    rw [sub_pos, div_lt_one hr0]
    linarith
  · right
    simp only [sub_im, one_im, div_ofReal_im, zero_sub, neg_ne_zero]
    exact div_ne_zero hu hr0.ne'

/-- The algebra behind `H' = 1 / q`. -/
private lemma deriv_algebra {u p m k : ℂ} (hp : p ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0)
    (hup : u - p ≠ 0) (hum : u - m ≠ 0) (hkpm : p - m = k) :
    (-(1 / p) / (1 - u / p) - -(1 / m) / (1 - u / m)) / k = 1 / ((u - p) * (u - m)) := by
  have h1 : 1 - u / p = -(u - p) / p := by
    field_simp
    ring
  have h2 : 1 - u / m = -(u - m) / m := by
    field_simp
    ring
  rw [h1, h2, ← hkpm]
  have hpm : p - m ≠ 0 := hkpm ▸ hk
  field_simp
  ring

/-- **`H' = 1 / q`** off the ray `[r₋, ∞)`, for `ρ > 2`. -/
theorem hasDerivAt_quadraticOrbitLogPrimitive {ρ : ℝ} (hρ : 2 < ρ) {u : ℂ}
    (hu : u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0) :
    HasDerivAt (quadraticOrbitLogPrimitive ρ) (1 / (1 - ρ * u + u ^ 2)) u := by
  obtain ⟨hm, hlt, -⟩ := rootFacts hρ
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  have hA := slit_of hρ hu hlt.le
  have hB := slit_of hρ hu le_rfl
  have hd : ∀ r : ℝ, HasDerivAt (fun u : ℂ => 1 - u / (r : ℂ)) (-(1 / (r : ℂ))) u := fun r => by
    simpa using ((hasDerivAt_id u).div_const (r : ℂ)).const_sub 1
  have h := (((hd _).clog hA).sub ((hd _).clog hB)).div_const ((√(ρ ^ 2 - 4) : ℝ) : ℂ)
  refine h.congr_deriv ?_
  have hne : ∀ r : ℝ, (ρ - √(ρ ^ 2 - 4)) / 2 ≤ r → u - (r : ℂ) ≠ 0 := fun r hr h0 => by
    have hu' : u = r := sub_eq_zero.1 h0
    rcases hu with hu | hu
    · rw [hu', ofReal_re] at hu
      linarith
    · rw [hu', ofReal_im] at hu
      exact hu rfl
  rw [q_factor hρ u]
  refine deriv_algebra (ofReal_ne_zero.2 (by linarith)) (ofReal_ne_zero.2 hm.ne')
    (ofReal_ne_zero.2 hκ.ne') (hne _ hlt.le) (hne _ le_rfl) ?_
  push_cast
  ring

/-- **`φ` is holomorphic off the ray `[r₋, ∞)`**, for `ρ > 2`. -/
theorem analyticAt_quadraticOrbitComplexInverse {ρ : ℝ} (hρ : 2 < ρ) {u : ℂ}
    (hu : u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0) :
    AnalyticAt ℂ (quadraticOrbitComplexInverse ρ) u := by
  obtain ⟨-, hlt, -⟩ := rootFacts hρ
  have hA := slit_of hρ hu hlt.le
  have hB := slit_of hρ hu le_rfl
  have hw : ∀ r : ℝ, AnalyticAt ℂ (fun u : ℂ => 1 - u / (r : ℂ)) u := fun r => by fun_prop
  have hq : AnalyticAt ℂ (fun u : ℂ => 1 - ρ * u + u ^ 2) u := by fun_prop
  exact hq.mul ((((hw _).clog hA).sub ((hw _).clog hB)).div_const)

/-! ### Boundary values of `φ` from the lower half-plane -/

/-- `w log w → 0` as `w → 0` in `ℂ`. -/
private lemma tendsto_mul_clog_zero : Tendsto (fun w : ℂ => w * log w) (𝓝 0) (𝓝 0) := by
  have hb : ∀ w : ℂ, ‖w * log w‖ ≤ |‖w‖ * Real.log ‖w‖| + π * ‖w‖ := fun w => by
    rw [norm_mul]
    have h1 : ‖log w‖ ≤ |Real.log ‖w‖| + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      gcongr
      exact abs_arg_le_pi w
    calc ‖w‖ * ‖log w‖ ≤ ‖w‖ * (|Real.log ‖w‖| + π) := by gcongr
      _ = |‖w‖ * Real.log ‖w‖| + π * ‖w‖ := by rw [abs_mul, abs_norm]; ring
  refine squeeze_zero_norm hb ?_
  have h0 : Tendsto (fun w : ℂ => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : ℂ)
  have h2 : Tendsto (fun w : ℂ => π * ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).const_mul π
  simpa using h0.abs.add h2

/-- `(u - c) (u - r) log (1 - u / r)` extends continuously from the lower half-plane to every
real point. -/
private lemma continuousWithinAt_mul_clog {r : ℝ} (hr : 0 < r) (c : ℂ) (g : ℝ) :
    ContinuousWithinAt (fun u : ℂ => (u - c) * (u - r) * log (1 - u / r)) {u | u.im ≤ 0} g := by
  have hw : Continuous fun u : ℂ => 1 - u / (r : ℂ) := by fun_prop
  have hpoly : Continuous fun u : ℂ => (u - c) * (u - r) := by fun_prop
  rcases lt_trichotomy g r with hg | rfl | hg
  · have hs : 1 - (g : ℂ) / r ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      simp only [sub_re, one_re, div_ofReal_re, ofReal_re]
      rw [sub_pos, div_lt_one hr]
      exact hg
    exact (hpoly.continuousAt.mul (hw.continuousAt.clog hs)).continuousWithinAt
  · have hr0 : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have h1 : Tendsto (fun u : ℂ => 1 - u / (g : ℂ)) (𝓝 (g : ℂ)) (𝓝 0) := by
      simpa [div_self hr0] using hw.tendsto (g : ℂ)
    have h2 := (tendsto_mul_clog_zero.comp h1).const_mul (-(g : ℂ))
    have h3 : Tendsto (fun u : ℂ => u - c) (𝓝 (g : ℂ)) (𝓝 ((g : ℂ) - c)) :=
      (continuous_id.sub continuous_const).tendsto _
    have h4 := h3.mul h2
    rw [mul_zero, mul_zero] at h4
    have hlim : Tendsto (fun u : ℂ => (u - c) * (u - g) * log (1 - u / g)) (𝓝 (g : ℂ)) (𝓝 0) := by
      refine h4.congr fun u => ?_
      simp only [Function.comp_apply]
      have : -(g : ℂ) * (1 - u / g) = u - g := by
        field_simp
        ring
      rw [← mul_assoc (-(g : ℂ)), this]
      ring
    refine ContinuousAt.continuousWithinAt ?_
    change Tendsto _ _ (𝓝 (((g : ℂ) - c) * ((g : ℂ) - g) * log (1 - (g : ℂ) / g)))
    rw [sub_self, mul_zero, zero_mul]
    exact hlim
  · have hre : (1 - (g : ℂ) / r).re < 0 := by
      simp only [sub_re, one_re, div_ofReal_re, ofReal_re]
      rw [sub_neg, one_lt_div hr]
      exact hg
    have him : (1 - (g : ℂ) / r).im = 0 := by simp
    have hmaps : MapsTo (fun u : ℂ => 1 - u / (r : ℂ)) {u | u.im ≤ 0} {w | 0 ≤ w.im} :=
      fun u hu => by
        simp only [mem_ofPred_eq, sub_im, one_im, div_ofReal_im, zero_sub] at hu ⊢
        rw [neg_nonneg]
        exact div_nonpos_of_nonpos_of_nonneg hu hr.le
    exact hpoly.continuousWithinAt.mul
      ((continuousWithinAt_log_of_re_neg_of_im_zero hre him).comp
        (f := fun u : ℂ => 1 - u / (r : ℂ)) hw.continuousWithinAt hmaps)

/-- `φ(u) = ((u - r₋) (u - r₊) log (1 - u / r₊) - (u - r₊) (u - r₋) log (1 - u / r₋)) / κ`. -/
private lemma complexInverse_eq {ρ : ℝ} (hρ : 2 < ρ) (u : ℂ) :
    quadraticOrbitComplexInverse ρ u =
      ((u - (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) * (u - (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) *
          log (1 - u / (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) -
        (u - (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) * (u - (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) *
          log (1 - u / (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ))) / (√(ρ ^ 2 - 4) : ℂ) := by
  rw [quadraticOrbitComplexInverse, quadraticOrbitLogPrimitive, q_factor hρ u]
  ring

/-- **Boundary values of `φ`.**  For `ρ > 2`, `φ` extends continuously from the closed lower
half-plane to every real point `g`, with value `φ(g)` (the principal-branch formula, which
gives the boundary value from below on the cut, and `0` at the roots `r_±` of `q`). -/
theorem continuousWithinAt_quadraticOrbitComplexInverse {ρ : ℝ} (hρ : 2 < ρ) (g : ℝ) :
    ContinuousWithinAt (quadraticOrbitComplexInverse ρ) {u | u.im ≤ 0} g := by
  obtain ⟨hm, hlt, -⟩ := rootFacts hρ
  have hf : quadraticOrbitComplexInverse ρ = fun u => _ := funext (complexInverse_eq hρ)
  rw [hf]
  exact ((continuousWithinAt_mul_clog (hm.trans hlt) _ g).sub
    (continuousWithinAt_mul_clog hm _ g)).div_const _

/-! ### Real values of `φ` -/

/-- On `(-∞, r₋)` the complex primitive is the real primitive `edgeH` of
`QuadraticOrbitEndpoint`. -/
private lemma logPrimitive_ofReal {ρ : ℝ} (hρ : 2 < ρ) {x : ℝ}
    (hx : x < (ρ - √(ρ ^ 2 - 4)) / 2) : quadraticOrbitLogPrimitive ρ x = (edgeH ρ x : ℂ) := by
  obtain ⟨hκ, -, hκρ⟩ := sqrt_facts hρ
  obtain ⟨hm, -, -⟩ := rootFacts hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  have hA : 0 < 1 - x / ((ρ + κ) / 2) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hB : 0 < 1 - x / ((ρ - κ) / 2) := by
    rw [sub_pos, div_lt_one hm]
    exact hx
  have hv : 1 < (ρ - 2 * x) / κ := by
    rw [one_lt_div hκ]
    linarith
  have hv0 : 1 < ρ / κ := (one_lt_div hκ).2 hκρ
  have h1 : ρ - κ - 2 * x ≠ 0 := by linarith
  have h2 : ρ - 2 * x - κ ≠ 0 := by linarith
  have h3 : ρ - κ ≠ 0 := by linarith
  have h4 : ρ + κ ≠ 0 := by linarith
  have h5 : ρ - 2 * x + κ ≠ 0 := by linarith
  have hreal : (Real.log (1 - x / ((ρ + κ) / 2)) - Real.log (1 - x / ((ρ - κ) / 2))) / κ =
      edgeH ρ x := by
    rw [edgeH, ← hκdef, logRatio_eq hv, logRatio_eq hv0, ← Real.log_div hA.ne' hB.ne',
      ← Real.log_div (div_pos (by linarith) (by linarith)).ne'
        (div_pos (by linarith) (by linarith)).ne', div_left_inj₀ hκ.ne']
    congr 1
    field_simp
    ring
  have e1 : (1 : ℂ) - (x : ℂ) / (((ρ + κ) / 2 : ℝ) : ℂ) = ((1 - x / ((ρ + κ) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (1 : ℂ) - (x : ℂ) / (((ρ - κ) / 2 : ℝ) : ℂ) = ((1 - x / ((ρ - κ) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [quadraticOrbitLogPrimitive, ← hκdef, e1, e2, ← ofReal_log hA.le, ← ofReal_log hB.le, ← hreal]
  push_cast
  ring

/-- On `(-∞, r₋)`, `φ` is the real function `phi ρ (edgeH ρ)` of `QuadraticOrbitEndpoint`. -/
private lemma complexInverse_ofReal {ρ : ℝ} (hρ : 2 < ρ) {x : ℝ}
    (hx : x < (ρ - √(ρ ^ 2 - 4)) / 2) :
    quadraticOrbitComplexInverse ρ x = (phi ρ (edgeH ρ) x : ℂ) := by
  rw [quadraticOrbitComplexInverse, logPrimitive_ofReal hρ hx, phi]
  push_cast
  ring

/-- `φ` at a real point `g`, with real logarithm arguments. -/
private lemma complexInverse_ofReal_eq {ρ : ℝ} (hρ : 2 < ρ) (g : ℝ) :
    quadraticOrbitComplexInverse ρ g =
      (((g - (ρ + √(ρ ^ 2 - 4)) / 2) * (g - (ρ - √(ρ ^ 2 - 4)) / 2) : ℝ) : ℂ) *
        (log ((1 - g / ((ρ + √(ρ ^ 2 - 4)) / 2) : ℝ) : ℂ) -
          log ((1 - g / ((ρ - √(ρ ^ 2 - 4)) / 2) : ℝ) : ℂ)) / (√(ρ ^ 2 - 4) : ℂ) := by
  rw [quadraticOrbitComplexInverse, quadraticOrbitLogPrimitive, q_factor hρ]
  push_cast
  ring

/-- **On the cut `[r₋, ∞)`, `φ` takes no positive real value.**  It vanishes at `r_±`, is
nonreal on `(r₋, r₊)` and negative on `(r₊, ∞)`. -/
private lemma complexInverse_ne_of_le {ρ : ℝ} (hρ : 2 < ρ) {g : ℝ}
    (hg : (ρ - √(ρ ^ 2 - 4)) / 2 ≤ g) {s : ℝ} (hs : 0 < s) :
    quadraticOrbitComplexInverse ρ g ≠ s := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hm, hlt, -⟩ := rootFacts hρ
  rw [complexInverse_ofReal_eq hρ g]
  set κ := √(ρ ^ 2 - 4)
  set rp := (ρ + κ) / 2
  set rm := (ρ - κ) / 2
  intro h
  by_cases hQ : (g - rp) * (g - rm) = 0
  · rw [hQ, ofReal_zero, zero_mul, zero_div] at h
    exact hs.ne' (ofReal_eq_zero.1 h.symm)
  have hgm : rm < g := lt_of_le_of_ne hg fun h' => hQ (by rw [h', sub_self, mul_zero])
  rcases lt_or_gt_of_ne (fun h' : g = rp => hQ (by rw [h', sub_self, zero_mul])) with hgp | hgp
  · have him := congrArg im h
    rw [div_ofReal_im, im_ofReal_mul, sub_im, log_im, log_im,
      arg_ofReal_of_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; exact hgp.le),
      arg_ofReal_of_neg (by rw [sub_neg, one_lt_div hm]; exact hgm), ofReal_im] at him
    have hQneg : (g - rp) * (g - rm) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have : (g - rp) * (g - rm) * (0 - π) / κ ≠ 0 :=
      div_ne_zero (mul_ne_zero hQneg.ne (by linarith [Real.pi_pos])) hκ.ne'
    exact this him
  · have hre := congrArg re h
    rw [div_ofReal_re, re_ofReal_mul, sub_re, log_ofReal_re, log_ofReal_re, ofReal_re,
      ← Real.log_neg_eq_log (1 - g / rp), ← Real.log_neg_eq_log (1 - g / rm)] at hre
    have hp0 : 0 < -(1 - g / rp) := by
      rw [neg_pos, sub_neg, one_lt_div (by linarith)]
      exact hgp
    have hlog : Real.log (-(1 - g / rp)) < Real.log (-(1 - g / rm)) := by
      refine Real.log_lt_log hp0 ?_
      have : g / rp < g / rm := div_lt_div_of_pos_left (by linarith) hm hlt
      linarith
    have hQpos : 0 < (g - rp) * (g - rm) := mul_pos (by linarith) (by linarith)
    have : (g - rp) * (g - rm) * (Real.log (-(1 - g / rp)) - Real.log (-(1 - g / rm))) / κ < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hQpos (by linarith)) hκ
    linarith

/-- The first positive critical point `a` of `φ` on `[0, r₋)`: `φ' > 0` on `[0, a)`,
`φ' < 0` on `(a, r₋)` and `φ a = 1 / b(ρ)`.  The first two items and the last are the
computation of `radius_gt_two` in `QuadraticOrbitEndpoint`. -/
private lemma critical_data {ρ : ℝ} (hρ : 2 < ρ) :
    ∃ a, 0 < a ∧ a < (ρ - √(ρ ^ 2 - 4)) / 2 ∧
      (∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * edgeH ρ x + 1) ∧
      (∀ x ∈ Ioo a ((ρ - √(ρ ^ 2 - 4)) / 2), (2 * x - ρ) * edgeH ρ x + 1 < 0) ∧
      phi ρ (edgeH ρ) a = (quadraticOrbitEndpoint ρ)⁻¹ := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hwρ := edgeParam_lt hρ
  have hFw := edgeF_edgeParam hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  set w := quadraticOrbitEdgeParam ρ with hwdef
  set η := Real.arcosh (ρ / 2) with hηdef
  set a := (ρ - κ * w) / 2 with hadef
  have hva : (ρ - 2 * a) / κ = w := by
    rw [hadef]
    field_simp
    ring
  have ha0 : 0 < a := by
    have := (lt_div_iff₀ hκ).1 hwρ
    rw [hadef]
    linarith
  have har : a < (ρ - κ) / 2 := by
    rw [hadef]
    nlinarith
  have hcrit : (2 * a - ρ) * edgeH ρ a + 1 = 0 := by
    have h := edgeH_deriv_eq hρ a
    rw [← hκdef, hva, ← hηdef] at h
    have hL : logRatio w - 2 * η = w⁻¹ := by
      have h' := hFw
      rw [edgeF, mul_inv] at h'
      linarith
    rw [h, hL, mul_inv_cancel₀ (by linarith), sub_self]
  have hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * edgeH ρ x + 1 := by
    intro x hx
    have h := edgeH_deriv_eq hρ x
    rw [← hκdef] at h
    rw [h]
    set v := (ρ - 2 * x) / κ with hvdef
    have hvw : w < v := by
      rw [hvdef, lt_div_iff₀ hκ]
      linarith [hx.2]
    have hF := strictAntiOn_edgeF hw1 (hw1.trans hvw) hvw
    rw [hFw, edgeF] at hF
    have hv0 : 0 < v := by linarith
    have h2v : (2 * v)⁻¹ = v⁻¹ / 2 := by
      rw [mul_inv]
      ring
    have hlt : logRatio v - 2 * η < v⁻¹ := by linarith
    have : v * (logRatio v - 2 * η) < 1 := by
      calc v * (logRatio v - 2 * η) < v * v⁻¹ := mul_lt_mul_of_pos_left hlt hv0
        _ = 1 := mul_inv_cancel₀ hv0.ne'
    linarith
  have hneg : ∀ x ∈ Ioo a ((ρ - κ) / 2), (2 * x - ρ) * edgeH ρ x + 1 < 0 := by
    intro x hx
    have h := edgeH_deriv_eq hρ x
    rw [← hκdef] at h
    rw [h]
    set v := (ρ - 2 * x) / κ with hvdef
    have hvw : v < w := by
      rw [hvdef, div_lt_iff₀ hκ]
      linarith [hx.1]
    have hv1 : 1 < v := by
      rw [hvdef, one_lt_div hκ]
      linarith [hx.2]
    have hF := strictAntiOn_edgeF hv1 hw1 hvw
    rw [hFw, edgeF] at hF
    have hv0 : 0 < v := by linarith
    have h2v : (2 * v)⁻¹ = v⁻¹ / 2 := by
      rw [mul_inv]
      ring
    have hgt : v⁻¹ < logRatio v - 2 * η := by linarith
    have : 1 < v * (logRatio v - 2 * η) := by
      calc 1 = v * v⁻¹ := (mul_inv_cancel₀ hv0.ne').symm
        _ < v * (logRatio v - 2 * η) := mul_lt_mul_of_pos_left hgt hv0
    linarith
  have hφ : phi ρ (edgeH ρ) a = (quadraticOrbitEndpoint ρ)⁻¹ := by
    have hHa : edgeH ρ a = (κ * w)⁻¹ := by
      have h2a : 2 * a - ρ = -(κ * w) := by
        rw [hadef]
        ring
      rw [h2a] at hcrit
      exact eq_inv_of_mul_eq_one_left (by linear_combination -hcrit)
    have hq := q_eq hρ a
    rw [← hκdef, hva] at hq
    rw [quadraticOrbitEndpoint_of_two_lt hρ, ← hκdef, ← hwdef, phi, hHa, hq]
    have hw0 : w ≠ 0 := by linarith
    have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
  exact ⟨a, ha0, har, hpos, hneg, hφ⟩

/-- **`φ < 1 / y` on `(-∞, r₋)` for `0 < y < b(ρ)`.**  `φ` is negative on `(-∞, 0)` and
bounded by its critical value `φ(a) = 1 / b(ρ)` on `[0, r₋)`. -/
private lemma phi_lt_inv {ρ : ℝ} (hρ : 2 < ρ) {x y : ℝ} (hx : x < (ρ - √(ρ ^ 2 - 4)) / 2)
    (hy0 : 0 < y) (hyb : y < quadraticOrbitEndpoint ρ) : phi ρ (edgeH ρ) x < y⁻¹ := by
  obtain ⟨a, ha0, har, hpos, hneg, hφa⟩ := critical_data hρ
  obtain ⟨hm, -, -⟩ := rootFacts hρ
  have hH := isPrimitive_edgeH hρ
  have hinv : phi ρ (edgeH ρ) a < y⁻¹ := by
    rw [hφa]
    exact inv_strictAnti₀ hy0 hyb
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hmono : StrictMonoOn (edgeH ρ) (Icc x 0) := strictMonoOn_of_deriv_pos (convex_Icc x 0)
        (fun t ht => (hH.hasDerivAt t (by linarith [ht.2])).continuousAt.continuousWithinAt)
        fun t ht => by
          rw [interior_Icc] at ht
          rw [(hH.hasDerivAt t (by linarith [ht.2])).deriv]
          exact one_div_pos.2 (hH.q_pos t (by linarith [ht.2]))
    have hHx := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
    rw [hH.eq_zero] at hHx
    have : phi ρ (edgeH ρ) x < 0 := mul_neg_of_pos_of_neg (hH.q_pos x hx) hHx
    linarith [inv_pos.2 hy0]
  · refine lt_of_le_of_lt ?_ hinv
    rcases le_total x a with hxa | hxa
    · exact (hH.strictMonoOn_phi har hpos).monotoneOn ⟨hx0, hxa⟩ ⟨ha0.le, le_rfl⟩ hxa
    · have hanti : StrictAntiOn (phi ρ (edgeH ρ)) (Icc a x) :=
        strictAntiOn_of_deriv_neg (convex_Icc a x)
          (fun t ht => (hH.hasDerivAt_phi (by linarith [ht.2])).continuousAt.continuousWithinAt)
          fun t ht => by
            rw [interior_Icc] at ht
            rw [(hH.hasDerivAt_phi (by linarith [ht.2])).deriv]
            exact hneg t ⟨ht.1, by linarith [ht.2]⟩
      exact hanti.antitoneOn ⟨le_rfl, hxa⟩ ⟨hxa, le_rfl⟩ hxa

/-! ### The Cauchy transform of a measure with the limiting moments -/

open PowerSeries in
/-- The inverse series `u(t) = ∑ m_k t ^ (k + 1)`, summed where `∑ m_k t ^ k` converges. -/
private lemma hasSum_ev_inverseSeries {ρ t : ℝ}
    (hs : Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k) :
    HasSum (fun k => quadraticOrbitLimitMoment ρ k * t ^ (k + 1)) (ev (inverseSeries ρ) t) := by
  have h : HasSum (fun n => coeff n (inverseSeries ρ) * t ^ n) (ev (inverseSeries ρ) t) :=
    ((summable_inverseSeries_iff ρ t).2 hs).hasSum
  have h0 : coeff 0 (inverseSeries ρ) = 0 := by rw [inverseSeries, coeff_zero_X_mul]
  have h1 : ∀ n, coeff (n + 1) (inverseSeries ρ) = quadraticOrbitLimitMoment ρ n := fun n => by
    rw [inverseSeries, coeff_succ_X_mul, momentSeries, coeff_mk]
  rw [← hasSum_nat_add_iff' 1] at h
  simpa only [Finset.range_one, Finset.sum_singleton, h0, h1, zero_mul, sub_zero] using h

open PowerSeries in
/-- The inverse series converges absolutely on `[0, 1 / b(ρ))`. -/
private lemma onDisc_endpoint {ρ : ℝ} (hρ : 2 ≤ ρ) :
    OnDisc (quadraticOrbitEndpoint ρ)⁻¹ (inverseSeries ρ) := fun t ht0 hts => by
  have hb := quadraticOrbitEndpoint_pos hρ
  have htb : t * quadraticOrbitEndpoint ρ < 1 := by
    have := mul_lt_mul_of_pos_right hts hb
    rwa [inv_mul_cancel₀ hb.ne'] at this
  exact ((summable_inverseSeries_iff ρ t).2 (summable_quadraticOrbitLimitMoment hρ ht0 htb)).congr
    fun n => by rw [abs_of_nonneg (coeff_inverseSeries_nonneg hρ n)]

/-- For `y > b(ρ)`, the Cauchy transform is the inverse series at `1 / y`. -/
private lemma cauchyTransform_eq_ev {ρ : ℝ} (hρ : 2 ≤ ρ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ}
    (hy : quadraticOrbitEndpoint ρ < y) :
    cauchyTransform μ y = (ev (inverseSeries ρ) y⁻¹ : ℂ) := by
  have hb := quadraticOrbitEndpoint_pos hρ
  have hy0 : 0 < y := hb.trans hy
  have hR : ∀ᵐ x ∂μ, |x| ≤ quadraticOrbitEndpoint ρ :=
    (show ∀ᵐ x ∂μ, x ∈ Icc 0 (quadraticOrbitEndpoint ρ) from mem_ae_iff.2 hsupp).mono
      fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have h1 := hasSum_cauchyTransform hb.le hR (z := (y : ℂ))
    (by rwa [norm_real, Real.norm_of_nonneg hy0.le])
  simp only [hmom] at h1
  have hs := summable_quadraticOrbitLimitMoment hρ (inv_nonneg.2 hy0.le)
    (by rw [inv_mul_lt_iff₀ hy0, mul_one]; exact hy)
  have h2 : HasSum (fun k : ℕ => ((quadraticOrbitLimitMoment ρ k : ℝ) : ℂ) / (y : ℂ) ^ (k + 1))
      (ev (inverseSeries ρ) y⁻¹ : ℂ) := by
    convert Complex.hasSum_ofReal.2 (hasSum_ev_inverseSeries hs) using 1
    funext k
    push_cast
    rw [inv_pow, div_eq_mul_inv]
  exact h1.unique h2

/-- **`φ (G z) = 1 / z` on the upper half-plane (issue #2114, §3).**  For `ρ > 2` and a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`, the Cauchy transform
`G = cauchyTransform μ` satisfies `φ (G z) = 1 / z` whenever `Im z > 0`. -/
theorem quadraticOrbitComplexInverse_cauchyTransform {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {z : ℂ} (hz : 0 < z.im) :
    quadraticOrbitComplexInverse ρ (cauchyTransform μ z) = z⁻¹ := by
  obtain ⟨a, ha0, har, hpos, -, hφa⟩ := critical_data hρ
  have hH := isPrimitive_edgeH hρ
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hμ := IsProbabilityMeasure.ne_zero μ
  have hdisc := onDisc_endpoint (ρ := ρ) hρ.le
  have hreal : ∀ y : ℝ, quadraticOrbitEndpoint ρ < y → ev (inverseSeries ρ) y⁻¹ < a ∧
      quadraticOrbitComplexInverse ρ (cauchyTransform μ y) = (y : ℂ)⁻¹ := by
    intro y hy
    have hy0 : 0 < y := hb.trans hy
    have hyτ : y⁻¹ < (quadraticOrbitEndpoint ρ)⁻¹ := inv_strictAnti₀ hb hy
    have hlt := hH.ev_lt hρ.le hdisc ha0 har (inv_nonneg.2 hy0.le) hyτ (by rw [hφa]; exact hyτ)
    refine ⟨hlt, ?_⟩
    rw [cauchyTransform_eq_ev hρ.le hsupp hmom hy, complexInverse_ofReal hρ (hlt.trans har),
      hH.phi_ev hρ.le hdisc (inv_nonneg.2 hy0.le) hyτ (hlt.trans har), ofReal_inv]
  set S : Set ℂ := {u | u.re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ u.im ≠ 0} with hSdef
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_re continuous_const).union (isOpen_ne_fun continuous_im continuous_const)
  set Ω : Set ℂ := ((↑) '' μ.support)ᶜ with hΩ
  have hV : IsOpen (Ω ∩ cauchyTransform μ ⁻¹' S) :=
    (analyticOnNhd_cauchyTransform μ).continuousOn.isOpen_inter_preimage
      (isOpen_compl_image_support μ) hSopen
  have hsuppsub : μ.support ⊆ Icc 0 (quadraticOrbitEndpoint ρ) :=
    Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 hsupp)
  set y₀ := quadraticOrbitEndpoint ρ + 1 with hy₀
  have hy₀b : quadraticOrbitEndpoint ρ < y₀ := by linarith
  have hy₀V : (y₀ : ℂ) ∈ Ω ∩ cauchyTransform μ ⁻¹' S := by
    refine ⟨ofReal_notMem_image_support fun h => ?_, ?_⟩
    · linarith [(hsuppsub h).2]
    · change (cauchyTransform μ y₀).re < (ρ - √(ρ ^ 2 - 4)) / 2 ∨ _
      left
      rw [cauchyTransform_eq_ev hρ.le hsupp hmom hy₀b, ofReal_re]
      exact (hreal y₀ hy₀b).1.trans har
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV _ hy₀V
  set δ' := min δ 1 with hδ'def
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set U := {z : ℂ | 0 < z.im} ∪ Metric.ball (y₀ : ℂ) δ' with hUdef
  have hUsub : ∀ w ∈ U, w ∈ Ω ∩ cauchyTransform μ ⁻¹' S ∧ w ≠ 0 := by
    rintro w (hw | hw)
    · have hw' : 0 < w.im := hw
      refine ⟨⟨notMem_image_support_of_im_ne_zero hw'.ne',
        Or.inr (im_cauchyTransform_neg hμ hw').ne⟩, fun h => ?_⟩
      rw [h, zero_im] at hw'
      exact lt_irrefl _ hw'
    · refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hw), fun h => ?_⟩
      subst h
      rw [Metric.mem_ball, dist_zero_left, norm_real, Real.norm_of_nonneg (by linarith)] at hw
      linarith [min_le_right δ 1]
  have hFan : AnalyticOnNhd ℂ (quadraticOrbitComplexInverse ρ ∘ cauchyTransform μ) U :=
    fun w hw => (analyticAt_quadraticOrbitComplexInverse hρ (hUsub w hw).1.2).comp
      (analyticAt_cauchyTransform (hUsub w hw).1.1)
  have hInv : AnalyticOnNhd ℂ (fun w : ℂ => w⁻¹) U := fun w hw => analyticAt_inv (hUsub w hw).2
  have hU : IsPreconnected U := by
    refine IsPreconnected.union ((y₀ : ℂ) + ((δ' / 2 : ℝ) : ℂ) * I) ?_ ?_
      (convex_halfSpace_im_gt 0).isPreconnected (convex_ball _ _).isPreconnected
    · change 0 < ((y₀ : ℂ) + ((δ' / 2 : ℝ) : ℂ) * I).im
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, zero_add, mul_one]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (y₀ : ℂ),
      (quadraticOrbitComplexInverse ρ ∘ cauchyTransform μ) w = w⁻¹ := by
    have htend : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] y₀) (𝓝[≠] (y₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto y₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun y hy h => hy (ofReal_injective h)⟩
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hy₀b)] with y hy using (hreal y hy).2
  exact hFan.eqOn_of_preconnected_of_frequently_eq hInv hU
    (mem_union_right _ (Metric.mem_ball_self hδ')) hfreq (mem_union_left _ hz)

/-- **No gaps (issue #2114, §3, `ρ > 2`).**  A probability measure on `[0, b(ρ)]` with the
limiting moments `m_k` has every point of `(0, b(ρ))` in its support.  Otherwise the Cauchy
transform would be real at a gap point `y`, and the boundary value `φ (G y) = 1 / y > 1 / b(ρ)`
would be a positive real value of `φ` above its critical value. -/
theorem mem_support_of_quadraticOrbitLimitMoment {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) : y ∈ μ.support := by
  by_contra hy
  have hμ := IsProbabilityMeasure.ne_zero μ
  have hG := (analyticAt_cauchyTransform (ofReal_notMem_image_support hy)).continuousAt
  set g := ∫ x, (y - x)⁻¹ ∂μ with hg
  have hGy : cauchyTransform μ y = g := cauchyTransform_ofReal μ y
  set p : ℝ → ℂ := fun ε => (y : ℂ) + ε * I with hp
  have hpt : Tendsto p (𝓝[>] 0) (𝓝 (y : ℂ)) := by
    have : Continuous p := by fun_prop
    simpa [hp] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpim : ∀ ε : ℝ, 0 < ε → 0 < (p ε).im := fun ε hε => by simpa [hp] using hε
  have h1 : Tendsto (fun ε => quadraticOrbitComplexInverse ρ (cauchyTransform μ (p ε)))
      (𝓝[>] 0) (𝓝 (y : ℂ)⁻¹) := by
    refine (hpt.inv₀ (ofReal_ne_zero.2 hy0.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (quadraticOrbitComplexInverse_cauchyTransform hρ hsupp hmom (hpim ε hε)).symm
  have h2 : Tendsto (fun ε => cauchyTransform μ (p ε)) (𝓝[>] 0)
      (𝓝[{u | u.im ≤ 0}] (g : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hGy]
      exact hG.tendsto.comp hpt
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (im_cauchyTransform_neg hμ (hpim ε hε)).le
  have h3 := (continuousWithinAt_quadraticOrbitComplexInverse hρ g).tendsto.comp h2
  have heq : quadraticOrbitComplexInverse ρ g = ((y⁻¹ : ℝ) : ℂ) := by
    rw [ofReal_inv]
    exact tendsto_nhds_unique h3 h1
  rcases lt_or_ge g ((ρ - √(ρ ^ 2 - 4)) / 2) with hgr | hgr
  · rw [complexInverse_ofReal hρ hgr, ofReal_inj] at heq
    exact (phi_lt_inv hρ hgr hy0 hyb).ne heq
  · exact complexInverse_ne_of_le hρ hgr (inv_pos.2 hy0) heq

/-! ### Full support of the limiting root measure -/

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- **Every open subinterval of `[0, b(ρ)]` has positive mass (issue #2114, §3).**  For
`2 ≤ ρ`, `0 ≤ γ` and ranks `m k → ∞`, every weak limit of the empirical root measures charges
`(c, d)` whenever `0 ≤ c < d ≤ b(ρ)`.  At `ρ = 2` this is the Marchenko–Pastur law. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioo_pos (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {c d : ℝ} (hc : 0 ≤ c)
    (hcd : c < d) (hd : d ≤ quadraticOrbitEndpoint ρ) : 0 < (μ : Measure ℝ) (Ioo c d) := by
  rcases hρ.eq_or_lt with rfl | hρ'
  · rw [quadraticOrbitEndpoint_two] at hd
    exact hP.limit_Ioo_pos_of_two hγ ν hm hν hlim hc hcd hd
  · have hy := mem_support_of_quadraticOrbitLimitMoment hρ'
      (hP.limit_compl_Icc_endpoint hρ hγ ν hm hν hlim) (hP.integral_pow_limit hρ hγ ν hm hν hlim)
      (y := (c + d) / 2) (by linarith) (by linarith)
    exact (Measure.mem_support_iff_forall _).1 hy _ (Ioo_mem_nhds (by linarith) (by linarith))

/-- **Full support (issue #2114, §3).**  For `2 ≤ ρ`, `0 ≤ γ` and ranks `m k → ∞`, every weak
limit of the empirical root measures has support exactly `[0, b(ρ)]`. -/
theorem IsQuadraticDifferentialOrbit.support_limit (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ).support = Icc 0 (quadraticOrbitEndpoint ρ) := by
  have hb := quadraticOrbitEndpoint_pos hρ
  refine Subset.antisymm (Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (hP.limit_compl_Icc_endpoint hρ hγ ν hm hν hlim))) ?_
  rw [← closure_Ioo hb.ne]
  refine Measure.isClosed_support.closure_subset_iff.2 fun y hy => ?_
  refine (Measure.mem_support_iff_forall _).2 fun V hV => ?_
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hV
  refine lt_of_lt_of_le (hP.limit_Ioo_pos hρ hγ ν hm hν hlim (le_max_right l 0)
    (max_lt (lt_min (hl.trans hu) (hl.trans hy.2)) (lt_min (hy.1.trans hu) hb))
    (min_le_right u _)) (measure_mono fun x hx => hsub ⟨(le_max_left _ _).trans_lt hx.1,
      hx.2.trans_le (min_le_left _ _)⟩)

/-- **Weak convergence with full support (issue #2114, §§2–3).**  For `2 ≤ ρ`, `0 ≤ γ` and ranks
`m k → ∞`, the empirical root distributions converge weakly to a probability measure with
moments `m_j` whose support is exactly `[0, b(ρ)]`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure_support
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ).support = Icc 0 (quadraticOrbitEndpoint ρ) ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j) ∧
      Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, -, -, hmom, hlim⟩ := hP.tendsto_rootMeasure_endpoint hρ hγ ν hm hν
  exact ⟨μ, hP.support_limit hρ hγ ν hm hν hlim, hmom, hlim⟩

end RealRooted
