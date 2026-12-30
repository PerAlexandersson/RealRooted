module

public import RealRooted.Interlacing.QuadraticOrbitFullSupport
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import all RealRooted.Interlacing.QuadraticOrbitMarchenkoPastur
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Behaviour of the limiting root measure of a quadratic differential orbit at its edges

For `ρ > 2` and `0 ≤ γ` the empirical root measures of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` converge weakly to a probability measure `μ_ρ`
with moments `m_k = quadraticOrbitLimitMoment ρ k` and support exactly `[0, b(ρ)]`
(`IsQuadraticDifferentialOrbit.tendsto_rootMeasure_support`).  RealRooted issue #2114, §4,
describes `μ_ρ` near the edges `0` and `b(ρ)`.  With `κ = √(ρ² - 4)`, `w = w(ρ)`, the critical
point `a = (ρ - κ w) / 2` of `φ = q H`, `τ = φ(a) = 1 / b(ρ)`,
`A = (w² + 1) / (κ w (w² - 1))` (so `φ''(a) = -2 A`) and `h = 2 arcosh (ρ / 2) / κ`
(so `H(u) → -h` as `u → -∞`), the issue states that the density is asymptotic to
`τ / (π √A) √(b - y)` at `b` and to `1 / (π √(h y))` at `0`, with no atoms at the endpoints.

This file proves the analytic content of §4 on the real axis, where it does not need the
Stieltjes inversion formula, and the consequences for the measure that follow without it.
Write `G(y) = ∫ (y - x)⁻¹ dμ(x)` for the (real) Cauchy transform at real `y ∉ [0, b]`.

* `quadraticOrbitCriticalPoint`, `quadraticOrbitEdgeCurvature`, `quadraticOrbitLowerEdgeConst`:
  the constants `a`, `A` and `h`;
* `quadraticOrbitEdgeCurvature_pos`, `quadraticOrbitLowerEdgeConst_pos`: `A > 0`, `h > 0`;
* `tendsto_integral_inv_sub_endpoint`: `G(y) → a` as `y ↓ b`;
* `tendsto_sub_integral_inv_div_sqrt`: **upper edge**, `(a - G(b + s)) / √s → τ / √A` as
  `s ↓ 0` (square-root local inversion at the critical point);
* `tendsto_sqrt_mul_integral_inv_neg`: **lower edge**, `√s G(-s) → -1 / √h` as `s ↓ 0`, that is
  `G(z) ~ -1 / √(-h z)` along the negative axis;
* `measureReal_Icc_endpoint_le`, `eventually_measureReal_Icc_endpoint_le`: the mass of
  `[b - s, b]` is at most `2 s (a - G(b + s))`, hence `O(s^{3/2})` with constant `2 τ / √A`;
* `measureReal_Icc_zero_le_of_nonneg`, `eventually_measureReal_Icc_zero_le`: the mass of
  `[0, s]` is at most `-2 s G(-s)`, hence `O(√s)` with constant `2 / √h`;
* `measure_singleton_endpoint_eq_zero`, `measure_singleton_zero_eq_zero`: no atoms at `b` and
  `0`; `IsQuadraticDifferentialOrbit.limit_singleton_endpoint`,
  `IsQuadraticDifferentialOrbit.limit_singleton_zero`: the same for every weak limit of the
  empirical root measures and every `ρ ≥ 2` (at `ρ = 2` from the Marchenko–Pastur density);
* `IsQuadraticDifferentialOrbit.tendsto_rootMeasure_edges`: the limit theorem together with the
  edge bounds.

The exponents `3 / 2` and `1 / 2` are the ones of the issue (the integrated densities
`(2 / 3) τ / (π √A) s^{3/2}` and `(2 / π) √(s / h)`); the constants are not sharp.  The
pointwise density asymptotics themselves need the Stieltjes inversion formula and the
continuous extension of `G` from the upper half-plane to `(0, b)`, which are not formalized.

## Proof

Upper edge: for `y > b`, `G(y) = u(1 / y)` is the inverse series, below `a`, with
`φ (G y) = 1 / y`.  Monotonicity of `φ` on `[0, a]` gives `G(y) → a`, and l'Hôpital's rule with
`φ'(a) = 0` and `φ''(a) = -2 A` gives `(τ - φ(u)) / (a - u)² → A` as `u ↑ a`.  Since
`τ - 1 / y = (y - b) / (b y)`, we get `(a - G(y))² / (y - b) → τ² / A`.  For the mass bound,
`G(y) - G(b + s) = ∫ (b + s - y) / ((y - x) (b + s - x)) dμ ≥ μ[b - s, b] (b + s - y) /
((y - b + s) 2 s)` and `G(y) < a`; let `y ↓ b`.

Lower edge: for `y < 0`, `G` is holomorphic at `y` with a negative real value, and `φ(G z) = 1 / z`
on the upper half-plane (`quadraticOrbitComplexInverse_cauchyTransform`) gives
`φ(G y) = 1 / y` by continuity.  As `y ↑ 0`, `φ(G y) → -∞` forces `G(y) → -∞`, and
`φ(u) / u² = (q(u) / u²) H(u) → -h` as `u → -∞`.  Hence `-y G(y)² → 1 / h`.  For the mass bound,
`-G(-s) = ∫ (s + x)⁻¹ dμ ≥ μ[0, s] / (2 s)`.

The step `φ''(a) = -2 A` is the private lemma `hasDerivAt_phi_deriv`.  The real-variable facts
about `φ`, `edgeH`, the inverse series and the Cauchy transform are the private API of
`QuadraticOrbitEndpoint`, `QuadraticOrbitPringsheim` and `QuadraticOrbitFullSupport`, imported
with `import all`.
-/

public section

open Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### The constants -/

/-- The first positive critical point `a(ρ) = (ρ - κ w) / 2` of the analytic inverse
`φ = q H` of the moment series (RealRooted issue #2114, §2), with `κ = √(ρ² - 4)` and
`w = quadraticOrbitEdgeParam ρ`; meaningful for `ρ > 2`.  The limit of `G(y)` as `y ↓ b(ρ)`. -/
def quadraticOrbitCriticalPoint (ρ : ℝ) : ℝ :=
  (ρ - √(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ) / 2

/-- The curvature `A(ρ) = (w² + 1) / (κ w (w² - 1))` of `φ` at its critical point,
`φ''(a) = -2 A` (RealRooted issue #2114, §4), with `κ = √(ρ² - 4)` and
`w = quadraticOrbitEdgeParam ρ`; meaningful for `ρ > 2`. -/
def quadraticOrbitEdgeCurvature (ρ : ℝ) : ℝ :=
  (quadraticOrbitEdgeParam ρ ^ 2 + 1) /
    (√(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ * (quadraticOrbitEdgeParam ρ ^ 2 - 1))

/-- The constant `h(ρ) = 2 arcosh (ρ / 2) / κ`, `κ = √(ρ² - 4)`, of the lower edge
(RealRooted issue #2114, §4): `H(u) → -h` as `u → -∞`; meaningful for `ρ > 2`. -/
def quadraticOrbitLowerEdgeConst (ρ : ℝ) : ℝ := 2 * Real.arcosh (ρ / 2) / √(ρ ^ 2 - 4)

/-- `A(ρ) > 0` for `ρ > 2`. -/
theorem quadraticOrbitEdgeCurvature_pos {ρ : ℝ} (hρ : 2 < ρ) :
    0 < quadraticOrbitEdgeCurvature ρ := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hw2 : 0 < quadraticOrbitEdgeParam ρ ^ 2 - 1 := by nlinarith
  rw [quadraticOrbitEdgeCurvature]
  have : 0 < √(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ := mul_pos hκ (by linarith)
  positivity

/-- `h(ρ) > 0` for `ρ > 2`. -/
theorem quadraticOrbitLowerEdgeConst_pos {ρ : ℝ} (hρ : 2 < ρ) :
    0 < quadraticOrbitLowerEdgeConst ρ := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  have := Real.arcosh_pos (x := ρ / 2) (by linarith)
  rw [quadraticOrbitLowerEdgeConst]
  positivity

/-! ### The critical point -/

/-- The explicit critical point `a = (ρ - κ w) / 2` is the one of `critical_data`, with
`H(a) = 1 / (κ w)`. -/
private lemma critical_point {ρ : ℝ} (hρ : 2 < ρ) :
    0 < quadraticOrbitCriticalPoint ρ ∧
      quadraticOrbitCriticalPoint ρ < (ρ - √(ρ ^ 2 - 4)) / 2 ∧
      (∀ x ∈ Ico 0 (quadraticOrbitCriticalPoint ρ), 0 < (2 * x - ρ) * edgeH ρ x + 1) ∧
      (2 * quadraticOrbitCriticalPoint ρ - ρ) * edgeH ρ (quadraticOrbitCriticalPoint ρ) + 1 = 0 ∧
      phi ρ (edgeH ρ) (quadraticOrbitCriticalPoint ρ) = (quadraticOrbitEndpoint ρ)⁻¹ ∧
      edgeH ρ (quadraticOrbitCriticalPoint ρ) =
        (√(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ)⁻¹ := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hwρ := edgeParam_lt hρ
  have hFw := edgeF_edgeParam hρ
  obtain ⟨a', -, -, hpos, hneg, hφ⟩ := critical_data hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  set w := quadraticOrbitEdgeParam ρ with hwdef
  set a := quadraticOrbitCriticalPoint ρ with hadef
  have hva : (ρ - 2 * a) / κ = w := by
    rw [hadef, quadraticOrbitCriticalPoint]
    field_simp
    ring
  have ha0 : 0 < a := by
    have := (lt_div_iff₀ hκ).1 hwρ
    rw [hadef, quadraticOrbitCriticalPoint]
    linarith
  have har : a < (ρ - κ) / 2 := by
    rw [hadef, quadraticOrbitCriticalPoint]
    nlinarith
  have hcrit : (2 * a - ρ) * edgeH ρ a + 1 = 0 := by
    have h := edgeH_deriv_eq hρ a
    rw [← hκdef, hva] at h
    have hL : logRatio w - 2 * Real.arcosh (ρ / 2) = w⁻¹ := by
      have h' := hFw
      rw [edgeF, mul_inv] at h'
      linarith
    rw [h, hL, mul_inv_cancel₀ (by linarith), sub_self]
  have haa : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · exact absurd hcrit (hpos a ⟨ha0.le, h⟩).ne'
    · exact h
    · exact absurd hcrit (hneg a ⟨h, har⟩).ne
  refine ⟨ha0, har, haa ▸ hpos, hcrit, haa ▸ hφ, ?_⟩
  have h2a : 2 * a - ρ = -(κ * w) := by
    rw [hadef, quadraticOrbitCriticalPoint]
    ring
  rw [h2a] at hcrit
  exact eq_inv_of_mul_eq_one_left (by linear_combination -hcrit)

/-- **`φ''(a) = -2 A` (issue #2114, §4).**  The derivative `φ'(x) = (2 x - ρ) H(x) + 1` of
`φ = q H` has derivative `-2 A` at the critical point `a`. -/
private lemma hasDerivAt_phi_deriv {ρ : ℝ} (hρ : 2 < ρ) :
    HasDerivAt (fun x => (2 * x - ρ) * edgeH ρ x + 1)
      (-2 * quadraticOrbitEdgeCurvature ρ) (quadraticOrbitCriticalPoint ρ) := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  obtain ⟨-, har, -, -, -, hHa⟩ := critical_point hρ
  have hH := isPrimitive_edgeH hρ
  have hd := ((((hasDerivAt_id' (quadraticOrbitCriticalPoint ρ)).const_mul 2).sub_const ρ).mul
    (hH.hasDerivAt _ har)).add_const 1
  refine hd.congr_deriv ?_
  have hq := q_eq hρ (quadraticOrbitCriticalPoint ρ)
  have hva : (ρ - 2 * quadraticOrbitCriticalPoint ρ) / √(ρ ^ 2 - 4) =
      quadraticOrbitEdgeParam ρ := by
    rw [quadraticOrbitCriticalPoint]
    field_simp
    ring
  have h2a : 2 * quadraticOrbitCriticalPoint ρ - ρ =
      -(√(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ) := by
    rw [quadraticOrbitCriticalPoint]
    ring
  rw [hva] at hq
  rw [hHa, hq, h2a, quadraticOrbitEdgeCurvature]
  have hw0 : quadraticOrbitEdgeParam ρ ≠ 0 := by linarith
  have hw2 : quadraticOrbitEdgeParam ρ ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Square-root local inversion at the critical point (issue #2114, §4).**
`(τ - φ(u)) / (a - u)² → A` as `u ↑ a`, by l'Hôpital's rule with `φ'(a) = 0`, `φ''(a) = -2 A`. -/
private lemma tendsto_phi_sub_div_sq {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (fun u => ((quadraticOrbitEndpoint ρ)⁻¹ - phi ρ (edgeH ρ) u) /
      (quadraticOrbitCriticalPoint ρ - u) ^ 2) (𝓝[<] quadraticOrbitCriticalPoint ρ)
      (𝓝 (quadraticOrbitEdgeCurvature ρ)) := by
  obtain ⟨-, har, -, hcrit, hφa, -⟩ := critical_point hρ
  have hH := isPrimitive_edgeH hρ
  set a := quadraticOrbitCriticalPoint ρ with hadef
  set A := quadraticOrbitEdgeCurvature ρ with hAdef
  have hnear : ∀ᶠ u in 𝓝[<] a, u < (ρ - √(ρ ^ 2 - 4)) / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds har)
  have hslope : Tendsto (fun u => ((2 * u - ρ) * edgeH ρ u + 1) / (u - a)) (𝓝[<] a)
      (𝓝 (-2 * A)) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_phi_deriv hρ)).mono_left
      (nhdsWithin_mono a (s := Iio a) (t := {a}ᶜ) fun u hu => mem_compl_singleton_iff.2 hu.ne)
    refine h.congr fun u => ?_
    rw [slope_def_field, hcrit, sub_zero]
  refine HasDerivAt.lhopital_zero_nhdsLT (f' := fun u => -((2 * u - ρ) * edgeH ρ u + 1))
    (g' := fun u => -2 * (a - u)) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hnear] with u hu
    exact (hH.hasDerivAt_phi hu).const_sub _
  · refine Eventually.of_forall fun u => ?_
    have h := ((hasDerivAt_const u a).sub (hasDerivAt_id' u)).pow 2
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    push_cast
    ring
  · filter_upwards [self_mem_nhdsWithin] with u (hu : u < a)
    exact mul_ne_zero (by norm_num) (sub_ne_zero.2 hu.ne')
  · have h := ((hH.hasDerivAt_phi har).continuousAt.tendsto.const_sub
      (quadraticOrbitEndpoint ρ)⁻¹).mono_left (nhdsWithin_le_nhds (s := Iio a))
    rwa [hφa, sub_self] at h
  · have h : Tendsto (fun u => (a - u) ^ 2) (𝓝 a) (𝓝 ((a - a) ^ 2)) :=
      ((tendsto_const_nhds.sub tendsto_id).pow 2)
    rw [sub_self, zero_pow two_ne_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h := (hslope.div_const 2).neg
    rw [show -(-2 * A / 2) = A by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < a)
    have h1 : u - a ≠ 0 := sub_ne_zero.2 hu.ne
    have h2 : a - u ≠ 0 := sub_ne_zero.2 hu.ne'
    field_simp
    ring

/-! ### The upper edge -/

/-- For `y > b(ρ)`, the inverse series `u(1 / y)` lies in `[0, a)` and `φ(u(1 / y)) = 1 / y`. -/
private lemma ev_data {ρ : ℝ} (hρ : 2 < ρ) {y : ℝ} (hy : quadraticOrbitEndpoint ρ < y) :
    0 ≤ ev (inverseSeries ρ) y⁻¹ ∧ ev (inverseSeries ρ) y⁻¹ < quadraticOrbitCriticalPoint ρ ∧
      phi ρ (edgeH ρ) (ev (inverseSeries ρ) y⁻¹) = y⁻¹ := by
  obtain ⟨ha0, har, -, -, hφa, -⟩ := critical_point hρ
  have hH := isPrimitive_edgeH hρ
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hy0 : 0 ≤ y⁻¹ := inv_nonneg.2 (hb.trans hy).le
  have hyτ : y⁻¹ < (quadraticOrbitEndpoint ρ)⁻¹ := inv_strictAnti₀ hb hy
  have hdisc := onDisc_endpoint (ρ := ρ) hρ.le
  have hlt := hH.ev_lt hρ.le hdisc ha0 har hy0 hyτ (by rw [hφa]; exact hyτ)
  exact ⟨ev_nonneg (coeff_inverseSeries_nonneg hρ.le) hy0, hlt,
    hH.phi_ev hρ.le hdisc hy0 hyτ (hlt.trans har)⟩

/-- For `y > b(ρ)`, `G(y) = u(1 / y)`. -/
private lemma integral_eq_ev {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ}
    (hy : quadraticOrbitEndpoint ρ < y) : ∫ x, (y - x)⁻¹ ∂μ = ev (inverseSeries ρ) y⁻¹ := by
  have h := cauchyTransform_eq_ev hρ.le hsupp hmom hy
  rw [cauchyTransform_ofReal] at h
  exact_mod_cast h

/-- `u(1 / y) → a` from below as `y ↓ b(ρ)`: `φ` increases on `[0, a]` to `φ(a) = 1 / b(ρ)`. -/
private lemma tendsto_ev_endpoint {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (fun y => ev (inverseSeries ρ) y⁻¹) (𝓝[>] quadraticOrbitEndpoint ρ)
      (𝓝[<] quadraticOrbitCriticalPoint ρ) := by
  obtain ⟨ha0, har, hpos, -, hφa, -⟩ := critical_point hρ
  have hH := isPrimitive_edgeH hρ
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hmono := hH.strictMonoOn_phi har hpos
  have hinv : Tendsto (fun y : ℝ => y⁻¹) (𝓝[>] quadraticOrbitEndpoint ρ)
      (𝓝 (quadraticOrbitEndpoint ρ)⁻¹) :=
    (tendsto_inv₀ hb.ne').mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩, ?_⟩
  · rcases lt_or_ge l 0 with hl0 | hl0
    · filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
      exact hl0.trans_le (ev_data hρ hy).1
    · have hφl : phi ρ (edgeH ρ) l < (quadraticOrbitEndpoint ρ)⁻¹ :=
        hφa ▸ hmono ⟨hl0, hl.le⟩ ⟨ha0.le, le_rfl⟩ hl
      filter_upwards [self_mem_nhdsWithin, hinv.eventually (lt_mem_nhds hφl)] with y
        (hy : _ < y) hyl
      obtain ⟨h0, hlt, hφ⟩ := ev_data hρ hy
      by_contra hle
      push Not at hle
      have := hmono.monotoneOn ⟨h0, hlt.le⟩ ⟨hl0, hl.le⟩ hle
      rw [hφ] at this
      linarith
  · filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
    exact (ev_data hρ hy).2.1.trans hu
  · filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
    exact (ev_data hρ hy).2.1

/-- **The Cauchy transform at the upper edge (issue #2114, §4).**  For `ρ > 2` and a finite
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`, `G(y) = ∫ (y - x)⁻¹ dμ(x)` tends to
the critical point `a` from below as `y ↓ b(ρ)`. -/
theorem tendsto_integral_inv_sub_endpoint {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun y => ∫ x, (y - x)⁻¹ ∂μ) (𝓝[>] quadraticOrbitEndpoint ρ)
      (𝓝[<] quadraticOrbitCriticalPoint ρ) := by
  refine (tendsto_ev_endpoint hρ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : _ < y)
  exact (integral_eq_ev hρ hsupp hmom hy).symm

/-- **Square-root behaviour at the upper edge (issue #2114, §4).**  For `ρ > 2` and a finite
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`,
`(a - G(b + s)) / √s → τ / √A` as `s ↓ 0`, where `G(y) = ∫ (y - x)⁻¹ dμ(x)`, `τ = 1 / b(ρ)`,
`a = quadraticOrbitCriticalPoint ρ` and `A = quadraticOrbitEdgeCurvature ρ`.  This is the
real-axis form of the square-root local inversion `G(z) ≈ a - τ √((z - b) / A)` behind the
issue's density asymptotics `τ / (π √A) √(b - y)`. -/
theorem tendsto_sub_integral_inv_div_sqrt {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun s => (quadraticOrbitCriticalPoint ρ -
        ∫ x, (quadraticOrbitEndpoint ρ + s - x)⁻¹ ∂μ) / √s) (𝓝[>] 0)
      (𝓝 ((quadraticOrbitEndpoint ρ)⁻¹ / √(quadraticOrbitEdgeCurvature ρ))) := by
  have hb := quadraticOrbitEndpoint_pos hρ.le
  have hA := quadraticOrbitEdgeCurvature_pos hρ
  set b := quadraticOrbitEndpoint ρ with hbdef
  set a := quadraticOrbitCriticalPoint ρ with hadef
  set A := quadraticOrbitEdgeCurvature ρ with hAdef
  have h1 : Tendsto (fun y => (b⁻¹ - y⁻¹) / (a - ev (inverseSeries ρ) y⁻¹) ^ 2) (𝓝[>] b)
      (𝓝 A) := by
    refine ((tendsto_phi_sub_div_sq hρ).comp (tendsto_ev_endpoint hρ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
    simp only [Function.comp_apply, (ev_data hρ hy).2.2]
    rfl
  have h2 : Tendsto (fun y => (b⁻¹ - y⁻¹) / (y - b)) (𝓝[>] b) (𝓝 (b⁻¹ ^ 2)) := by
    have h : Tendsto (fun y => b⁻¹ * y⁻¹) (𝓝[>] b) (𝓝 (b⁻¹ * b⁻¹)) :=
      tendsto_const_nhds.mul ((tendsto_inv₀ hb.ne').mono_left nhdsWithin_le_nhds)
    rw [← sq] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
    have hy0 : y ≠ 0 := (hb.trans hy).ne'
    have hyb : y - b ≠ 0 := sub_ne_zero.2 hy.ne'
    field_simp
  have h3 : Tendsto (fun y => (a - ev (inverseSeries ρ) y⁻¹) ^ 2 / (y - b)) (𝓝[>] b)
      (𝓝 (b⁻¹ ^ 2 / A)) := by
    refine (h2.div h1 hA.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
    have h2' : a - ev (inverseSeries ρ) y⁻¹ ≠ 0 := sub_ne_zero.2 (ev_data hρ hy).2.1.ne'
    have hyb : y - b ≠ 0 := sub_ne_zero.2 hy.ne'
    simp only [Pi.div_apply]
    field_simp
    exact mul_div_cancel_left₀ _ (sub_pos.2 ((div_lt_one (hb.trans hy)).2 hy)).ne'
  have h4 : Tendsto (fun y => (a - ev (inverseSeries ρ) y⁻¹) / √(y - b)) (𝓝[>] b)
      (𝓝 (b⁻¹ / √A)) := by
    have h := (Real.continuous_sqrt.tendsto _).comp h3
    rw [Real.sqrt_div' _ hA.le, Real.sqrt_sq (inv_pos.2 hb).le] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
    simp only [Function.comp_apply]
    rw [Real.sqrt_div' _ (sub_pos.2 hy).le, Real.sqrt_sq (sub_pos.2 (ev_data hρ hy).2.1).le]
  have hshift : Tendsto (fun s => b + s) (𝓝[>] 0) (𝓝[>] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun s => b + s) (𝓝 0) (𝓝 (b + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact lt_add_of_pos_right b hs
  refine (h4.comp hshift).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, add_sub_cancel_left]
  rw [integral_eq_ev hρ hsupp hmom (lt_add_of_pos_right b hs)]

/-- A Cauchy-transform integrand bounded away from its pole is integrable. -/
private lemma integrable_inv_sub_of_le {μ : Measure ℝ} [IsFiniteMeasure μ] {y δ : ℝ}
    (hδ : 0 < δ) (h : ∀ᵐ x ∂μ, δ ≤ |y - x|) : Integrable (fun x => (y - x)⁻¹) μ :=
  (integrable_const δ⁻¹).mono' (measurable_const.sub measurable_id).inv.aestronglyMeasurable
    (h.mono fun x hx => by rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hδ hx)

/-- **Mass near the upper edge (issue #2114, §4).**  For `ρ > 2`, a finite measure `μ` on
`[0, b(ρ)]` with the limiting moments `m_k` and `s > 0`,
`μ [b - s, b] ≤ 2 s (a - G(b + s))` with `G(y) = ∫ (y - x)⁻¹ dμ(x)`. -/
theorem measureReal_Icc_endpoint_le {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {s : ℝ} (hs : 0 < s) :
    μ.real (Icc (quadraticOrbitEndpoint ρ - s) (quadraticOrbitEndpoint ρ)) ≤
      2 * s * (quadraticOrbitCriticalPoint ρ -
        ∫ x, (quadraticOrbitEndpoint ρ + s - x)⁻¹ ∂μ) := by
  set b := quadraticOrbitEndpoint ρ with hbdef
  set a := quadraticOrbitCriticalPoint ρ
  set S := Icc (b - s) b with hSdef
  set m := μ.real S
  have hae : ∀ᵐ x ∂μ, x ∈ Icc 0 b := mem_ae_iff.2 hsupp
  have hint : ∀ y, b < y → Integrable (fun x => (y - x)⁻¹) μ := fun y hy =>
    integrable_inv_sub_of_le (sub_pos.2 hy) (hae.mono fun x hx => by
      rw [abs_of_pos (by linarith [hx.2])]
      linarith [hx.2])
  have hkey : ∀ y ∈ Ioo b (b + s), (b + s - y) / ((y - b + s) * (2 * s)) * m ≤
      a - ∫ x, (b + s - x)⁻¹ ∂μ := by
    rintro y ⟨hby, hys⟩
    have hlt : ∫ x, (y - x)⁻¹ ∂μ < a := by
      rw [integral_eq_ev hρ hsupp hmom hby]
      exact (ev_data hρ hby).2.1
    have hint1 := hint y hby
    have hint2 := hint (b + s) (by linarith)
    set c := (b + s - y) / ((y - b + s) * (2 * s)) with hc
    have hmono : ∫ x, S.indicator (fun _ => c) x ∂μ ≤
        ∫ x, ((y - x)⁻¹ - (b + s - x)⁻¹) ∂μ := by
      refine integral_mono_ae ((integrable_const c).indicator measurableSet_Icc)
        (hint1.sub hint2) ?_
      filter_upwards [hae] with x hx
      have hyx : 0 < y - x := by linarith [hx.2]
      have hbx : 0 < b + s - x := by linarith [hx.2]
      have hdiff : (y - x)⁻¹ - (b + s - x)⁻¹ = (b + s - y) / ((y - x) * (b + s - x)) := by
        field_simp
        ring
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS, hdiff]
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
        have h1 : y - x ≤ y - b + s := by linarith [hxS.1]
        have h2 : b + s - x ≤ 2 * s := by linarith [hxS.1]
        exact mul_le_mul h1 h2 hbx.le (by linarith)
      · rw [indicator_of_notMem hxS, hdiff]
        exact div_nonneg (by linarith) (by positivity)
    rw [integral_indicator_const c measurableSet_Icc, smul_eq_mul,
      integral_sub hint1 hint2] at hmono
    linarith [mul_comm m c]
  have hlim : Tendsto (fun y => (b + s - y) / ((y - b + s) * (2 * s)) * m) (𝓝[>] b)
      (𝓝 ((b + s - b) / ((b - b + s) * (2 * s)) * m)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine ((tendsto_const_nhds.sub tendsto_id).div
      (((tendsto_id.sub_const b).add_const s).mul_const _) ?_).mul_const _
    rw [sub_self, zero_add]
    positivity
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show b < b + s by linarith)] with y hy using hkey y hy)
  rw [show (b + s - b) / ((b - b + s) * (2 * s)) * m = m / (2 * s) by
    rw [add_sub_cancel_left, sub_self, zero_add]
    field_simp, div_le_iff₀ (by positivity)] at hle
  linarith

/-- **Mass near `0` from the Cauchy transform on the negative axis.**  For a finite measure `μ`
on `[0, ∞)` and `s > 0`, `μ [0, s] ≤ -2 s G(-s)` with `G(y) = ∫ (y - x)⁻¹ dμ(x)`. -/
theorem measureReal_Icc_zero_le_of_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    μ.real (Icc 0 s) ≤ -(2 * s * ∫ x, (-s - x)⁻¹ ∂μ) := by
  have hint : Integrable (fun x => (-s - x)⁻¹) μ :=
    integrable_inv_sub_of_le hs (h0.mono fun x hx => le_abs.2 (Or.inr (by linarith)))
  have hmono : ∫ x, (Icc 0 s).indicator (fun _ => (2 * s)⁻¹) x ∂μ ≤ ∫ x, -(-s - x)⁻¹ ∂μ := by
    refine integral_mono_ae ((integrable_const _).indicator measurableSet_Icc) hint.neg ?_
    filter_upwards [h0] with x hx
    have hx' : -(-s - x)⁻¹ = (s + x)⁻¹ := by
      rw [neg_inv]
      congr 1
      ring
    rw [hx']
    by_cases hxS : x ∈ Icc 0 s
    · rw [indicator_of_mem hxS]
      exact inv_anti₀ (by linarith) (by linarith [hxS.2])
    · rw [indicator_of_notMem hxS]
      exact inv_nonneg.2 (by linarith)
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, integral_neg] at hmono
  have h2s : 0 < 2 * s := by linarith
  calc μ.real (Icc 0 s) = 2 * s * (μ.real (Icc 0 s) * (2 * s)⁻¹) := by field_simp
    _ ≤ 2 * s * -∫ x, (-s - x)⁻¹ ∂μ := mul_le_mul_of_nonneg_left hmono h2s.le
    _ = -(2 * s * ∫ x, (-s - x)⁻¹ ∂μ) := by ring

/-! ### The lower edge -/

/-- `φ(M) ≤ φ(u)` for `M ≤ u ≤ 0`: there `H` increases to `H(0) = 0` and `q` decreases. -/
private lemma phi_le_phi_of_le {ρ : ℝ} (hρ : 2 < ρ) {M u : ℝ} (hMu : M ≤ u) (hu : u ≤ 0) :
    phi ρ (edgeH ρ) M ≤ phi ρ (edgeH ρ) u := by
  obtain ⟨hm, -, -⟩ := rootFacts hρ
  have hH := isPrimitive_edgeH hρ
  have hmono : MonotoneOn (edgeH ρ) (Iic 0) := (strictMonoOn_of_deriv_pos (convex_Iic 0)
    (fun t ht => (hH.hasDerivAt t (by linarith [mem_Iic.1 ht])).continuousAt.continuousWithinAt)
    fun t ht => by
      rw [interior_Iic] at ht
      rw [(hH.hasDerivAt t (by linarith [mem_Iio.1 ht])).deriv]
      exact one_div_pos.2 (hH.q_pos t (by linarith [mem_Iio.1 ht]))).monotoneOn
  have hHM : edgeH ρ M ≤ edgeH ρ u := hmono (mem_Iic.2 (hMu.trans hu)) (mem_Iic.2 hu) hMu
  have hHu : edgeH ρ u ≤ 0 := by
    have h := hmono (mem_Iic.2 hu) (mem_Iic.2 le_rfl) hu
    rwa [hH.eq_zero] at h
  have hq : 0 < 1 - ρ * u + u ^ 2 := hH.q_pos u (by linarith)
  have hqM : 1 - ρ * u + u ^ 2 ≤ 1 - ρ * M + M ^ 2 := by
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hMu) (by linarith : M + u - ρ ≤ 0)]
  unfold phi
  nlinarith [mul_nonneg hq.le (sub_nonneg.2 hHM),
    mul_nonneg (sub_nonneg.2 hqM) (by linarith : 0 ≤ -edgeH ρ M)]

/-- For `y < 0`, `G(y) ≤ 0` and `φ(G y) = 1 / y`, by continuity from the upper half-plane. -/
private lemma lower_data {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy : y < 0) :
    ∫ x, (y - x)⁻¹ ∂μ ≤ 0 ∧ phi ρ (edgeH ρ) (∫ x, (y - x)⁻¹ ∂μ) = y⁻¹ := by
  obtain ⟨hm, -, -⟩ := rootFacts hρ
  have hae : ∀ᵐ x ∂μ, x ∈ Icc 0 (quadraticOrbitEndpoint ρ) := mem_ae_iff.2 hsupp
  have hg : ∫ x, (y - x)⁻¹ ∂μ ≤ 0 :=
    integral_nonpos_of_ae (hae.mono fun x hx => inv_nonpos.2 (by linarith [hx.1]))
  refine ⟨hg, ?_⟩
  have hsuppsub : μ.support ⊆ Icc 0 (quadraticOrbitEndpoint ρ) :=
    Measure.support_subset_of_isClosed isClosed_Icc hae
  have hy' : y ∉ μ.support := fun h => by linarith [(hsuppsub h).1]
  have hG := (analyticAt_cauchyTransform (ofReal_notMem_image_support hy')).continuousAt
  have hGy : cauchyTransform μ y = ((∫ x, (y - x)⁻¹ ∂μ : ℝ) : ℂ) := cauchyTransform_ofReal μ y
  have hgr : ∫ x, (y - x)⁻¹ ∂μ < (ρ - √(ρ ^ 2 - 4)) / 2 := hg.trans_lt hm
  have hφ : ContinuousAt (quadraticOrbitComplexInverse ρ) (cauchyTransform μ y) := by
    rw [hGy]
    exact (analyticAt_quadraticOrbitComplexInverse hρ
      (Or.inl (by rwa [Complex.ofReal_re]))).continuousAt
  set p : ℝ → ℂ := fun ε => (y : ℂ) + ε * Complex.I with hp
  have hpt : Tendsto p (𝓝[>] 0) (𝓝 (y : ℂ)) := by
    have : Continuous p := by fun_prop
    simpa [hp] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun ε => quadraticOrbitComplexInverse ρ (cauchyTransform μ (p ε)))
      (𝓝[>] 0) (𝓝 (y : ℂ)⁻¹) := by
    refine (hpt.inv₀ (Complex.ofReal_ne_zero.2 hy.ne)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (quadraticOrbitComplexInverse_cauchyTransform hρ hsupp hmom
      (by simpa [hp] using hε)).symm
  have h2 := (hφ.comp hG).tendsto.comp hpt
  have heq := tendsto_nhds_unique h2 h1
  rw [Function.comp_apply, hGy, complexInverse_ofReal hρ hgr] at heq
  exact_mod_cast heq

/-- `G(y) → -∞` as `y ↑ 0`: otherwise `φ(G y) = 1 / y → -∞` would contradict
`phi_le_phi_of_le`. -/
private lemma tendsto_lower_atBot {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun y => ∫ x, (y - x)⁻¹ ∂μ) (𝓝[<] 0) atBot := by
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsLT_zero.eventually
    (eventually_lt_atBot (phi ρ (edgeH ρ) (min M 0)))] with y (hy : y < 0) hyM
  obtain ⟨hg, hφ⟩ := lower_data hρ hsupp hmom hy
  by_contra hlt
  push Not at hlt
  have := phi_le_phi_of_le hρ ((min_le_left M 0).trans hlt.le) hg
  rw [hφ] at this
  linarith

/-- `H(u) → -h` as `u → -∞`. -/
private lemma tendsto_edgeH_atBot {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (edgeH ρ) atBot (𝓝 (-quadraticOrbitLowerEdgeConst ρ)) := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  have hv : Tendsto (fun u : ℝ => (ρ - 2 * u) / √(ρ ^ 2 - 4)) atBot atTop := by
    refine Tendsto.atTop_div_const hκ ?_
    refine (tendsto_atTop_add_const_left atBot ρ
      (tendsto_neg_atBot_atTop.const_mul_atTop two_pos)).congr fun u => ?_
    ring
  have hL : Tendsto logRatio atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => 1 + 2 / (v - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).congr fun v => by
          simp [sub_eq_add_neg]))
    rw [add_zero] at h1
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with v hv
    rw [Function.comp_apply, logRatio_eq hv]
    congr 1
    have : v - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h := ((hL.comp hv).sub_const (logRatio (ρ / √(ρ ^ 2 - 4)))).div_const (√(ρ ^ 2 - 4))
  have hlim : (0 - logRatio (ρ / √(ρ ^ 2 - 4))) / √(ρ ^ 2 - 4) =
      -quadraticOrbitLowerEdgeConst ρ := by
    rw [logRatio_rho_div hρ, quadraticOrbitLowerEdgeConst]
    ring
  rw [hlim] at h
  exact h

/-- `φ(u) / u² = (q(u) / u²) H(u) → -h` as `u → -∞`. -/
private lemma tendsto_phi_div_sq_atBot {ρ : ℝ} (hρ : 2 < ρ) :
    Tendsto (fun u => phi ρ (edgeH ρ) u / u ^ 2) atBot
      (𝓝 (-quadraticOrbitLowerEdgeConst ρ)) := by
  have hq : Tendsto (fun u : ℝ => 1 - ρ * u⁻¹ + u⁻¹ ^ 2) atBot (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atBot_zero.const_mul ρ) |>.add
      (tendsto_inv_atBot_zero.pow 2)
    rwa [mul_zero, sub_zero, zero_pow two_ne_zero, add_zero] at h
  have h := hq.mul (tendsto_edgeH_atBot hρ)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with u hu
  have hu0 : u ≠ 0 := hu.ne
  rw [phi]
  field_simp
  ring

/-- **The Cauchy transform at the lower edge (issue #2114, §4).**  For `ρ > 2` and a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k`,
`√s G(-s) → -1 / √h` as `s ↓ 0`, where `G(y) = ∫ (y - x)⁻¹ dμ(x)` and
`h = quadraticOrbitLowerEdgeConst ρ`; that is, `G(z) ~ -1 / √(-h z)` along the negative axis,
the behaviour behind the issue's density asymptotics `1 / (π √(h y))`. -/
theorem tendsto_sqrt_mul_integral_inv_neg {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    Tendsto (fun s => √s * ∫ x, (-s - x)⁻¹ ∂μ) (𝓝[>] 0)
      (𝓝 (-(√(quadraticOrbitLowerEdgeConst ρ))⁻¹)) := by
  have hh := quadraticOrbitLowerEdgeConst_pos hρ
  set h := quadraticOrbitLowerEdgeConst ρ with hhdef
  have hbot := tendsto_lower_atBot hρ hsupp hmom
  have h1 : Tendsto (fun y => y⁻¹ / (∫ x, (y - x)⁻¹ ∂μ) ^ 2) (𝓝[<] 0) (𝓝 (-h)) := by
    refine ((tendsto_phi_div_sq_atBot hρ).comp hbot).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    simp only [Function.comp_apply, (lower_data hρ hsupp hmom hy).2]
  have h2 : Tendsto (fun y => -y * (∫ x, (y - x)⁻¹ ∂μ) ^ 2) (𝓝[<] 0) (𝓝 h⁻¹) := by
    have h' := (h1.inv₀ (neg_ne_zero.2 hh.ne')).neg
    rw [inv_neg, neg_neg] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hbot.eventually (eventually_lt_atBot 0)] with y
      (hy : y < 0) hg
    have hy0 : y ≠ 0 := hy.ne
    have hg0 : ∫ x, (y - x)⁻¹ ∂μ ≠ 0 := hg.ne
    field_simp
  have h3 : Tendsto (fun y => √(-y) * ∫ x, (y - x)⁻¹ ∂μ) (𝓝[<] 0) (𝓝 (-(√h)⁻¹)) := by
    have h' := ((Real.continuous_sqrt.tendsto _).comp h2).neg
    rw [Real.sqrt_inv] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    simp only [Function.comp_apply]
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs,
      abs_of_nonpos (lower_data hρ hsupp hmom hy).1]
    ring
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[<] 0) := by
    have h' := tendsto_neg_nhdsGT_neg (a := (0 : ℝ))
    rwa [neg_zero] at h'
  refine (h3.comp hneg).congr fun s => ?_
  simp only [Function.comp_apply, neg_neg]

/-! ### Edge bounds and no atoms -/

/-- **The mass near the upper edge is `O(s^{3/2})` (issue #2114, §4).**  For `ρ > 2`, a finite
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and every `C > 2 τ / √A`
(`τ = 1 / b(ρ)`, `A = quadraticOrbitEdgeCurvature ρ`), `μ [b - s, b] ≤ C s √s` for all small
`s > 0`.  The issue's density asymptotics would give `(2 / 3) τ / (π √A) s √s`. -/
theorem eventually_measureReal_Icc_endpoint_le {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {C : ℝ}
    (hC : 2 * ((quadraticOrbitEndpoint ρ)⁻¹ / √(quadraticOrbitEdgeCurvature ρ)) < C) :
    ∀ᶠ s in 𝓝[>] 0, μ.real (Icc (quadraticOrbitEndpoint ρ - s) (quadraticOrbitEndpoint ρ)) ≤
      C * (s * √s) := by
  filter_upwards [self_mem_nhdsWithin, (tendsto_sub_integral_inv_div_sqrt hρ hsupp hmom).eventually
    (gt_mem_nhds (show _ < C / 2 by linarith))] with s (hs : 0 < s) hlt
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hs)] at hlt
  have h := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 2 * s)
  refine (measureReal_Icc_endpoint_le hρ hsupp hmom hs).trans ?_
  linear_combination h

/-- **The mass near the lower edge is `O(√s)` (issue #2114, §4).**  For `ρ > 2`, a probability
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and every `C > 2 / √h`
(`h = quadraticOrbitLowerEdgeConst ρ`), `μ [0, s] ≤ C √s` for all small `s > 0`.  The issue's
density asymptotics would give `(2 / π) √(s / h)`. -/
theorem eventually_measureReal_Icc_zero_le {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {C : ℝ}
    (hC : 2 / √(quadraticOrbitLowerEdgeConst ρ) < C) :
    ∀ᶠ s in 𝓝[>] 0, μ.real (Icc 0 s) ≤ C * √s := by
  have h := (tendsto_sqrt_mul_integral_inv_neg hρ hsupp hmom).neg
  rw [neg_neg] at h
  have hC' : (√(quadraticOrbitLowerEdgeConst ρ))⁻¹ < C / 2 := by
    rw [div_eq_mul_inv] at hC
    linarith
  have h0 : ∀ᵐ x ∂μ, 0 ≤ x :=
    (show ∀ᵐ x ∂μ, x ∈ Icc 0 (quadraticOrbitEndpoint ρ) from mem_ae_iff.2 hsupp).mono
      fun x hx => hx.1
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds hC')] with s (hs : 0 < s) hlt
  have hss := Real.mul_self_sqrt hs.le
  have h' := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * √s)
  refine (measureReal_Icc_zero_le_of_nonneg h0 hs).trans ?_
  linear_combination h' + 2 * (∫ x, (-s - x)⁻¹ ∂μ) * hss

/-- **No atom at the upper edge (issue #2114, §4).**  For `ρ > 2`, a finite measure on
`[0, b(ρ)]` with the limiting moments `m_k` gives no mass to `{b(ρ)}`. -/
theorem measure_singleton_endpoint_eq_zero {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ {quadraticOrbitEndpoint ρ} = 0 := by
  set C := 2 * ((quadraticOrbitEndpoint ρ)⁻¹ / √(quadraticOrbitEdgeCurvature ρ)) + 1
  have hlim : Tendsto (fun s : ℝ => C * (s * √s)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => C * (s * √s)) (𝓝 0) (𝓝 (C * (0 * √0))) :=
      tendsto_const_nhds.mul (tendsto_id.mul (Real.continuous_sqrt.tendsto 0))
    rw [zero_mul, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle : μ.real {quadraticOrbitEndpoint ρ} ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin, eventually_measureReal_Icc_endpoint_le hρ hsupp hmom
      (C := C) (by linarith)] with s (hs0 : 0 < s) hs
    have hmem : quadraticOrbitEndpoint ρ ∈
        Icc (quadraticOrbitEndpoint ρ - s) (quadraticOrbitEndpoint ρ) := ⟨by linarith, le_rfl⟩
    exact (measureReal_mono (μ := μ) (singleton_subset_iff.2 hmem)).trans hs)
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hle measureReal_nonneg)

/-- **No atom at the lower edge (issue #2114, §4).**  For `ρ > 2`, a probability measure on
`[0, b(ρ)]` with the limiting moments `m_k` gives no mass to `{0}`. -/
theorem measure_singleton_zero_eq_zero {ρ : ℝ} (hρ : 2 < ρ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) : μ {0} = 0 := by
  set C := 2 / √(quadraticOrbitLowerEdgeConst ρ) + 1
  have hlim : Tendsto (fun s : ℝ => C * √s) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => C * √s) (𝓝 0) (𝓝 (C * √0)) :=
      tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto 0)
    rw [Real.sqrt_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hle : μ.real {0} ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin,
      eventually_measureReal_Icc_zero_le hρ hsupp hmom (C := C) (by linarith)] with s
      (hs0 : 0 < s) hs
    have hmem : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs0.le⟩
    exact (measureReal_mono (μ := μ) (singleton_subset_iff.2 hmem)).trans hs)
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).1 (le_antisymm hle measureReal_nonneg)

/-! ### Weak limits of the empirical root measures -/

/-- The Marchenko–Pastur law has no atoms. -/
private lemma marchenkoPasturMeasure_singleton (y : ℝ) : marchenkoPasturMeasure {y} = 0 :=
  withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    exact measure_mono_null inter_subset_left Real.volume_singleton)

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- **No atom at `b(ρ)` (issue #2114, §4).**  For `2 ≤ ρ`, `0 ≤ γ` and ranks `m k → ∞`, every
weak limit of the empirical root measures gives no mass to the upper endpoint `b(ρ)`. -/
theorem IsQuadraticDifferentialOrbit.limit_singleton_endpoint
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) {quadraticOrbitEndpoint ρ} = 0 := by
  rcases hρ.eq_or_lt with rfl | hρ'
  · rw [hP.limit_eq_marchenkoPastur hγ ν hm hν hlim]
    exact marchenkoPasturMeasure_singleton _
  · exact measure_singleton_endpoint_eq_zero hρ' (hP.limit_compl_Icc_endpoint hρ hγ ν hm hν hlim)
      (hP.integral_pow_limit hρ hγ ν hm hν hlim)

/-- **No atom at `0` (issue #2114, §4).**  For `2 ≤ ρ`, `0 ≤ γ` and ranks `m k → ∞`, every weak
limit of the empirical root measures gives no mass to the lower endpoint `0`. -/
theorem IsQuadraticDifferentialOrbit.limit_singleton_zero
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) : (μ : Measure ℝ) {0} = 0 := by
  rcases hρ.eq_or_lt with rfl | hρ'
  · rw [hP.limit_eq_marchenkoPastur hγ ν hm hν hlim]
    exact marchenkoPasturMeasure_singleton _
  · exact measure_singleton_zero_eq_zero hρ' (hP.limit_compl_Icc_endpoint hρ hγ ν hm hν hlim)
      (hP.integral_pow_limit hρ hγ ν hm hν hlim)

/-- **Weak convergence with the edge behaviour (issue #2114, §§2–4).**  For `ρ > 2`, `0 ≤ γ` and
ranks `m k → ∞`, the empirical root distributions converge weakly to a probability measure `μ`
with support exactly `[0, b(ρ)]`, no atoms at `0` and `b(ρ)`, `μ [b - s, b] = O(s^{3/2})` and
`μ [0, s] = O(√s)` as `s ↓ 0`, with every constant above `2 τ / √A`, respectively `2 / √h`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure_edges
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 < ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ).support = Icc 0 (quadraticOrbitEndpoint ρ) ∧
      (μ : Measure ℝ) {0} = 0 ∧ (μ : Measure ℝ) {quadraticOrbitEndpoint ρ} = 0 ∧
      (∀ C, 2 * ((quadraticOrbitEndpoint ρ)⁻¹ / √(quadraticOrbitEdgeCurvature ρ)) < C →
        ∀ᶠ s in 𝓝[>] 0, (μ : Measure ℝ).real
          (Icc (quadraticOrbitEndpoint ρ - s) (quadraticOrbitEndpoint ρ)) ≤ C * (s * √s)) ∧
      (∀ C, 2 / √(quadraticOrbitLowerEdgeConst ρ) < C →
        ∀ᶠ s in 𝓝[>] 0, (μ : Measure ℝ).real (Icc 0 s) ≤ C * √s) ∧
      Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, hsupp, hmom, hlim⟩ := hP.tendsto_rootMeasure_support hρ.le hγ ν hm hν
  have hc := hP.limit_compl_Icc_endpoint hρ.le hγ ν hm hν hlim
  exact ⟨μ, hsupp, measure_singleton_zero_eq_zero hρ hc hmom,
    measure_singleton_endpoint_eq_zero hρ hc hmom,
    fun _ hC => eventually_measureReal_Icc_endpoint_le hρ hc hmom hC,
    fun _ hC => eventually_measureReal_Icc_zero_le hρ hc hmom hC, hlim⟩

end RealRooted
