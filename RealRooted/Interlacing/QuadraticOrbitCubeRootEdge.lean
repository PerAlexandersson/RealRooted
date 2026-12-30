/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitCriticalStrip
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all RealRooted.Interlacing.QuadraticOrbitCriticalStrip
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cube-root edge of the quadratic differential orbit at `ρ_*`

For `0 ≤ ρ < 2` the analytic inverse of the moment series of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` is `φ = q H` (`quadraticOrbitInverse`), with
`q(x) = 1 - ρ x + x²` and `H(x) = ∫₀ˣ dv / q(v)`.  At the critical parameter
`ρ_* = 2 sin (π / 4 + 1 / 2)` (`quadraticOrbitRhoStar`) RealRooted issue #2114, §5, observes that
the first positive critical point `a = quadraticOrbitStripCriticalPoint ρ_*` of `φ` is
degenerate: `φ'(a) = φ''(a) = 0` and `φ'''(a) = 4 / δ² > 0`, `δ = √(4 - ρ_*²)`
(`QuadraticOrbitCriticalStrip`), with critical value `φ(a) = τ = 1 / b(ρ_*)`.  This "gives a
positive cube-root density".  This file proves the real-variable statements behind that claim,
the local inversion of `φ` at `a`:

* `strictMono_quadraticOrbitInverse_rhoStar`: at `ρ_*`, `φ` is strictly increasing on all of
  `ℝ` (its derivative vanishes only at `a`), so `a` is an inflection point, not an extremum;
* `tendsto_quadraticOrbitInverse_sub_div_cube`: `(φ(x) - τ) / (x - a)³ → 2 / (3 δ²)` as
  `x → a` (`= φ'''(a) / 6`);
* `eventually_quadraticOrbitInverse_invFun`: `φ` maps a neighbourhood of `a` onto a
  neighbourhood of `τ`, so `u = Function.invFun φ` satisfies `φ(u(y)) = y` near `τ`;
* `tendsto_cube_sub_div_of_quadraticOrbitInverse`: for every local inverse `u` of `φ` at `τ`
  (`φ(u(y)) = y` near `τ`), `(u(y) - a)³ / (y - τ) → 3 δ² / 2`;
* `tendsto_sub_div_rpow_of_quadraticOrbitInverse`,
  `tendsto_sub_div_rpow_of_quadraticOrbitInverse_left`: **cube-root local inversion**,
  `u(y) - a ~ c (y - τ)^{1/3}` as `y ↓ τ` and `a - u(y) ~ c (τ - y)^{1/3}` as `y ↑ τ`, with the
  explicit constant `c = (3 δ² / 2)^{1/3} = (6 / φ'''(a))^{1/3}`.

Here `τ = (quadraticOrbitStripEndpoint ρ_*)⁻¹ = cos (π / 4 + 1 / 2)` and
`δ² = 4 - ρ_*² = 4 cos² (π / 4 + 1 / 2)`, so `3 δ² / 2 = 6 cos² (π / 4 + 1 / 2)`.

For orientation (not formalized): in the conditional setting of §5 a limiting measure with these
moments would have `G(z) = u(1 / z)`; continuing the cubic expansion to complex `u`, the root in
the lower half-plane is `u - a ≈ e^{-2πi/3} c (1 / y - τ)^{1/3}`, so the density
`-(1 / π) Im G(y + i0)` would behave like `(√3 / (2π)) c ((b - y) / b²)^{1/3}` as `y ↑ b`,
`b = b(ρ_*)`.  The complex continuation of the arctangent form of `φ` is not formalized here; the
conditional limit theorem on the strip is `QuadraticOrbitStripMeasure`.

## Proof

At `ρ_*` we have `v(ρ_*) = 1`.  For `x < a`, `φ'(x) > 0` is
`deriv_quadraticOrbitInverse_pos_of_lt_stripCritical`.  For `a < x < ρ / 2`, put
`u = (ρ - 2 x) / δ ∈ (0, 1)`; then `φ'(x) = 1 - 2 u (θ - arctan u)` with
`θ = arcsin (ρ / 2) = arctan 1 + 1 / 2`, and `F(u) = arctan u + 1 / (2 u)` is strictly decreasing on
`(0, 1]` (derivative `(u² - 1) / (2 u² (1 + u²))`), so `F(u) > F(1) = θ` gives `φ'(x) > 0`.  For
`x ≥ ρ / 2` both factors of `(2 x - ρ) H(x)` are nonnegative.

The expansion at `a` is l'Hôpital's rule twice, from `φ'' / (x - a) → φ'''(a)` (the derivative
of `φ''` at `a`, where `φ''(a) = 0`).  The inversion statements follow by composing with `u`,
which tends to `a` and avoids `a` off `τ` by strict monotonicity.

The formulas for `φ'`, `φ''`, `φ'''` and the critical point are the private API of
`QuadraticOrbitPringsheim` and `QuadraticOrbitCriticalStrip`, imported with `import all`.
-/

public section

open Filter Topology Set
open scoped Real

noncomputable section

namespace RealRooted

/-! ### Strict monotonicity of `φ` at `ρ_*` -/

/-- `F(v) = arctan v + 1 / (2 v)` is strictly decreasing on `(0, 1]`. -/
private lemma strictAntiOn_stripF : StrictAntiOn stripF (Ioc 0 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun v hv => (hasDerivAt_stripF hv.1).continuousAt.continuousWithinAt)
    fun v hv => by
      rw [interior_Ioc] at hv
      obtain ⟨hv0, hv1⟩ := hv
      rw [(hasDerivAt_stripF hv0).deriv, sub_neg,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- On the strip with `v(ρ) = 1`, `φ'(x) = (2 x - ρ) H(x) + 1 > 0` for `x ≠ a`. -/
private lemma phiDeriv_pos_of_ne {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hv : quadraticOrbitStripParam ρ = 1) {x : ℝ} (hx : x ≠ quadraticOrbitStripCriticalPoint ρ) :
    0 < (2 * x - ρ) * quadraticOrbitIntegral ρ x + 1 := by
  obtain ⟨hρ0, hδ, -, -, -, -⟩ := strip_facts hρ hρ2
  rcases hx.lt_or_gt with hx | hx
  · have h := deriv_quadraticOrbitInverse_pos_of_lt_stripCritical hρ hρ2 hx
    rwa [(hasDerivAt_quadraticOrbitInverse hρ0.le hρ2 x).deriv] at h
  have ha := quadraticOrbitStripCriticalPoint_pos hρ hρ2
  obtain ⟨-, hθ⟩ := quadraticOrbitStripParam_spec hρ hρ2
  rw [hv] at hθ
  rw [quadraticOrbitStripCriticalPoint, hv, mul_one] at hx
  rw [quadraticOrbitIntegral, arctan_div_sqrt_eq hρ0.le hρ2]
  rcases le_or_gt ρ (2 * x) with h2x | h2x
  · have harc : -Real.arcsin (ρ / 2) ≤ Real.arctan ((2 * x - ρ) / √(4 - ρ ^ 2)) := by
      have h := Real.arctan_mono (show -(ρ / √(4 - ρ ^ 2)) ≤ (2 * x - ρ) / √(4 - ρ ^ 2) by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le)
      rwa [Real.arctan_neg, arctan_div_sqrt_eq hρ0.le hρ2] at h
    have : 0 ≤ (2 * x - ρ) * (2 / √(4 - ρ ^ 2) *
        (Real.arctan ((2 * x - ρ) / √(4 - ρ ^ 2)) + Real.arcsin (ρ / 2))) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))
    linarith
  · set u := (ρ - 2 * x) / √(4 - ρ ^ 2) with hudef
    have hu0 : 0 < u := div_pos (by linarith) hδ
    have hu1 : u < 1 := by
      rw [hudef, div_lt_one hδ]
      linarith
    have harg : (2 * x - ρ) / √(4 - ρ ^ 2) = -u := by
      rw [hudef, ← neg_div]
      ring_nf
    have h2 : 2 * x - ρ = -(u * √(4 - ρ ^ 2)) := by
      rw [hudef]
      field_simp
      ring
    rw [harg, Real.arctan_neg, h2]
    have hF := strictAntiOn_stripF ⟨hu0, hu1.le⟩ ⟨zero_lt_one, le_rfl⟩ hu1
    rw [stripF, stripF, hθ] at hF
    have key : 2 * u * (Real.arcsin (ρ / 2) - Real.arctan u) < 1 := by
      calc 2 * u * (Real.arcsin (ρ / 2) - Real.arctan u) < 2 * u * (2 * u)⁻¹ :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 1 := by field_simp
    have : -(u * √(4 - ρ ^ 2)) * (2 / √(4 - ρ ^ 2) * (-Real.arctan u + Real.arcsin (ρ / 2))) =
        -(2 * u * (Real.arcsin (ρ / 2) - Real.arctan u)) := by
      field_simp
      ring
    rw [this]
    linarith

/-- On the strip with `v(ρ) = 1`, `φ` is strictly increasing on `ℝ`. -/
private lemma strictMono_phi {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hv : quadraticOrbitStripParam ρ = 1) : StrictMono (quadraticOrbitInverse ρ) := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts hρ hρ2
  have hd := hasDerivAt_quadraticOrbitInverse hρ0.le hρ2
  have hc : ∀ s : Set ℝ, ContinuousOn (quadraticOrbitInverse ρ) s := fun s x _ =>
    (hd x).continuousAt.continuousWithinAt
  refine StrictMonoOn.Iic_union_Ici (a := quadraticOrbitStripCriticalPoint ρ)
    (strictMonoOn_of_deriv_pos (convex_Iic _) (hc _) fun x hx => ?_)
    (strictMonoOn_of_deriv_pos (convex_Ici _) (hc _) fun x hx => ?_)
  · rw [interior_Iic] at hx
    rw [(hd x).deriv]
    exact phiDeriv_pos_of_ne hρ hρ2 hv (ne_of_lt hx)
  · rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact phiDeriv_pos_of_ne hρ hρ2 hv (ne_of_gt hx)

/-- **`φ` is strictly increasing at `ρ_*` (issue #2114, §5).**  At `ρ = ρ_*` the derivative of
`φ = quadraticOrbitInverse ρ_*` vanishes only at the critical point `a`, so `φ` is strictly
increasing on `ℝ` and `a` is an inflection point. -/
theorem strictMono_quadraticOrbitInverse_rhoStar :
    StrictMono (quadraticOrbitInverse quadraticOrbitRhoStar) :=
  strictMono_phi le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar

/-! ### The cubic expansion at `a` -/

/-- `δ² = 4 - ρ_*² > 0`. -/
private lemma rhoStar_sq_lt_four : 0 < 4 - quadraticOrbitRhoStar ^ 2 := by
  have := rhoStar_lt_two
  have := rhoStar_bounds.2.2.2
  nlinarith

/-- The values of `φ`, `φ'`, `φ''`, `φ'''` at `a` when `v(ρ) = 1`. -/
private lemma critical_values {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hv : quadraticOrbitStripParam ρ = 1) :
    quadraticOrbitInverse ρ (quadraticOrbitStripCriticalPoint ρ) =
        (quadraticOrbitStripEndpoint ρ)⁻¹ ∧
      (2 * quadraticOrbitStripCriticalPoint ρ - ρ) *
        quadraticOrbitIntegral ρ (quadraticOrbitStripCriticalPoint ρ) + 1 = 0 ∧
      2 * quadraticOrbitIntegral ρ (quadraticOrbitStripCriticalPoint ρ) +
        (2 * quadraticOrbitStripCriticalPoint ρ - ρ) /
          (1 - ρ * quadraticOrbitStripCriticalPoint ρ + quadraticOrbitStripCriticalPoint ρ ^ 2)
          = 0 ∧
      2 / (1 - ρ * quadraticOrbitStripCriticalPoint ρ + quadraticOrbitStripCriticalPoint ρ ^ 2) +
        (2 * (1 - ρ * quadraticOrbitStripCriticalPoint ρ +
          quadraticOrbitStripCriticalPoint ρ ^ 2) -
          (2 * quadraticOrbitStripCriticalPoint ρ - ρ) ^ 2) /
          (1 - ρ * quadraticOrbitStripCriticalPoint ρ +
            quadraticOrbitStripCriticalPoint ρ ^ 2) ^ 2 = 4 / (4 - ρ ^ 2) := by
  obtain ⟨hρ0, hδ, hδsq, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨h2a, hHa, hqa⟩ := strip_critical hρ hρ2
  refine ⟨quadraticOrbitInverse_stripCritical hρ hρ2, ?_, ?_, ?_⟩
  · have h := deriv_quadraticOrbitInverse_stripCritical hρ hρ2
    rwa [(hasDerivAt_quadraticOrbitInverse hρ0.le hρ2 _).deriv] at h
  · have h := iteratedDeriv_two_quadraticOrbitInverse_stripCritical hρ hρ2
    rw [iteratedDeriv_two_eq hρ0.le hρ2, hv] at h
    exact h.trans (by norm_num)
  · have key : ∀ δ : ℝ, 0 < δ → δ ^ 2 = 4 - ρ ^ 2 →
        2 / (δ ^ 2 * (1 + 1 ^ 2) / 4) + (2 * (δ ^ 2 * (1 + 1 ^ 2) / 4) - (-(δ * 1)) ^ 2) /
          (δ ^ 2 * (1 + 1 ^ 2) / 4) ^ 2 = 4 / (4 - ρ ^ 2) := fun δ hδ hsq => by
      rw [← hsq]
      field_simp
      ring
    rw [h2a, hqa, hv]
    exact key _ hδ hδsq

/-- With `v(ρ) = 1`: `(φ(x) - τ) / (x - a)³ → φ'''(a) / 6` as `x → a`. -/
private lemma tendsto_phi_sub_div_cube {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hv : quadraticOrbitStripParam ρ = 1) :
    Tendsto (fun x => (quadraticOrbitInverse ρ x - (quadraticOrbitStripEndpoint ρ)⁻¹) /
      (x - quadraticOrbitStripCriticalPoint ρ) ^ 3) (𝓝[≠] quadraticOrbitStripCriticalPoint ρ)
      (𝓝 (4 / (4 - ρ ^ 2) / 2 / 3)) := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts hρ hρ2
  obtain ⟨hφa, h1a, h2a, h3a⟩ := critical_values hρ hρ2 hv
  set a := quadraticOrbitStripCriticalPoint ρ with hadef
  have hd0 := hasDerivAt_quadraticOrbitInverse hρ0.le hρ2
  have hd1 := hasDerivAt_phiDeriv hρ0.le hρ2
  have hd2 := hasDerivAt_phiDeriv2 hρ0.le hρ2
  have hne : ∀ᶠ x in 𝓝[≠] a, x - a ≠ 0 :=
    eventually_nhdsWithin_of_forall fun x hx => sub_ne_zero.2 hx
  have hpow : ∀ n : ℕ, n ≠ 0 → Tendsto (fun x => (x - a) ^ n) (𝓝[≠] a) (𝓝 0) := fun n hn => by
    have h : Tendsto (fun x => (x - a) ^ n) (𝓝 a) (𝓝 ((a - a) ^ n)) :=
      (tendsto_id.sub_const a).pow n
    rw [sub_self, zero_pow hn] at h
    exact h.mono_left nhdsWithin_le_nhds
  -- `φ'' / (x - a) → φ'''(a)`
  have hT1 : Tendsto (fun x => (2 * quadraticOrbitIntegral ρ x +
      (2 * x - ρ) / (1 - ρ * x + x ^ 2)) / (x - a)) (𝓝[≠] a) (𝓝 (4 / (4 - ρ ^ 2))) := by
    have h := hasDerivAt_iff_tendsto_slope.1 (hd2 a)
    rw [h3a] at h
    refine h.congr fun x => ?_
    rw [slope_def_field, h2a, sub_zero]
  -- `φ' / (x - a)² → φ'''(a) / 2`
  have hT2 : Tendsto (fun x => ((2 * x - ρ) * quadraticOrbitIntegral ρ x + 1) / (x - a) ^ 2)
      (𝓝[≠] a) (𝓝 (4 / (4 - ρ ^ 2) / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (g' := fun x => 2 * (x - a))
      (Eventually.of_forall hd1) (Eventually.of_forall fun x => ?_) ?_ ?_ (hpow 2 two_ne_zero) ?_
    · exact ((hasDerivAt_id' x).sub_const a).pow 2 |>.congr_deriv (by norm_num)
    · filter_upwards [hne] with x hx
      exact mul_ne_zero two_ne_zero hx
    · have h := (hd1 a).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
      rwa [h1a] at h
    · refine (hT1.div_const 2).congr fun x => ?_
      rw [div_div, mul_comm (x - a) 2]
  -- `(φ - τ) / (x - a)³ → φ'''(a) / 6`
  refine HasDerivAt.lhopital_zero_nhdsNE (g' := fun x => 3 * (x - a) ^ 2)
    (Eventually.of_forall fun x => (hd0 x).sub_const _)
    (Eventually.of_forall fun x => ?_) ?_ ?_ (hpow 3 three_ne_zero) ?_
  · exact ((hasDerivAt_id' x).sub_const a).pow 3 |>.congr_deriv (by norm_num)
  · filter_upwards [hne] with x hx
    exact mul_ne_zero three_ne_zero (pow_ne_zero 2 hx)
  · have h := ((hd0 a).continuousAt.tendsto.sub_const (quadraticOrbitStripEndpoint ρ)⁻¹).mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))
    rwa [hφa, sub_self] at h
  · refine (hT2.div_const 3).congr fun x => ?_
    rw [div_div, mul_comm ((x - a) ^ 2) 3]

/-- **Cubic expansion at the degenerate critical point (issue #2114, §5).**  At `ρ = ρ_*`, with
`a = quadraticOrbitStripCriticalPoint ρ_*` and `τ = 1 / b(ρ_*)`,
`(φ(x) - τ) / (x - a)³ → 2 / (3 δ²)` as `x → a`, where `δ² = 4 - ρ_*²`; the limit is
`φ'''(a) / 6`. -/
theorem tendsto_quadraticOrbitInverse_sub_div_cube :
    Tendsto (fun x => (quadraticOrbitInverse quadraticOrbitRhoStar x -
        (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹) /
        (x - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3)
      (𝓝[≠] quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar)
      (𝓝 (2 / (3 * (4 - quadraticOrbitRhoStar ^ 2)))) := by
  convert tendsto_phi_sub_div_cube le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
    using 2
  have hpos := rhoStar_sq_lt_four
  rw [div_div, div_div, div_eq_div_iff (mul_ne_zero three_ne_zero hpos.ne')
    (mul_ne_zero hpos.ne' (by norm_num))]
  ring

/-! ### Local inversion -/

/-- **A local inverse of `φ` at `τ` exists (issue #2114, §5).**  At `ρ = ρ_*`, `φ` maps a
neighbourhood of `a` onto a neighbourhood of `τ = 1 / b(ρ_*)`, so `u = Function.invFun φ`
satisfies `φ(u(y)) = y` for `y` near `τ`. -/
theorem eventually_quadraticOrbitInverse_invFun :
    ∀ᶠ y in 𝓝 (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar
        (Function.invFun (quadraticOrbitInverse quadraticOrbitRhoStar) y) = y := by
  obtain ⟨hρ0, -, -, -, -, -⟩ := strip_facts le_rfl rhoStar_lt_two
  obtain ⟨hφa, -, -, -⟩ := critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  have hmono := strictMono_quadraticOrbitInverse_rhoStar
  set φ := quadraticOrbitInverse quadraticOrbitRhoStar with hφdef
  set a := quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar with hadef
  have hc : ContinuousOn φ (Icc (a - 1) (a + 1)) := fun x _ =>
    (hasDerivAt_quadraticOrbitInverse hρ0.le rhoStar_lt_two x).continuousAt.continuousWithinAt
  have hlo : φ (a - 1) < φ a := hmono (by linarith)
  have hhi : φ a < φ (a + 1) := hmono (by linarith)
  rw [hφa] at hlo hhi
  filter_upwards [Ioo_mem_nhds hlo hhi] with y hy
  obtain ⟨x, -, hx⟩ := intermediate_value_Ioo (by linarith) hc hy
  exact Function.invFun_eq ⟨x, hx⟩

/-- A local inverse of `φ` at `τ` tends to `a` and avoids `a` off `τ`. -/
private lemma tendsto_localInverse {u : ℝ → ℝ}
    (hu : ∀ᶠ y in 𝓝 (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto u (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝[≠] quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) := by
  obtain ⟨hφa, -, -, -⟩ := critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  have hmono := strictMono_quadraticOrbitInverse_rhoStar
  set φ := quadraticOrbitInverse quadraticOrbitRhoStar with hφdef
  set a := quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar with hadef
  set τ := (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ with hτdef
  have hu' : ∀ᶠ y in 𝓝[≠] τ, φ (u y) = y := nhdsWithin_le_nhds hu
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩, ?_⟩
  · have h : φ l < τ := hφa ▸ hmono hl
    filter_upwards [hu', nhdsWithin_le_nhds (lt_mem_nhds h)] with y hy hly
    exact hmono.lt_iff_lt.1 (by rw [hy]; exact hly)
  · have h : τ < φ r := hφa ▸ hmono hr
    filter_upwards [hu', nhdsWithin_le_nhds (gt_mem_nhds h)] with y hy hry
    exact hmono.lt_iff_lt.1 (by rw [hy]; exact hry)
  · filter_upwards [hu', self_mem_nhdsWithin] with y hy (hyτ : y ≠ τ) hya
    rw [hya, hφa] at hy
    exact hyτ hy.symm

/-- **Cube-root local inversion, cubed form (issue #2114, §5).**  At `ρ = ρ_*`, every local
inverse `u` of `φ` at `τ = 1 / b(ρ_*)` (for instance `Function.invFun φ`, see
`eventually_quadraticOrbitInverse_invFun`) satisfies `(u(y) - a)³ / (y - τ) → 3 δ² / 2` as
`y → τ`, with `δ² = 4 - ρ_*²` and `a = quadraticOrbitStripCriticalPoint ρ_*`. -/
theorem tendsto_cube_sub_div_of_quadraticOrbitInverse {u : ℝ → ℝ}
    (hu : ∀ᶠ y in 𝓝 (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3 /
        (y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹))
      (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (3 * (4 - quadraticOrbitRhoStar ^ 2) / 2)) := by
  have hpos := rhoStar_sq_lt_four
  have hu' : ∀ᶠ y in 𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar (u y) = y := nhdsWithin_le_nhds hu
  have h := tendsto_quadraticOrbitInverse_sub_div_cube.comp (tendsto_localInverse hu)
  have h2 : Tendsto (fun y => (y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹) /
      (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) ^ 3)
      (𝓝[≠] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 (2 / (3 * (4 - quadraticOrbitRhoStar ^ 2)))) := by
    refine h.congr' ?_
    filter_upwards [hu'] with y hy
    simp only [Function.comp_apply, hy]
  have h3 := h2.inv₀ (by positivity)
  simp only [inv_div] at h3
  exact h3

/-- `(x³ / y)^{1/3} = x / y^{1/3}` for `x, y > 0`. -/
private lemma cube_div_rpow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x ^ 3 / y) ^ (1 / 3 : ℝ) = x / y ^ (1 / 3 : ℝ) := by
  rw [Real.div_rpow (pow_pos hx 3).le hy.le, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast hx.le three_ne_zero]

/-- **Cube-root local inversion from the right (issue #2114, §5).**  At `ρ = ρ_*`, every local
inverse `u` of `φ` at `τ = 1 / b(ρ_*)` satisfies `u(y) - a ~ c (y - τ)^{1/3}` as `y ↓ τ`, with
`c = (3 δ² / 2)^{1/3}`, `δ² = 4 - ρ_*²` and `a = quadraticOrbitStripCriticalPoint ρ_*`. -/
theorem tendsto_sub_div_rpow_of_quadraticOrbitInverse {u : ℝ → ℝ}
    (hu : ∀ᶠ y in 𝓝 (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (u y - quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) /
        (y - (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹) ^ (1 / 3 : ℝ))
      (𝓝[>] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 ((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ))) := by
  obtain ⟨hφa, -, -, -⟩ := critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  have hmono := strictMono_quadraticOrbitInverse_rhoStar
  have h := ((tendsto_cube_sub_div_of_quadraticOrbitInverse hu).mono_left
    (nhdsWithin_mono _ (s := Ioi _) fun y hy => mem_compl_singleton_iff.2 (ne_of_gt hy))).rpow_const
    (p := 1 / 3) (Or.inr (by norm_num))
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hu, self_mem_nhdsWithin] with y hy (hyτ : _ < y)
  have hua : quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar < u y :=
    hmono.lt_iff_lt.1 (by rw [hy, hφa]; exact hyτ)
  exact cube_div_rpow (sub_pos.2 hua) (sub_pos.2 hyτ)

/-- **Cube-root local inversion from the left (issue #2114, §5).**  At `ρ = ρ_*`, every local
inverse `u` of `φ` at `τ = 1 / b(ρ_*)` satisfies `a - u(y) ~ c (τ - y)^{1/3}` as `y ↑ τ`, with
`c = (3 δ² / 2)^{1/3}`, `δ² = 4 - ρ_*²` and `a = quadraticOrbitStripCriticalPoint ρ_*`. -/
theorem tendsto_sub_div_rpow_of_quadraticOrbitInverse_left {u : ℝ → ℝ}
    (hu : ∀ᶠ y in 𝓝 (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹,
      quadraticOrbitInverse quadraticOrbitRhoStar (u y) = y) :
    Tendsto (fun y => (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar - u y) /
        ((quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ - y) ^ (1 / 3 : ℝ))
      (𝓝[<] (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹)
      (𝓝 ((3 * (4 - quadraticOrbitRhoStar ^ 2) / 2) ^ (1 / 3 : ℝ))) := by
  obtain ⟨hφa, -, -, -⟩ := critical_values le_rfl rhoStar_lt_two quadraticOrbitStripParam_rhoStar
  have hmono := strictMono_quadraticOrbitInverse_rhoStar
  have h := ((tendsto_cube_sub_div_of_quadraticOrbitInverse hu).mono_left
    (nhdsWithin_mono _ (s := Iio _) fun y hy => mem_compl_singleton_iff.2 (ne_of_lt hy))).rpow_const
    (p := 1 / 3) (Or.inr (by norm_num))
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hu, self_mem_nhdsWithin] with y hy (hyτ : y < _)
  have hua : u y < quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar :=
    hmono.lt_iff_lt.1 (by rw [hy, hφa]; exact hyτ)
  rw [← neg_sub (quadraticOrbitStripCriticalPoint quadraticOrbitRhoStar) (u y),
    ← neg_sub (quadraticOrbitStripEndpoint quadraticOrbitRhoStar)⁻¹ y,
    Odd.neg_pow (by decide : Odd 3), neg_div_neg_eq]
  exact cube_div_rpow (sub_pos.2 hua) (sub_pos.2 hyτ)

end RealRooted
