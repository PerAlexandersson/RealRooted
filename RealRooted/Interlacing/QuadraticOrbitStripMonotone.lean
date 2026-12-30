/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitCriticalStrip
import all RealRooted.Interlacing.QuadraticOrbitCriticalStrip
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Monotonicity of the conditional endpoint on the critical strip

For `ρ_* ≤ ρ < 2` (`ρ_* = quadraticOrbitRhoStar = 2 sin (π / 4 + 1 / 2)`) RealRooted issue #2114,
§5, defines `v = v(ρ) ≥ 1` by `arctan v + 1 / (2 v) = θ = arcsin (ρ / 2)`
(`quadraticOrbitStripParam`) and the conditional upper endpoint
`b(ρ) = 4 v / (δ (1 + v²))`, `δ = √(4 - ρ²)` (`quadraticOrbitStripEndpoint`), and states that
`b` increases from `1 / cos (π / 4 + 1 / 2) = 3.5518...` to `4`.  This file proves it:

* `strictMonoOn_quadraticOrbitStripParam`: `v` is strictly increasing on `[ρ_*, 2)`;
* `strictMonoOn_quadraticOrbitStripEndpoint`: `b` is strictly increasing on `[ρ_*, 2)`;
* `quadraticOrbitStripEndpoint_mem_Ico`: `1 / cos (π / 4 + 1 / 2) ≤ b(ρ) < 4` on the strip.

Together with `quadraticOrbitStripEndpoint_rhoStar` and `tendsto_quadraticOrbitStripEndpoint_two`
(`QuadraticOrbitCriticalStrip`) this is the full statement of §5 about `b`.  As in the issue, it
is a statement about real functions only; the hypothesis that real-rooted rows occur at
arbitrarily large indices is not touched.

## Proof

We parametrize by `v` instead of `ρ`.  With `F(v) = arctan v + 1 / (2 v)` we have `θ = F(v)`,
`δ = 2 cos θ`, hence `1 / b = C(v) := (1 + v²) cos (F v) / (2 v)`.  Since `F` and `arcsin` are
strictly increasing, so is `ρ ↦ v(ρ)`, and it remains to show that `C` is strictly decreasing on
`[1, ∞)`.  Its derivative is `(v² - 1) / (2 v²) · (cos θ - sin θ / (2 v))`, and with
`s = 1 / (2 v)` the addition formulas give
`√(1 + v²) (cos θ - sin θ / (2 v)) = cos s / 2 - (v + s) sin s`, which is negative because
`s cos s < sin s` (`s < tan s`) and `(v + s) s = 1 / 2 + s²`.

The function `F`, its monotonicity and the positivity of `ρ_*` are the private API of
`QuadraticOrbitCriticalStrip`, imported with `import all` (as is the definition of `b`).
-/

public section

open Filter Topology Set
open scoped Real

noncomputable section

namespace RealRooted

/-! ### `v(ρ)` is increasing -/

/-- `ρ > 0` on the strip. -/
private lemma pos_of_rhoStar_le {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) : 0 < ρ :=
  rhoStar_bounds.2.2.2.trans_le hρ

/-- **`v(ρ)` is strictly increasing on the critical strip (issue #2114, §5).**  The parameter
`v = quadraticOrbitStripParam ρ`, defined by `arctan v + 1 / (2 v) = arcsin (ρ / 2)`, is strictly
increasing on `[ρ_*, 2)`. -/
theorem strictMonoOn_quadraticOrbitStripParam :
    StrictMonoOn quadraticOrbitStripParam (Ico quadraticOrbitRhoStar 2) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  obtain ⟨hv₁, he₁⟩ := quadraticOrbitStripParam_spec h₁.1 h₁.2
  obtain ⟨hv₂, he₂⟩ := quadraticOrbitStripParam_spec h₂.1 h₂.2
  have hρ₁ := pos_of_rhoStar_le h₁.1
  refine (strictMonoOn_stripF.lt_iff_lt hv₁ hv₂).1 ?_
  rw [stripF, stripF, he₁, he₂]
  exact Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith [h₂.2])

/-! ### The reciprocal endpoint as a function of `v` -/

/-- `C(v) = (1 + v²) cos (F v) / (2 v)`; on the strip `1 / b(ρ) = C(v(ρ))`. -/
private def stripC (v : ℝ) : ℝ := (1 + v ^ 2) / (2 * v) * Real.cos (stripF v)

private lemma hasDerivAt_stripC {v : ℝ} (hv : 0 < v) :
    HasDerivAt stripC
      ((v ^ 2 - 1) / (2 * v ^ 2) * (Real.cos (stripF v) - Real.sin (stripF v) / (2 * v))) v := by
  have h1 : HasDerivAt (fun v : ℝ => (1 + v ^ 2) / (2 * v))
      ((2 * v * (2 * v) - (1 + v ^ 2) * 2) / (2 * v) ^ 2) v := by
    refine (((hasDerivAt_pow 2 v).const_add 1).div ((hasDerivAt_id' v).const_mul 2)
      (by positivity)).congr_deriv ?_
    push_cast
    ring
  have hq : (1 + v ^ 2) ≠ 0 := by positivity
  refine (h1.mul (hasDerivAt_stripF hv).cos).congr_deriv ?_
  field_simp
  ring

/-- `cos θ - sin θ / (2 v) < 0` for `θ = F(v)`, `v > 1`. -/
private lemma cos_sub_sin_div_neg {v : ℝ} (hv : 1 < v) :
    Real.cos (stripF v) - Real.sin (stripF v) / (2 * v) < 0 := by
  have hv0 : 0 < v := by linarith
  have hE : Real.cos (stripF v) - Real.sin (stripF v) / (2 * v) =
      (Real.cos (2 * v)⁻¹ / 2 - (v + (2 * v)⁻¹) * Real.sin (2 * v)⁻¹) / √(1 + v ^ 2) := by
    rw [stripF, Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
    field_simp
    ring
  rw [hE]
  set s := (2 * v)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < π / 2 := by
    have := Real.pi_gt_three
    have : s < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs1⟩
  have hst : s * Real.cos s < Real.sin s := by
    have h := Real.lt_tan hs0 hs1
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
  have hvs : v * s = 1 / 2 := by
    rw [hs]
    field_simp
  have h1 := mul_lt_mul_of_pos_left hst (by positivity : 0 < v + s)
  have h2 : 0 ≤ s * s * Real.cos s := by positivity
  have h3 : v * s * Real.cos s = Real.cos s / 2 := by rw [hvs]; ring
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  nlinarith

private lemma strictAntiOn_stripC : StrictAntiOn stripC (Ici 1) :=
  strictAntiOn_of_deriv_neg (convex_Ici 1)
    (fun v hv => (hasDerivAt_stripC (by linarith [mem_Ici.1 hv])).continuousAt.continuousWithinAt)
    fun v hv => by
      rw [interior_Ici] at hv
      have hv1 : 1 < v := hv
      rw [(hasDerivAt_stripC (by linarith)).deriv]
      refine mul_neg_of_pos_of_neg (div_pos (by nlinarith) (by positivity))
        (cos_sub_sin_div_neg hv1)

/-- On the strip, `b(ρ) = 1 / C(v(ρ))` and `C(v(ρ)) > 0`. -/
private lemma stripEndpoint_eq {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) :
    quadraticOrbitStripEndpoint ρ = (stripC (quadraticOrbitStripParam ρ))⁻¹ ∧
      0 < stripC (quadraticOrbitStripParam ρ) := by
  have hρ0 := pos_of_rhoStar_le hρ
  obtain ⟨hv1, he⟩ := quadraticOrbitStripParam_spec hρ hρ2
  have hv0 : 0 < quadraticOrbitStripParam ρ := by linarith
  have hr : 0 < 1 - (ρ / 2) ^ 2 := by nlinarith
  have hsq : 0 < √(1 - (ρ / 2) ^ 2) := Real.sqrt_pos.2 hr
  have hC : stripC (quadraticOrbitStripParam ρ) = (1 + quadraticOrbitStripParam ρ ^ 2) /
      (2 * quadraticOrbitStripParam ρ) * √(1 - (ρ / 2) ^ 2) := by
    rw [stripC, stripF, he, Real.cos_arcsin]
  have hδ : √(4 - ρ ^ 2) = 2 * √(1 - (ρ / 2) ^ 2) := by
    rw [show 4 - ρ ^ 2 = 2 ^ 2 * (1 - (ρ / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by rw [hC]; positivity⟩
  rw [hC, quadraticOrbitStripEndpoint, hδ]
  field_simp
  ring

/-! ### The endpoint is increasing -/

/-- **The conditional endpoint is strictly increasing (issue #2114, §5).**  The conditional upper
endpoint `b(ρ) = 4 v / (δ (1 + v²))` (`quadraticOrbitStripEndpoint`) is strictly increasing on
the critical strip `[ρ_*, 2)`. -/
theorem strictMonoOn_quadraticOrbitStripEndpoint :
    StrictMonoOn quadraticOrbitStripEndpoint (Ico quadraticOrbitRhoStar 2) := by
  intro ρ₁ h₁ ρ₂ h₂ hlt
  obtain ⟨e₁, c₁⟩ := stripEndpoint_eq h₁.1 h₁.2
  obtain ⟨e₂, c₂⟩ := stripEndpoint_eq h₂.1 h₂.2
  have hv := strictMonoOn_quadraticOrbitStripParam h₁ h₂ hlt
  have hC := strictAntiOn_stripC (quadraticOrbitStripParam_spec h₁.1 h₁.2).1
    (quadraticOrbitStripParam_spec h₂.1 h₂.2).1 hv
  rw [e₁, e₂]
  exact (inv_lt_inv₀ c₁ c₂).2 hC

/-- **The range of the conditional endpoint (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`,
`1 / cos (π / 4 + 1 / 2) ≤ b(ρ) < 4`: the endpoint increases from its value at `ρ_*`
(`quadraticOrbitStripEndpoint_rhoStar`) towards its limit `4` at `ρ = 2`
(`tendsto_quadraticOrbitStripEndpoint_two`). -/
theorem quadraticOrbitStripEndpoint_mem_Ico {ρ : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) :
    quadraticOrbitStripEndpoint ρ ∈ Ico (Real.cos (π / 4 + 1 / 2))⁻¹ 4 := by
  have hmono := strictMonoOn_quadraticOrbitStripEndpoint
  have hmem : ρ ∈ Ico quadraticOrbitRhoStar 2 := ⟨hρ, hρ2⟩
  refine ⟨?_, ?_⟩
  · rw [← quadraticOrbitStripEndpoint_rhoStar]
    exact (hmono.le_iff_le ⟨le_rfl, hρ.trans_lt hρ2⟩ hmem).2 hρ
  · set ρ' := (ρ + 2) / 2 with hρ'
    have hmem' : ρ' ∈ Ico quadraticOrbitRhoStar 2 := ⟨by linarith, by linarith⟩
    have hle : quadraticOrbitStripEndpoint ρ' ≤ 4 := by
      refine ge_of_tendsto tendsto_quadraticOrbitStripEndpoint_two ?_
      filter_upwards [Ioo_mem_nhdsLT (show ρ' < 2 by linarith)] with x hx
      exact (hmono.le_iff_le hmem' ⟨by linarith [hx.1], hx.2⟩).2 hx.1.le
    exact (hmono hmem hmem' (by linarith)).trans_le hle

end RealRooted
