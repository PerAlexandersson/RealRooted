module

public import RealRooted.Interlacing.QuadraticOrbitEndpoint
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotics of the upper endpoint `b(ρ)` of the quadratic orbit root measure

For `ρ > 2` put `κ = √(ρ² - 4)`, `η = arcosh (ρ / 2)` and let `w > 1` solve
`arccoth w - 1 / (2 w) = η` (`quadraticOrbitEdgeParam`).  The limiting root measure of the
quadratic differential orbit has upper endpoint `b(ρ) = 4 w / (κ (w² - 1))`
(`quadraticOrbitEndpoint`, RealRooted issue #2114, §2).  The issue states that `b(ρ) → 4` as
`ρ ↓ 2` and `b(ρ) ~ e ρ` as `ρ → ∞`; this file proves both.

* `tendsto_quadraticOrbitEdgeParam_nhdsGT_two`: `w(ρ) → ∞` as `ρ ↓ 2`;
* `tendsto_quadraticOrbitEndpoint_nhdsGT_two`, `continuousWithinAt_quadraticOrbitEndpoint_two`:
  `b(ρ) → 4 = b(2)` as `ρ ↓ 2`;
* `tendsto_quadraticOrbitEdgeParam_atTop`: `w(ρ) → 1` as `ρ → ∞`;
* `tendsto_quadraticOrbitEndpoint_div_atTop`, `quadraticOrbitEndpoint_isEquivalent_atTop`:
  `b(ρ) / ρ → e`, that is `b(ρ) ~ e ρ`, as `ρ → ∞`.

The proofs are elementary.  The series `arccoth w = ∑ w ^ (-(2 k + 1)) / (2 k + 1)` gives
`1 / w ≤ arccoth w ≤ w / (w² - 1)`, hence `1 ≤ 2 w η ≤ (w² + 1) / (w² - 1)` and
`η (w - 1) ≤ 1`.  As `ρ ↓ 2` we have `η → 0`, so `w → ∞`, `2 w η → 1` and
`κ / η = 2 sinh η / η → 2`, whence `κ w → 1` and `b = 4 / (κ w) · w² / (w² - 1) → 4`.
As `ρ → ∞` we have `η → ∞`, so `w → 1`, and the equation for `w` gives the closed form
`b(ρ) / ρ = w e^{1 / w} / (w + 1)² · (1 + κ / ρ)² / (κ / ρ)`, which tends to `(e / 4) · 4`.
-/

public section

open Filter Topology Set Asymptotics

namespace RealRooted

/-! ### Elementary bounds for `arccoth` -/

/-- `2 / w ≤ log ((w + 1) / (w - 1)) ≤ 2 w / (w² - 1)` for `w > 1`, from the series of
`log (1 + x) - log (1 - x)` at `x = 1 / w`. -/
private lemma log_ratio_bounds {w : ℝ} (hw : 1 < w) :
    2 / w ≤ Real.log ((w + 1) / (w - 1)) ∧
      Real.log ((w + 1) / (w - 1)) ≤ 2 * w / (w ^ 2 - 1) := by
  have hw0 : 0 < w := by linarith
  have hw1 : w - 1 ≠ 0 := by linarith
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  have hx0 : 0 < w⁻¹ := inv_pos.2 hw0
  have hx1 : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hx1⟩)
  have heq : Real.log (1 + w⁻¹) - Real.log (1 - w⁻¹) = Real.log ((w + 1) / (w - 1)) := by
    rw [← Real.log_div (by positivity) (by linarith)]
    congr 1
    field_simp
  rw [heq] at hs
  constructor
  · have := le_hasSum hs 0 fun k _ => by positivity
    simpa [div_eq_mul_inv] using this
  · have hg : HasSum (fun k : ℕ => 2 * w⁻¹ * (w⁻¹ ^ 2) ^ k) (2 * w⁻¹ * (1 - w⁻¹ ^ 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
    have hle := hasSum_le (fun k => ?_) hs hg
    · refine hle.trans_eq ?_
      field_simp
    · rw [show 2 * w⁻¹ * (w⁻¹ ^ 2) ^ k = 2 * w⁻¹ ^ (2 * k + 1) by ring]
      have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [k.cast_nonneg (α := ℝ)]
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx0.le (2 * k + 1))
      linarith

/-- `1 ≤ 2 w η ≤ (w² + 1) / (w² - 1)` for `ρ > 2`, with `η = arcosh (ρ / 2)`. -/
private lemma edgeParam_arcosh_bounds {ρ : ℝ} (hρ : 2 < ρ) :
    1 ≤ 2 * quadraticOrbitEdgeParam ρ * Real.arcosh (ρ / 2) ∧
      2 * quadraticOrbitEdgeParam ρ * Real.arcosh (ρ / 2) ≤
        (quadraticOrbitEdgeParam ρ ^ 2 + 1) / (quadraticOrbitEdgeParam ρ ^ 2 - 1) := by
  obtain ⟨hw, hspec⟩ := quadraticOrbitEdgeParam_spec hρ
  set w := quadraticOrbitEdgeParam ρ
  obtain ⟨hlo, hhi⟩ := log_ratio_bounds hw
  set L := Real.log ((w + 1) / (w - 1))
  have hw0 : 0 < w := by linarith
  have h1 : 0 < w ^ 2 - 1 := by nlinarith
  have hrw : 2 * w * Real.arcosh (ρ / 2) = w * L - 1 := by
    rw [← hspec]
    field_simp
  rw [hrw]
  have hlo' := (div_le_iff₀ hw0).1 hlo
  have hhi' := (le_div_iff₀ h1).1 hhi
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_left hhi' hw0.le]

/-- `w ≤ 1 + 1 / η` for `ρ > 2`, with `η = arcosh (ρ / 2)`. -/
private lemma edgeParam_le_one_add {ρ : ℝ} (hρ : 2 < ρ) :
    quadraticOrbitEdgeParam ρ ≤ 1 + (Real.arcosh (ρ / 2))⁻¹ := by
  obtain ⟨hw, hspec⟩ := quadraticOrbitEdgeParam_spec hρ
  set w := quadraticOrbitEdgeParam ρ
  have hhi := (log_ratio_bounds hw).2
  have hw0 : 0 < w := by linarith
  have h1 : 0 < w ^ 2 - 1 := by nlinarith
  have hη : 0 < Real.arcosh (ρ / 2) := Real.arcosh_pos (by linarith)
  have hle : Real.arcosh (ρ / 2) ≤ w / (w ^ 2 - 1) := by
    rw [← hspec]
    have : 0 < (2 * w)⁻¹ := by positivity
    have : w / (w ^ 2 - 1) = 2 * w / (w ^ 2 - 1) / 2 := by ring
    linarith
  have hle' := (le_div_iff₀ h1).1 hle
  have key : (w - 1) * Real.arcosh (ρ / 2) ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_right h (by linarith : (0 : ℝ) < w + 1)]
  rw [← sub_le_iff_le_add', ← one_div, le_div_iff₀ hη]
  exact key

/-- `sinh (arcosh (ρ / 2)) = κ / 2`. -/
private lemma sinh_arcosh_half {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Real.sinh (Real.arcosh (ρ / 2)) = √(ρ ^ 2 - 4) / 2 := by
  rw [Real.sinh_arcosh (by linarith), show (ρ / 2) ^ 2 - 1 = (ρ ^ 2 - 4) / 2 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

/-- `exp (arcosh (ρ / 2)) = (ρ + κ) / 2`. -/
private lemma exp_arcosh_half {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Real.exp (Real.arcosh (ρ / 2)) = (ρ + √(ρ ^ 2 - 4)) / 2 := by
  rw [Real.exp_arcosh (by linarith), show (ρ / 2) ^ 2 - 1 = (ρ ^ 2 - 4) / 2 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- `(v² + 1) / (v² - 1) → 1` as `v → ∞`. -/
private lemma tendsto_sq_add_one_div_sq_sub_one :
    Tendsto (fun v : ℝ => (v ^ 2 + 1) / (v ^ 2 - 1)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun v : ℝ => v ^ 2 - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ)
      (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsq)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with v hv
  have : v ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-! ### The limit `ρ ↓ 2` -/

/-- `η = arcosh (ρ / 2) → 0⁺` as `ρ ↓ 2`. -/
private lemma tendsto_arcosh_half_nhdsGT :
    Tendsto (fun ρ : ℝ => Real.arcosh (ρ / 2)) (𝓝[>] 2) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun ρ : ℝ => Real.log (ρ / 2 + √((ρ / 2) ^ 2 - 1))) 2 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 2))
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [← Real.exp_arcosh (by linarith [hρ.out]), Real.log_exp]
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact Real.arcosh_pos (by linarith [hρ.out])

/-- `κ / η → 2` as `ρ ↓ 2`, since `κ = 2 sinh η`. -/
private lemma tendsto_sqrt_div_arcosh :
    Tendsto (fun ρ : ℝ => (Real.arcosh (ρ / 2))⁻¹ * √(ρ ^ 2 - 4)) (𝓝[>] 2) (𝓝 2) := by
  have h := ((Real.hasDerivAt_sinh 0).tendsto_slope_zero_right).comp tendsto_arcosh_half_nhdsGT
  have h2 := h.const_mul 2
  simp only [Real.cosh_zero, zero_add, Real.sinh_zero, sub_zero, smul_eq_mul, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  simp only [Function.comp_apply, sinh_arcosh_half (le_of_lt hρ)]
  ring

/-- **`w(ρ) → ∞` as `ρ ↓ 2`.** -/
theorem tendsto_quadraticOrbitEdgeParam_nhdsGT_two :
    Tendsto quadraticOrbitEdgeParam (𝓝[>] 2) atTop := by
  have h := (tendsto_inv_nhdsGT_zero.comp tendsto_arcosh_half_nhdsGT).atTop_div_const
    (two_pos (α := ℝ))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hη : 0 < Real.arcosh (ρ / 2) := Real.arcosh_pos (by linarith [hρ.out])
  have hb := (edgeParam_arcosh_bounds hρ).1
  simp only [Function.comp_apply]
  rw [div_le_iff₀ two_pos, inv_le_iff_one_le_mul₀ hη]
  linarith

/-- `2 w η → 1` as `ρ ↓ 2`. -/
private lemma tendsto_edgeParam_mul_arcosh :
    Tendsto (fun ρ => 2 * quadraticOrbitEdgeParam ρ * Real.arcosh (ρ / 2)) (𝓝[>] 2) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sq_add_one_div_sq_sub_one.comp tendsto_quadraticOrbitEdgeParam_nhdsGT_two) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ using (edgeParam_arcosh_bounds hρ).1
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ using (edgeParam_arcosh_bounds hρ).2

/-- `κ w → 1` as `ρ ↓ 2`. -/
private lemma tendsto_sqrt_mul_edgeParam :
    Tendsto (fun ρ => √(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ) (𝓝[>] 2) (𝓝 1) := by
  have h := (tendsto_sqrt_div_arcosh.mul tendsto_edgeParam_mul_arcosh).div_const 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hη : Real.arcosh (ρ / 2) ≠ 0 := (Real.arcosh_pos (by linarith [hρ.out])).ne'
  field_simp

/-- **`b(ρ) → 4` as `ρ ↓ 2`** (RealRooted issue #2114, §2). -/
theorem tendsto_quadraticOrbitEndpoint_nhdsGT_two :
    Tendsto quadraticOrbitEndpoint (𝓝[>] 2) (𝓝 4) := by
  have hsq : Tendsto (fun ρ => quadraticOrbitEdgeParam ρ ^ 2 - 1) (𝓝[>] 2) atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ)
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_quadraticOrbitEdgeParam_nhdsGT_two)
  have h := ((tendsto_const_nhds (x := (4 : ℝ))).div tendsto_sqrt_mul_edgeParam one_ne_zero).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hρ' : 2 < ρ := hρ
  obtain ⟨hw, -⟩ := quadraticOrbitEdgeParam_spec hρ'
  have hκ : 0 < √(ρ ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have hw0 : quadraticOrbitEdgeParam ρ ≠ 0 := by linarith
  have hw2 : quadraticOrbitEdgeParam ρ ^ 2 - 1 ≠ 0 := by nlinarith
  rw [quadraticOrbitEndpoint_of_two_lt hρ']
  field_simp
  ring

/-- `b` is continuous from the right at `ρ = 2`, where `b(2) = 4`. -/
theorem continuousWithinAt_quadraticOrbitEndpoint_two :
    ContinuousWithinAt quadraticOrbitEndpoint (Ici 2) 2 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, quadraticOrbitEndpoint_two]
  exact tendsto_quadraticOrbitEndpoint_nhdsGT_two

/-! ### The limit `ρ → ∞` -/

/-- `η = arcosh (ρ / 2) → ∞` as `ρ → ∞`, since `log (ρ / 2) ≤ η`. -/
private lemma tendsto_arcosh_half_atTop :
    Tendsto (fun ρ : ℝ => Real.arcosh (ρ / 2)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const two_pos))
  filter_upwards [eventually_ge_atTop 2] with ρ hρ
  simp only [Function.comp_apply, id]
  rw [Real.log_le_iff_le_exp (by linarith), Real.exp_arcosh (by linarith)]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- **`w(ρ) → 1` as `ρ → ∞`.** -/
theorem tendsto_quadraticOrbitEdgeParam_atTop :
    Tendsto quadraticOrbitEdgeParam atTop (𝓝 1) := by
  have hup : Tendsto (fun ρ : ℝ => 1 + (Real.arcosh (ρ / 2))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_arcosh_half_atTop.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 2] with ρ hρ using (quadraticOrbitEdgeParam_spec hρ).1.le
  · filter_upwards [eventually_gt_atTop 2] with ρ hρ using edgeParam_le_one_add hρ

/-- The closed form `b(ρ) / ρ = w e^{1 / w} / (w + 1)² · (1 + κ / ρ)² / (κ / ρ)` for `ρ > 2`,
from `(w + 1) / (w - 1) = e^{2 η + 1 / w}` and `e^η = (ρ + κ) / 2`. -/
private lemma endpoint_div_eq {ρ : ℝ} (hρ : 2 < ρ) :
    quadraticOrbitEndpoint ρ / ρ =
      quadraticOrbitEdgeParam ρ * Real.exp (quadraticOrbitEdgeParam ρ)⁻¹ /
          (quadraticOrbitEdgeParam ρ + 1) ^ 2 *
        ((1 + √(ρ ^ 2 - 4) / ρ) ^ 2 / (√(ρ ^ 2 - 4) / ρ)) := by
  obtain ⟨hw, hspec⟩ := quadraticOrbitEdgeParam_spec hρ
  rw [quadraticOrbitEndpoint_of_two_lt hρ]
  set w := quadraticOrbitEdgeParam ρ
  set κ := √(ρ ^ 2 - 4)
  have hκ : 0 < κ := Real.sqrt_pos.2 (by nlinarith)
  have hw1 : 0 < w - 1 := by linarith
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  have hpos : 0 < (w + 1) / (w - 1) := by positivity
  have hlog : Real.log ((w + 1) / (w - 1)) = Real.arcosh (ρ / 2) + Real.arcosh (ρ / 2) + w⁻¹ := by
    have : (2 * w)⁻¹ = w⁻¹ / 2 := by rw [mul_inv]; ring
    linarith
  have hE : (w + 1) / (w - 1) = ((ρ + κ) / 2) ^ 2 * Real.exp w⁻¹ := by
    rw [← Real.exp_log hpos, hlog, Real.exp_add, Real.exp_add, exp_arcosh_half hρ.le]
    ring
  have hX : Real.exp w⁻¹ = (w + 1) / (w - 1) / ((ρ + κ) / 2) ^ 2 := by
    rw [hE]
    field_simp
  have hρκ : 0 < ρ + κ := by linarith
  have hρ0 : ρ ≠ 0 := by linarith
  rw [hX]
  field_simp
  ring

/-- **`b(ρ) / ρ → e` as `ρ → ∞`** (RealRooted issue #2114, §2). -/
theorem tendsto_quadraticOrbitEndpoint_div_atTop :
    Tendsto (fun ρ => quadraticOrbitEndpoint ρ / ρ) atTop (𝓝 (Real.exp 1)) := by
  have hw := tendsto_quadraticOrbitEdgeParam_atTop
  have h1 : Tendsto (fun ρ => quadraticOrbitEdgeParam ρ * Real.exp (quadraticOrbitEdgeParam ρ)⁻¹ /
      (quadraticOrbitEdgeParam ρ + 1) ^ 2) atTop (𝓝 (1 * Real.exp 1⁻¹ / (1 + 1) ^ 2)) :=
    (hw.mul ((Real.continuous_exp.tendsto _).comp (hw.inv₀ one_ne_zero))).div
      ((hw.add tendsto_const_nhds).pow 2) (by norm_num)
  have hs : Tendsto (fun ρ : ℝ => √(ρ ^ 2 - 4) / ρ) atTop (𝓝 1) := by
    have h4 : Tendsto (fun ρ : ℝ => 4 / ρ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have h := (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℝ))).sub h4)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    simp only [Function.comp_apply]
    rw [show 1 - 4 / ρ ^ 2 = (ρ ^ 2 - 4) / ρ ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hρ.le]
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add hs).pow 2 |>.div hs one_ne_zero
  have h := h1.mul h2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with ρ hρ using (endpoint_div_eq hρ).symm

/-- **`b(ρ) ~ e ρ` as `ρ → ∞`** (RealRooted issue #2114, §2). -/
theorem quadraticOrbitEndpoint_isEquivalent_atTop :
    quadraticOrbitEndpoint ~[atTop] fun ρ => Real.exp 1 * ρ := by
  refine isEquivalent_of_tendsto_one ?_
  have h := tendsto_quadraticOrbitEndpoint_div_atTop.div_const (Real.exp 1)
  rw [div_self (Real.exp_pos 1).ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have := Real.exp_pos 1
  simp only [Pi.div_apply]
  field_simp

end RealRooted
