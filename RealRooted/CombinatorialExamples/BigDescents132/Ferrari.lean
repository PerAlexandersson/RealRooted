/-
MIT License

Copyright (c) 2026 Yoon-Jong Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ferrari for big-descents polynomials

Equianharmonic Ferrari coordinates, quartic geometry, and exact interval arithmetic.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology

/-! ### 1. Equianharmonic `I = 0` Ferrari `σ`-Parameterization & Root Geometry -/

/-- `τ(σ) = 1 + σ² ≥ 1`. -/
noncomputable def ftau (σ : ℝ) : ℝ := 1 + σ ^ 2

/-- `c(σ) = √(τ² + τ + 1)`. -/
noncomputable def fc (σ : ℝ) : ℝ := Real.sqrt ((ftau σ) ^ 2 + ftau σ + 1)

/-- `√u(σ) = τ^{3/2} + σ c > 0`. -/
noncomputable def fsu (σ : ℝ) : ℝ := ftau σ * Real.sqrt (ftau σ) + σ * fc σ

/-- `u(σ) = (√u(σ))² > 0`. -/
noncomputable def fu (σ : ℝ) : ℝ := (fsu σ) ^ 2

/-- `s(σ) = 1 + u(σ) > 1`. -/
noncomputable def fs (σ : ℝ) : ℝ := 1 + fu σ

/-- Real-root separation `d_r(σ) = √(2c - τ - 2) > 0`. -/
noncomputable def fdr (σ : ℝ) : ℝ := Real.sqrt (2 * fc σ - ftau σ - 2)

/-- Complex-root imaginary scale `d_c(σ) = √(2c + τ + 2) > 0`. -/
noncomputable def fdc (σ : ℝ) : ℝ := Real.sqrt (2 * fc σ + ftau σ + 2)

/-- Reciprocal complex branch point `z_c(σ)⁻¹ = (1 - √u σ) - i √u d_c`. -/
noncomputable def fzcInv (σ : ℝ) : ℂ := ⟨1 - fsu σ * σ, -(fsu σ * fdc σ)⟩

/-- Upper-half-plane complex branch point `z_c(σ) = (1 - √u σ - i √u d_c)⁻¹`. -/
noncomputable def fzc (σ : ℝ) : ℂ := (fzcInv σ)⁻¹

/-- Smaller real branch point `r_1(σ) = (1 + √u (σ + d_r))⁻¹`. -/
noncomputable def fr1 (σ : ℝ) : ℝ := (1 + fsu σ * (σ + fdr σ))⁻¹

/-- Larger real branch point `r_2(σ) = (1 + √u (σ - d_r))⁻¹`. -/
noncomputable def fr2 (σ : ℝ) : ℝ := (1 + fsu σ * (σ - fdr σ))⁻¹

/-- Complex branch-point modulus `R(σ) = ‖z_c(σ)‖`. -/
noncomputable def fR (σ : ℝ) : ℝ := ‖fzc σ‖

/-- Complex branch-point argument `θ(σ) = arg(z_c(σ)) ∈ (0, 2π/3)`. -/
noncomputable def fth (σ : ℝ) : ℝ := Complex.arg (fzc σ)

/-- Principal branch factor `g(z)` appearing in the complex-cut integral:
    `g(z) = (1 - z/conj(z_c))^{1/2} (1 - z/r_1)^{1/2} (1 - z/r_2)^{1/2} / (2 u z (1 - s z))`. -/
noncomputable def fg (σ : ℝ) (z : ℂ) : ℂ :=
  (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) *
  (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2) *
  (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2) /
  (2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z))

/-- Phase offset `ψ(σ) = -arg(g(z_c(σ))) - π ∈ (-π, -π/2)`. -/
noncomputable def fpsi (σ : ℝ) : ℝ := -Complex.arg (fg σ (fzc σ)) - Real.pi

theorem ftau_ge_one (σ : ℝ) : 1 ≤ ftau σ := by unfold ftau; nlinarith [sq_nonneg σ]
theorem ftau_pos (σ : ℝ) : 0 < ftau σ := lt_of_lt_of_le zero_lt_one (ftau_ge_one σ)
theorem ftau_neg (σ : ℝ) : ftau (-σ) = ftau σ := by unfold ftau; ring

theorem fc_sq (σ : ℝ) : (fc σ) ^ 2 = (ftau σ) ^ 2 + ftau σ + 1 :=
  Real.sq_sqrt (by nlinarith [ftau_ge_one σ])

theorem fc_pos (σ : ℝ) : 0 < fc σ :=
  Real.sqrt_pos.mpr (by nlinarith [ftau_ge_one σ])

theorem fc_neg (σ : ℝ) : fc (-σ) = fc σ := by unfold fc; rw [ftau_neg]

theorem fc_gt_tau_add_half (σ : ℝ) : ftau σ + 1 / 2 < fc σ := by
  have h1 : 0 < fc σ := fc_pos σ
  have h2 : (ftau σ + 1 / 2) ^ 2 < (fc σ) ^ 2 := by rw [fc_sq]; nlinarith
  nlinarith

theorem fc_lt_tau_add_one (σ : ℝ) : fc σ < ftau σ + 1 := by
  have h1 : 0 < ftau σ + 1 := by linarith [ftau_ge_one σ]
  have h2 : (fc σ) ^ 2 < (ftau σ + 1) ^ 2 := by rw [fc_sq]; nlinarith [ftau_ge_one σ]
  nlinarith

theorem fsu_mul_conj (σ : ℝ) :
    fsu σ * (ftau σ * Real.sqrt (ftau σ) - σ * fc σ) = 1 := by
  unfold fsu
  have ht : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt (ftau_pos σ).le
  have hc : (fc σ) ^ 2 = (ftau σ) ^ 2 + ftau σ + 1 := fc_sq σ
  have hs : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
  calc (ftau σ * Real.sqrt (ftau σ) + σ * fc σ) * (ftau σ * Real.sqrt (ftau σ) - σ * fc σ)
      = (ftau σ) ^ 2 * (Real.sqrt (ftau σ)) ^ 2 - σ ^ 2 * (fc σ) ^ 2 := by ring
    _ = (ftau σ) ^ 2 * ftau σ - (ftau σ - 1) * ((ftau σ) ^ 2 + ftau σ + 1) := by rw [ht, hc, hs]
    _ = 1 := by ring

theorem fsu_pos (σ : ℝ) : 0 < fsu σ := by
  have hmul := fsu_mul_conj σ
  have hsum : 0 < fsu σ + (ftau σ * Real.sqrt (ftau σ) - σ * fc σ) := by
    unfold fsu; have := ftau_pos σ; have := Real.sqrt_pos.mpr this; nlinarith
  nlinarith

theorem fsu_neg (σ : ℝ) : fsu (-σ) = (fsu σ)⁻¹ := by
  have h1 : fsu (-σ) = ftau σ * Real.sqrt (ftau σ) - σ * fc σ := by
    unfold fsu; rw [ftau_neg, fc_neg]; ring
  rw [h1]
  exact eq_inv_of_mul_eq_one_right (fsu_mul_conj σ)

theorem fsu_zero : fsu 0 = 1 := by unfold fsu ftau fc; simp

theorem fsu_sub_inv (σ : ℝ) : fsu σ - (fsu σ)⁻¹ = 2 * σ * fc σ := by
  rw [← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]; ring

theorem fsu_sq_sub_one (σ : ℝ) : (fsu σ) ^ 2 - 1 = 2 * σ * fc σ * fsu σ := by
  have h := fsu_sub_inv σ; have hpos := (fsu_pos σ).ne'
  calc (fsu σ) ^ 2 - 1 = (fsu σ - (fsu σ)⁻¹) * fsu σ := by field_simp
    _ = 2 * σ * fc σ * fsu σ := by rw [h]

theorem fu_pos (σ : ℝ) : 0 < fu σ := sq_pos_of_pos (fsu_pos σ)
theorem fs_gt_one (σ : ℝ) : 1 < fs σ := by unfold fs; linarith [fu_pos σ]
theorem fs_pos (σ : ℝ) : 0 < fs σ := lt_trans zero_lt_one (fs_gt_one σ)

theorem fsu_strictMono : StrictMono fsu := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → a < b → fsu a < fsu b := by
    intro a b ha hab
    unfold fsu
    have htau : ftau a < ftau b := by unfold ftau; nlinarith
    have hst : Real.sqrt (ftau a) < Real.sqrt (ftau b) :=
      Real.sqrt_lt_sqrt (ftau_pos a).le htau
    have hc : fc a < fc b := by
      unfold fc
      exact Real.sqrt_lt_sqrt (by nlinarith [ftau_ge_one a])
        (by nlinarith [ftau_ge_one a])
    have h1 : ftau a * Real.sqrt (ftau a) < ftau b * Real.sqrt (ftau b) :=
      mul_lt_mul'' htau hst (ftau_pos a).le (Real.sqrt_nonneg _)
    have h2 : a * fc a < b * fc b := by nlinarith [fc_pos a, fc_pos b]
    linarith
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact hnonneg a b ha hab
  · by_cases hb : 0 ≤ b
    · have h1 : fsu 0 < fsu (-a) := hnonneg 0 (-a) le_rfl (by linarith)
      rw [fsu_zero, fsu_neg] at h1
      have h2 : fsu a < 1 := by
        have hpos := fsu_pos a
        have h3 : 1 * fsu a < (fsu a)⁻¹ * fsu a := mul_lt_mul_of_pos_right h1 hpos
        rwa [one_mul, inv_mul_cancel₀ hpos.ne'] at h3
      rcases eq_or_lt_of_le hb with rfl | hb'
      · rwa [fsu_zero]
      · exact lt_trans h2 (by rw [← fsu_zero]; exact hnonneg 0 b le_rfl hb')
    · have h1 : fsu (-b) < fsu (-a) := hnonneg (-b) (-a) (by linarith) (by linarith)
      rw [fsu_neg, fsu_neg] at h1
      exact (inv_lt_inv₀ (fsu_pos b) (fsu_pos a)).mp h1

theorem ftau_continuous : Continuous ftau := by unfold ftau; fun_prop
theorem fc_continuous : Continuous fc := by
  unfold fc; exact Real.continuous_sqrt.comp (((ftau_continuous.pow 2).add ftau_continuous).add
    continuous_const)
theorem fsu_continuous : Continuous fsu := by
  unfold fsu; exact (ftau_continuous.mul (Real.continuous_sqrt.comp ftau_continuous)).add
    (continuous_id.mul fc_continuous)

theorem fu_strictMono : StrictMono fu := fun a b h =>
  sq_lt_sq' (by linarith [fsu_pos a, fsu_pos b]) (fsu_strictMono h)

theorem fu_continuous : Continuous fu := fsu_continuous.pow 2

theorem fsu_tendsto_atTop : Tendsto fsu atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun σ => σ) ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
  unfold fsu
  have h1 : 0 ≤ ftau σ * Real.sqrt (ftau σ) := mul_nonneg (ftau_pos σ).le (Real.sqrt_nonneg _)
  have h2 : 1 ≤ fc σ := by linarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
  nlinarith

theorem fsu_tendsto_atBot : Tendsto fsu atBot (nhds 0) := by
  have h1 : Tendsto (fun σ => (fsu (-σ))⁻¹) atBot (nhds 0) :=
    (tendsto_inv_atTop_zero.comp fsu_tendsto_atTop).comp tendsto_neg_atBot_atTop
  refine h1.congr fun σ => ?_
  rw [fsu_neg, inv_inv]

theorem fu_surj {u : ℝ} (hu : 0 < u) : ∃ σ : ℝ, fu σ = u := by
  have htop : Tendsto fu atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp fsu_tendsto_atTop
  have hbot : Tendsto fu atBot (nhds 0) := by
    change Tendsto (fun σ => (fsu σ) ^ 2) atBot (nhds 0)
    simpa using fsu_tendsto_atBot.pow 2
  rcases (Filter.tendsto_atTop.mp htop (u + 1)).exists with ⟨b, hb⟩
  rcases (Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hbot (u / 2) (by linarith))) with ⟨a0,
    ha0⟩
  let a := min a0 (b - 1)
  have hab : a ≤ b := le_trans (min_le_right _ _) (by linarith)
  have ha_lt : fu a < u := by
    have hdist := ha0 a (min_le_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (fu_pos a)] at hdist
    linarith
  have hb_gt : u < fu b := by linarith [hb]
  rcases intermediate_value_Icc hab fu_continuous.continuousOn ⟨ha_lt.le, hb_gt.le⟩ with ⟨σ, _, hσ⟩
  exact ⟨σ, hσ⟩

theorem fdr_radicand_pos (σ : ℝ) : 0 < 2 * fc σ - ftau σ - 2 := by
  have h1 : (ftau σ + 2) ^ 2 < (2 * fc σ) ^ 2 := by
    rw [mul_pow, fc_sq]; nlinarith [ftau_ge_one σ]
  nlinarith [fc_pos σ, ftau_ge_one σ]

theorem fdc_radicand_pos (σ : ℝ) : 0 < 2 * fc σ + ftau σ + 2 := by
  linarith [fc_pos σ, ftau_ge_one σ]

theorem fdr_sq (σ : ℝ) : (fdr σ) ^ 2 = 2 * fc σ - ftau σ - 2 :=
  Real.sq_sqrt (fdr_radicand_pos σ).le

theorem fdc_sq (σ : ℝ) : (fdc σ) ^ 2 = 2 * fc σ + ftau σ + 2 :=
  Real.sq_sqrt (fdc_radicand_pos σ).le

theorem fdr_pos (σ : ℝ) : 0 < fdr σ := Real.sqrt_pos.mpr (fdr_radicand_pos σ)
theorem fdc_pos (σ : ℝ) : 0 < fdc σ := Real.sqrt_pos.mpr (fdc_radicand_pos σ)
theorem fdr_neg (σ : ℝ) : fdr (-σ) = fdr σ := by unfold fdr; rw [fc_neg, ftau_neg]
theorem fdc_neg (σ : ℝ) : fdc (-σ) = fdc σ := by unfold fdc; rw [fc_neg, ftau_neg]

theorem fdr_continuous : Continuous fdr := by
  unfold fdr; exact Real.continuous_sqrt.comp (((continuous_const.mul fc_continuous).sub
    ftau_continuous).sub continuous_const)

theorem fdc_continuous : Continuous fdc := by
  unfold fdc; exact Real.continuous_sqrt.comp (((continuous_const.mul fc_continuous).add
    ftau_continuous).add continuous_const)

theorem fdr_mul_fdc (σ : ℝ) : fdr σ * fdc σ = Real.sqrt 3 * ftau σ := by
  have hsq : (fdr σ * fdc σ) ^ 2 = (Real.sqrt 3 * ftau σ) ^ 2 := by
    rw [mul_pow, mul_pow, fdr_sq, fdc_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hc := fc_sq σ; nlinarith
  have h1 : 0 < fdr σ * fdc σ := mul_pos (fdr_pos σ) (fdc_pos σ)
  have h2 : 0 < Real.sqrt 3 * ftau σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ftau_pos σ)
  nlinarith

theorem fdr_gt_abs (σ : ℝ) : |σ| < fdr σ := by
  have h1 : |σ| ^ 2 < (fdr σ) ^ 2 := by
    rw [sq_abs, fdr_sq]
    have hc := fc_gt_tau_add_half σ
    have ht : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    linarith
  nlinarith [fdr_pos σ, abs_nonneg σ]

theorem fdr_lt_sqrt_tau (σ : ℝ) : fdr σ < Real.sqrt (ftau σ) := by
  have h1 : (fdr σ) ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by
    rw [fdr_sq, Real.sq_sqrt (ftau_pos σ).le]
    linarith [fc_lt_tau_add_one σ]
  nlinarith [fdr_pos σ, Real.sqrt_pos.mpr (ftau_pos σ)]

theorem fdc_gt_sqrt_three_tau_add (σ : ℝ) : Real.sqrt (3 * ftau σ + 3) < fdc σ := by
  have h1 : (Real.sqrt (3 * ftau σ + 3)) ^ 2 < (fdc σ) ^ 2 := by
    rw [Real.sq_sqrt (by linarith [ftau_ge_one σ]), fdc_sq]
    linarith [fc_gt_tau_add_half σ]
  nlinarith [fdc_pos σ, Real.sqrt_nonneg (3 * ftau σ + 3)]

/-- Exact factorization of the quartic discriminant `Δ(z, s)` into its four Ferrari linear factors.
-/
theorem Delta_eq_prod_inv (σ : ℝ) (z : ℂ) :
    (1 - 4 * z + 6 * (fs σ : ℂ) * z ^ 2 - 4 * (fs σ : ℂ) ^ 2 * z ^ 3 + (fs σ : ℂ) ^ 2 * z ^ 4) =
    (1 - z * fzcInv σ) * (1 - z * starRingEnd ℂ (fzcInv σ)) *
    (1 - z * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ)) *
    (1 - z * ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ)) := by
  have hre_im : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [fzcInv]
  have hconj : starRingEnd ℂ (fzcInv σ) =
      ((1 - fsu σ * σ : ℝ) : ℂ) + ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [fzcInv]
  have hquad1 : (1 - z * fzcInv σ) * (1 - z * starRingEnd ℂ (fzcInv σ)) =
      1 - 2 * ((1 - fsu σ * σ : ℝ) : ℂ) * z +
        (((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 : ℝ) : ℂ) * z ^ 2 := by
    rw [hconj, hre_im]; push_cast
    linear_combination -z ^ 2 * ((fsu σ : ℂ) * (fdc σ : ℂ)) ^ 2 * Complex.I_sq
  have hquad2 : (1 - z * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ)) *
      (1 - z * ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ)) =
      1 - 2 * ((1 + fsu σ * σ : ℝ) : ℂ) * z +
        (((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2 : ℝ) : ℂ) * z ^ 2 := by
    push_cast; ring
  rw [mul_assoc _ (1 - z * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ)), hquad1, hquad2]
  have hs : fs σ = 1 + (fsu σ) ^ 2 := rfl
  have hsu_eq := fsu_sq_sub_one σ
  have hc := fc_sq σ
  have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
  have hsum_dc : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 =
      1 - 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * fc σ + 2 * ftau σ + 1) := by
    have h1 := fdc_sq σ; nlinarith
  have hsum_dr : (1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2 =
      1 + 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * ftau σ - 2 * fc σ + 1) := by
    have h1 := fdr_sq σ; nlinarith
  have hcoeff2 :
      ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) +
      ((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2) +
      4 * (1 - fsu σ * σ) * (1 + fsu σ * σ) = 6 * (1 + (fsu σ) ^ 2) := by
    rw [hsum_dc, hsum_dr]; nlinarith
  have hcoeff3 :
      2 * (1 + fsu σ * σ) * ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) +
      2 * (1 - fsu σ * σ) * ((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2) =
      4 * (1 + (fsu σ) ^ 2) ^ 2 := by
    rw [hsum_dc, hsum_dr]
    linear_combination -4 * (fsu σ) ^ 2 * hsu_eq - 8 * (fsu σ) ^ 2 * h2
  have hcoeff4 :
      ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) *
      ((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2) = (1 + (fsu σ) ^ 2) ^ 2 := by
    rw [hsum_dc, hsum_dr]
    linear_combination -4 * (fsu σ) ^ 4 * hc - 4 * (fsu σ) ^ 2 * h2 - 4 * (fsu σ) ^ 2 * hsu_eq
  have h2C : ((((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 : ℝ) : ℂ) +
      (((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2 : ℝ) : ℂ) +
      4 * ((1 - fsu σ * σ : ℝ) : ℂ) * ((1 + fsu σ * σ : ℝ) : ℂ)) = 6 * (fs σ : ℂ) := by
    rw [hs]; exact_mod_cast hcoeff2
  have h3C : (2 * ((1 + fsu σ * σ : ℝ) : ℂ) * (((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 : ℝ) : ℂ)
    +
      2 * ((1 - fsu σ * σ : ℝ) : ℂ) * (((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2 : ℝ) : ℂ)) =
      4 * (fs σ : ℂ) ^ 2 := by
    rw [hs]; exact_mod_cast hcoeff3
  have h4C : ((((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 : ℝ) : ℂ) *
      (((1 + fsu σ * σ) ^ 2 - (fsu σ * fdr σ) ^ 2 : ℝ) : ℂ)) = (fs σ : ℂ) ^ 2 := by
    rw [hs]; exact_mod_cast hcoeff4
  have h1C : ((1 - fsu σ * σ : ℝ) : ℂ) + ((1 + fsu σ * σ : ℝ) : ℂ) = 2 := by
    push_cast; ring
  linear_combination 2 * z * h1C - z ^ 2 * h2C + z ^ 3 * h3C - z ^ 4 * h4C

theorem one_add_fsu_mul_sig_pos (σ : ℝ) : 0 < 1 + fsu σ * σ := by
  by_cases hσ : 0 ≤ σ
  · linarith [mul_nonneg (fsu_pos σ).le hσ]
  · have hinv : fsu σ = (ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ)⁻¹ := by
      rw [← inv_inv (fsu σ), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
    have hden : 0 < ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
      nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ), fc_pos σ]
    have hlt : (-σ) < ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
      have hc1 : 1 < fc σ := by linarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
      nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ)]
    have hprod : fsu σ * (-σ) < 1 := by
      rw [hinv, inv_mul_eq_div, div_lt_one hden]; exact hlt
    linarith

theorem fr2_inv_pos (σ : ℝ) : 0 < 1 + fsu σ * (σ - fdr σ) := by
  have h1 : ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) *
      ((1 + fsu σ * (σ + fdr σ)) * (1 + fsu σ * (σ - fdr σ))) = (fs σ) ^ 2 := by
    have hc := fc_sq σ; have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hdc := fdc_sq σ; have hdr := fdr_sq σ; have hsu_eq := fsu_sq_sub_one σ
    unfold fs fu
    have hA : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 =
        1 - 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * fc σ + 2 * ftau σ + 1) := by nlinarith
    have hB : (1 + fsu σ * (σ + fdr σ)) * (1 + fsu σ * (σ - fdr σ)) =
        1 + 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * ftau σ - 2 * fc σ + 1) := by nlinarith
    rw [hA, hB]
    linear_combination -4 * (fsu σ) ^ 4 * hc - 4 * (fsu σ) ^ 2 * h2 - 4 * (fsu σ) ^ 2 * hsu_eq
  have hzc_pos : 0 < (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 := by
    have : 0 < (fsu σ * fdc σ) ^ 2 := sq_pos_of_pos (mul_pos (fsu_pos σ) (fdc_pos σ))
    linarith [sq_nonneg (1 - fsu σ * σ)]
  have hmul_pos : 0 < (1 + fsu σ * (σ + fdr σ)) * (1 + fsu σ * (σ - fdr σ)) := by
    nlinarith [sq_pos_of_pos (fs_pos σ)]
  have hsum_pos : 0 < (1 + fsu σ * (σ + fdr σ)) + (1 + fsu σ * (σ - fdr σ)) := by
    linarith [one_add_fsu_mul_sig_pos σ]
  nlinarith

theorem fr1_inv_gt_fr2_inv (σ : ℝ) :
    1 + fsu σ * (σ - fdr σ) < 1 + fsu σ * (σ + fdr σ) := by
  nlinarith [fsu_pos σ, fdr_pos σ]

theorem fr1_inv_pos (σ : ℝ) : 0 < 1 + fsu σ * (σ + fdr σ) :=
  lt_trans (fr2_inv_pos σ) (fr1_inv_gt_fr2_inv σ)

theorem fr1_inv_lt_fs (σ : ℝ) : 1 + fsu σ * (σ + fdr σ) < fs σ := by
  have hquad : 0 < (fsu σ - σ) ^ 2 - (fdr σ) ^ 2 := by
    have hprod : ((fsu σ - σ) ^ 2 - (fdr σ) ^ 2) * ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) =
        (fs σ) ^ 2 := by
      have hdr := fdr_sq σ; have hdc := fdc_sq σ; have hc := fc_sq σ
      have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hsu_eq := fsu_sq_sub_one σ
      unfold fs fu
      have hA : (fsu σ - σ) ^ 2 - (fdr σ) ^ 2 = (fsu σ) ^ 2 - 2 * σ * fsu σ + 2 * ftau σ - 2 * fc σ
        + 1 := by
        nlinarith
      have hB : (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 = (fsu σ) ^ 2 + 2 * σ * fsu σ + 2 * ftau σ + 2 * fc σ
        + 1 := by
        nlinarith
      rw [hA, hB]
      linear_combination -4 * hc - 4 * (fsu σ) ^ 2 * h2 + 4 * hsu_eq
    have hpos2 : 0 < (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 := by
      nlinarith [sq_nonneg (fsu σ + σ), sq_pos_of_pos (fdc_pos σ)]
    nlinarith [sq_pos_of_pos (fs_pos σ)]
  have hgt_lo : σ - fdr σ < fsu σ := by
    by_cases hσ : 0 ≤ σ
    · have hc1 : 1 < fc σ := by linarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
      have h1 : σ < fsu σ := by unfold fsu; nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ)]
      linarith [fdr_pos σ]
    · linarith [fsu_pos σ, fdr_pos σ]
  have hgt_hi : σ + fdr σ < fsu σ := by
    have : 0 < (fsu σ - (σ + fdr σ)) * (fsu σ - (σ - fdr σ)) := by linarith [hquad]
    nlinarith
  unfold fs fu; nlinarith [fsu_pos σ]

theorem fr1_pos (σ : ℝ) : 0 < fr1 σ := inv_pos.mpr (fr1_inv_pos σ)
theorem fr2_pos (σ : ℝ) : 0 < fr2 σ := inv_pos.mpr (fr2_inv_pos σ)
theorem inv_fs_lt_fr1 (σ : ℝ) : (fs σ)⁻¹ < fr1 σ := inv_strictAnti₀ (fr1_inv_pos σ) (fr1_inv_lt_fs
  σ)
theorem fr1_lt_fr2 (σ : ℝ) : fr1 σ < fr2 σ := inv_strictAnti₀ (fr2_inv_pos σ) (fr1_inv_gt_fr2_inv σ)

theorem fzcInv_ne_zero (σ : ℝ) : fzcInv σ ≠ 0 := by
  intro h; have him := congrArg Complex.im h
  simp only [fzcInv, zero_im, neg_eq_zero, mul_eq_zero] at him
  rcases him with h1 | h2
  · exact (fsu_pos σ).ne' h1
  · exact (fdc_pos σ).ne' h2

theorem fzc_ne_zero (σ : ℝ) : fzc σ ≠ 0 := inv_ne_zero (fzcInv_ne_zero σ)
theorem fR_pos (σ : ℝ) : 0 < fR σ := norm_pos_iff.mpr (fzc_ne_zero σ)

theorem fR_inv_sq (σ : ℝ) : (fR σ)⁻¹ ^ 2 = (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 := by
  unfold fR fzc; rw [norm_inv, inv_inv, Complex.sq_norm, Complex.normSq_apply]; simp [fzcInv]; ring

theorem fR_lt_fr1 (σ : ℝ) : fR σ < fr1 σ := by
  suffices h : (1 + fsu σ * (σ + fdr σ)) ^ 2 < (fR σ)⁻¹ ^ 2 by
    have h1 : 1 + fsu σ * (σ + fdr σ) < (fR σ)⁻¹ := by
      nlinarith [fr1_inv_pos σ, inv_pos.mpr (fR_pos σ)]
    have := inv_strictAnti₀ (fr1_inv_pos σ) h1; rwa [inv_inv] at this
  rw [fR_inv_sq]
  have hdiff : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 - (1 + fsu σ * (σ + fdr σ)) ^ 2 =
      2 * fsu σ * (fsu σ * (ftau σ + 2 - σ * fdr σ) - (2 * σ + fdr σ)) := by
    have hdc := fdc_sq σ; have hdr := fdr_sq σ; have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    nlinarith
  suffices hfac : 0 < fsu σ * (ftau σ + 2 - σ * fdr σ) - (2 * σ + fdr σ) by
    nlinarith [fsu_pos σ, hdiff]
  have hdr_lt := fdr_lt_sqrt_tau σ
  have hst_pos : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr (ftau_pos σ)
  have hst_sq : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt (ftau_pos σ).le
  have hσ_lt_st : |σ| < Real.sqrt (ftau σ) := by
    have : |σ| ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [sq_abs, hst_sq]; unfold ftau; linarith
    nlinarith [abs_nonneg σ]
  have hcore : 2 < ftau σ + 2 - σ * fdr σ := by
    have : σ * fdr σ ≤ |σ| * fdr σ := mul_le_mul_of_nonneg_right (le_abs_self σ) (fdr_pos σ).le
    have : |σ| * fdr σ < Real.sqrt (ftau σ) * Real.sqrt (ftau σ) :=
      mul_lt_mul'' hσ_lt_st hdr_lt (abs_nonneg σ) (fdr_pos σ).le
    nlinarith
  by_cases hσ : 0 ≤ σ
  · have hsu_lb : Real.sqrt (ftau σ) + (3 / 2 : ℝ) * σ ≤ fsu σ := by
      unfold fsu
      have h1 : Real.sqrt (ftau σ) ≤ ftau σ * Real.sqrt (ftau σ) := by nlinarith [ftau_ge_one σ]
      have h2 : (3 / 2 : ℝ) * σ ≤ σ * fc σ := by nlinarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
      linarith
    nlinarith
  · by_cases hσ2 : σ ≤ -(1 / 2 : ℝ)
    · have hneg : 2 * σ + fdr σ < 0 := by
        have h1 : (fdr σ) ^ 2 < (2 * (-σ)) ^ 2 := by
          rw [fdr_sq]
          have hc_ub : 2 * fc σ < 5 * σ ^ 2 + 3 := by
            have hsq : (2 * fc σ) ^ 2 < (5 * σ ^ 2 + 3) ^ 2 := by
              rw [mul_pow, fc_sq]; unfold ftau; nlinarith [sq_nonneg (σ ^ 2)]
            nlinarith [fc_pos σ]
          unfold ftau at hc_ub ⊢; linarith
        nlinarith [fdr_pos σ]
      nlinarith [fsu_pos σ]
    · have htau_ub : ftau σ ≤ 5 / 4 := by unfold ftau; nlinarith
      have hst_ub : Real.sqrt (ftau σ) ≤ 6 / 5 := by
        have : (Real.sqrt (ftau σ)) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by rw [hst_sq]; linarith
        nlinarith
      have hdr_lt1 : fdr σ < 1 := by
        have hsq : (fdr σ) ^ 2 < 1 := by
          rw [fdr_sq]
          have hc_ub : 2 * fc σ < ftau σ + 3 := by
            have : (2 * fc σ) ^ 2 < (ftau σ + 3) ^ 2 := by
              rw [mul_pow, fc_sq]; nlinarith [ftau_ge_one σ]
            nlinarith [fc_pos σ, ftau_ge_one σ]
          linarith
        nlinarith [fdr_pos σ]
      have hden_ub : ftau σ * Real.sqrt (ftau σ) - σ * fc σ < 3 := by
        have hc_ub : fc σ < 9 / 4 := by linarith [fc_lt_tau_add_one σ]
        nlinarith [fc_pos σ, ftau_pos σ]
      have hinv := fsu_mul_conj σ
      have hden_pos : 0 < ftau σ * Real.sqrt (ftau σ) - σ * fc σ := by nlinarith [fsu_pos σ]
      have hsu_lb : 1 / 3 < fsu σ := by nlinarith
      have hcore3 : 3 ≤ ftau σ + 2 - σ * fdr σ := by nlinarith [ftau_ge_one σ, fdr_pos σ]
      nlinarith

theorem fzc_im_pos (σ : ℝ) : 0 < (fzc σ).im := by
  unfold fzc; rw [Complex.inv_im]
  have hpos : 0 < Complex.normSq (fzcInv σ) := Complex.normSq_pos.mpr (fzcInv_ne_zero σ)
  have him : (fzcInv σ).im = -(fsu σ * fdc σ) := rfl
  rw [him, neg_neg]; exact div_pos (mul_pos (fsu_pos σ) (fdc_pos σ)) hpos

theorem fzc_re_eq (σ : ℝ) : (fzc σ).re = (1 - fsu σ * σ) * (fR σ) ^ 2 := by
  have h1 : Complex.normSq (fzcInv σ) = (fR σ)⁻¹ ^ 2 := by
    rw [fR_inv_sq, Complex.normSq_apply]; simp [fzcInv]; ring
  unfold fzc; rw [Complex.inv_re, h1]
  have hre : (fzcInv σ).re = 1 - fsu σ * σ := rfl
  rw [hre, inv_pow, div_inv_eq_mul]

theorem fzc_im_eq (σ : ℝ) : (fzc σ).im = fsu σ * fdc σ * (fR σ) ^ 2 := by
  have h1 : Complex.normSq (fzcInv σ) = (fR σ)⁻¹ ^ 2 := by
    rw [fR_inv_sq, Complex.normSq_apply]; simp [fzcInv]; ring
  unfold fzc; rw [Complex.inv_im, h1]
  have him : (fzcInv σ).im = -(fsu σ * fdc σ) := rfl
  rw [him, neg_neg, inv_pow, div_inv_eq_mul]

theorem cos_fth (σ : ℝ) : Real.cos (fth σ) = (1 - fsu σ * σ) * fR σ := by
  unfold fth fR; rw [Complex.cos_arg (fzc_ne_zero σ), fzc_re_eq]
  have hR : fR σ ≠ 0 := (fR_pos σ).ne'; unfold fR at hR ⊢; field_simp

theorem sin_fth (σ : ℝ) : Real.sin (fth σ) = fsu σ * fdc σ * fR σ := by
  unfold fth fR; rw [Complex.sin_arg, fzc_im_eq]
  have hR : fR σ ≠ 0 := (fR_pos σ).ne'; unfold fR at hR ⊢; field_simp

theorem sin_fth_pos (σ : ℝ) : 0 < Real.sin (fth σ) := by
  rw [sin_fth]; exact mul_pos (mul_pos (fsu_pos σ) (fdc_pos σ)) (fR_pos σ)

theorem fzc_polar (σ : ℝ) : fzc σ = (fR σ : ℂ) * Complex.exp ((fth σ : ℂ) * Complex.I) := by
  simp [fR, fth]

theorem fth_mem_Ioo (σ : ℝ) : 0 < fth σ ∧ fth σ < 2 * Real.pi / 3 := by
  have h0_le : 0 ≤ fth σ := Complex.arg_nonneg_iff.mpr (fzc_im_pos σ).le
  have h0_ne : fth σ ≠ 0 := by
    intro h; have hs := sin_fth_pos σ; rw [h, Real.sin_zero] at hs; exact lt_irrefl 0 hs
  have h0 : 0 < fth σ := lt_of_le_of_ne h0_le (Ne.symm h0_ne)
  have hpi : fth σ < Real.pi := by
    rcases lt_or_eq_of_le (Complex.arg_le_pi (fzc σ)) with h | h
    · exact h
    · exfalso; have hs := sin_fth_pos σ; change fth σ = Real.pi at h
      rw [h, Real.sin_pi] at hs; exact lt_irrefl 0 hs
  refine ⟨h0, ?_⟩
  have hcos : -(1 / 2 : ℝ) < Real.cos (fth σ) := by
    rw [cos_fth]
    by_cases h1 : 0 ≤ 1 - fsu σ * σ
    · linarith [mul_nonneg h1 (fR_pos σ).le]
    · have h2 : 0 < fsu σ * σ - 1 := by linarith
      have hsq : 4 * (fsu σ * σ - 1) ^ 2 < (fR σ)⁻¹ ^ 2 := by
        rw [fR_inv_sq]
        have hdc : 3 * σ ^ 2 < (fdc σ) ^ 2 := by
          rw [fdc_sq]; have h := fc_gt_tau_add_half σ; unfold ftau at h ⊢; nlinarith
        have h3 : 3 * (fsu σ * σ - 1) ^ 2 < 3 * (fsu σ * σ) ^ 2 := by nlinarith
        have h4 : 3 * (fsu σ * σ) ^ 2 < (fsu σ * fdc σ) ^ 2 := by
          rw [mul_pow, mul_pow]; nlinarith [sq_pos_of_pos (fsu_pos σ)]
        linarith
      have hR : 0 < fR σ := fR_pos σ
      have h3 : 2 * (fsu σ * σ - 1) < (fR σ)⁻¹ := by nlinarith [inv_pos.mpr hR]
      have h4 : 2 * (fsu σ * σ - 1) * fR σ < (fR σ)⁻¹ * fR σ := mul_lt_mul_of_pos_right h3 hR
      rw [inv_mul_cancel₀ hR.ne'] at h4; linarith
  by_contra hge; push Not at hge
  have hcos_le : Real.cos (fth σ) ≤ Real.cos (2 * Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨h0.le, hpi.le⟩ hge
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-! ### 2. Continuity, Derivative-Free Strict Monotonicity & Limits of `θ(σ)` -/

theorem fzcInv_continuous : Continuous fzcInv := by
  have h : fzcInv = fun σ => ((1 - fsu σ * σ : ℝ) : ℂ) + ((-(fsu σ * fdc σ) : ℝ) : ℂ) * Complex.I :=
    by
    funext σ; apply Complex.ext <;> simp [fzcInv]
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_const.sub (fsu_continuous.mul
    continuous_id))).add
    ((Complex.continuous_ofReal.comp ((fsu_continuous.mul fdc_continuous).neg)).mul
      continuous_const)

theorem fzc_continuous : Continuous fzc :=
  fzcInv_continuous.inv₀ fzcInv_ne_zero

theorem fR_continuous : Continuous fR :=
  continuous_norm.comp fzc_continuous

theorem fth_continuous : Continuous fth := by
  rw [continuous_iff_continuousAt]
  intro σ
  have hslit : fzc σ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (fzc_im_pos σ).ne')
  exact (Complex.continuousAt_arg hslit).comp fzc_continuous.continuousAt

theorem ftau_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ftau a < ftau b := by
  unfold ftau; nlinarith

theorem fc_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : fc a < fc b := by
  have ht := ftau_strictMono_nonneg ha hab
  unfold fc; exact Real.sqrt_lt_sqrt (by nlinarith [ftau_ge_one a]) (by nlinarith [ftau_ge_one a])

theorem fdr_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : fdr a < fdr b := by
  have ht := ftau_strictMono_nonneg ha hab
  have hca := fc_lt_tau_add_one a; have hcb := fc_lt_tau_add_one b
  have hcsq : (fc b) ^ 2 - (fc a) ^ 2 = (ftau b - ftau a) * (ftau b + ftau a + 1) := by
    rw [fc_sq, fc_sq]; ring
  have hdiff : 0 < 2 * (fc b - fc a) - (ftau b - ftau a) := by
    have hsum_pos : 0 < fc b + fc a := add_pos (fc_pos b) (fc_pos a)
    have hmul : (2 * (fc b - fc a) - (ftau b - ftau a)) * (fc b + fc a) =
        (ftau b - ftau a) * (2 * (ftau b + ftau a + 1) - (fc b + fc a)) := by
      have : (fc b - fc a) * (fc b + fc a) = (fc b) ^ 2 - (fc a) ^ 2 := by ring
      linear_combination 2 * this + 2 * hcsq
    have hpos2 : 0 < 2 * (ftau b + ftau a + 1) - (fc b + fc a) := by
      linarith [ftau_ge_one a, ftau_ge_one b]
    nlinarith
  unfold fdr
  exact Real.sqrt_lt_sqrt (fdr_radicand_pos a).le (by linarith)

theorem fdc_strictMono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : fdc a < fdc b := by
  have ht := ftau_strictMono_nonneg ha hab
  have hc := fc_strictMono_nonneg ha hab
  unfold fdc
  exact Real.sqrt_lt_sqrt (fdc_radicand_pos a).le (by linarith)

theorem fc_div_ftau_strictAnti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    fc b / ftau b < fc a / ftau a := by
  have ht := ftau_strictMono_nonneg ha hab
  have hta := ftau_pos a; have htb := ftau_pos b
  have h1 : (fc b / ftau b) ^ 2 < (fc a / ftau a) ^ 2 := by
    rw [div_pow, div_pow, fc_sq, fc_sq, div_lt_div_iff₀ (sq_pos_of_pos htb) (sq_pos_of_pos hta)]
    have hdiff : ((ftau a) ^ 2 + ftau a + 1) * (ftau b) ^ 2 -
        ((ftau b) ^ 2 + ftau b + 1) * (ftau a) ^ 2 =
        (ftau b - ftau a) * (ftau a * ftau b + ftau a + ftau b) := by ring
    nlinarith [mul_pos hta htb]
  nlinarith [div_pos (fc_pos a) hta, div_pos (fc_pos b) htb]

theorem fdc_sq_div_ftau_strictAnti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (fdc b) ^ 2 / ftau b < (fdc a) ^ 2 / ftau a := by
  have ht := ftau_strictMono_nonneg ha hab
  have hta := ftau_pos a; have htb := ftau_pos b
  have hfc := fc_div_ftau_strictAnti_nonneg ha hab
  have hA : (fdc a) ^ 2 / ftau a = 2 * (fc a / ftau a) + 1 + 2 / ftau a := by
    rw [fdc_sq]; field_simp
  have hB : (fdc b) ^ 2 / ftau b = 2 * (fc b / ftau b) + 1 + 2 / ftau b := by
    rw [fdc_sq]; field_simp
  have hinv : 2 / ftau b < 2 / ftau a := by
    rw [div_lt_div_iff₀ htb hta]; linarith
  linarith

theorem cot_fth_eq (σ : ℝ) :
    Real.cos (fth σ) / Real.sin (fth σ) = (fsu σ)⁻¹ / fdc σ - σ / fdc σ := by
  rw [cos_fth, sin_fth]
  have hR := (fR_pos σ).ne'; have hsu := (fsu_pos σ).ne'; have hdc := (fdc_pos σ).ne'
  field_simp

theorem inv_fsu_div_fdc_strictAnti : StrictAnti (fun σ : ℝ => (fsu σ)⁻¹ / fdc σ) := by
  have hpos_anti : ∀ a b : ℝ, 0 ≤ a → a < b → (fsu b)⁻¹ / fdc b < (fsu a)⁻¹ / fdc a := by
    intro a b ha hab
    have hsu : (fsu b)⁻¹ < (fsu a)⁻¹ := inv_strictAnti₀ (fsu_pos a) (fsu_strictMono hab)
    have hdc : fdc a < fdc b := fdc_strictMono_nonneg ha hab
    rw [div_lt_div_iff₀ (fdc_pos b) (fdc_pos a)]
    nlinarith [inv_pos.mpr (fsu_pos a), inv_pos.mpr (fsu_pos b), fdc_pos a, fdc_pos b]
  have hneg_mono : ∀ x y : ℝ, 0 ≤ x → x < y → fsu x / fdc x < fsu y / fdc y := by
    intro x y hx hxy
    have ht : ftau x < ftau y := ftau_strictMono_nonneg hx hxy
    have htx := ftau_pos x; have hty := ftau_pos y
    have hq := fdc_sq_div_ftau_strictAnti_nonneg hx hxy
    have h1 : ftau x * Real.sqrt (ftau x) / fdc x < ftau y * Real.sqrt (ftau y) / fdc y := by
      have hsq : (ftau x * Real.sqrt (ftau x) / fdc x) ^ 2 <
          (ftau y * Real.sqrt (ftau y) / fdc y) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt htx.le, Real.sq_sqrt hty.le]
        have hEqX : (ftau x) ^ 2 * ftau x / (fdc x) ^ 2 = (ftau x) ^ 2 / ((fdc x) ^ 2 / ftau x) :=
          by
          field_simp
        have hEqY : (ftau y) ^ 2 * ftau y / (fdc y) ^ 2 = (ftau y) ^ 2 / ((fdc y) ^ 2 / ftau y) :=
          by
          field_simp
        rw [hEqX, hEqY, div_lt_div_iff₀ (div_pos (sq_pos_of_pos (fdc_pos x)) htx)
          (div_pos (sq_pos_of_pos (fdc_pos y)) hty)]
        have hsqt : (ftau x) ^ 2 < (ftau y) ^ 2 := by nlinarith
        nlinarith [div_pos (sq_pos_of_pos (fdc_pos y)) hty]
      have hpx : 0 < ftau x * Real.sqrt (ftau x) / fdc x :=
        div_pos (mul_pos htx (Real.sqrt_pos.mpr htx)) (fdc_pos x)
      have hpy : 0 < ftau y * Real.sqrt (ftau y) / fdc y :=
        div_pos (mul_pos hty (Real.sqrt_pos.mpr hty)) (fdc_pos y)
      nlinarith
    have h2 : x * fc x / fdc x < y * fc y / fdc y := by
      have hsq : (x * fc x / fdc x) ^ 2 < (y * fc y / fdc y) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, fc_sq, fc_sq]
        have hEqX : x ^ 2 * ((ftau x) ^ 2 + ftau x + 1) / (fdc x) ^ 2 =
            x ^ 2 * (ftau x + 1 + (ftau x)⁻¹) / ((fdc x) ^ 2 / ftau x) := by field_simp
        have hEqY : y ^ 2 * ((ftau y) ^ 2 + ftau y + 1) / (fdc y) ^ 2 =
            y ^ 2 * (ftau y + 1 + (ftau y)⁻¹) / ((fdc y) ^ 2 / ftau y) := by field_simp
        rw [hEqX, hEqY, div_lt_div_iff₀ (div_pos (sq_pos_of_pos (fdc_pos x)) htx)
          (div_pos (sq_pos_of_pos (fdc_pos y)) hty)]
        have hinc : ftau x + 1 + (ftau x)⁻¹ < ftau y + 1 + (ftau y)⁻¹ := by
          have : (ftau y + 1 + (ftau y)⁻¹) - (ftau x + 1 + (ftau x)⁻¹) =
              (ftau y - ftau x) * (1 - (ftau x * ftau y)⁻¹) := by field_simp; ring
          have hprod : 1 < ftau x * ftau y := by nlinarith [ftau_ge_one x, ftau_ge_one y]
          have hinv1 : (ftau x * ftau y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hprod
          nlinarith
        have hx2 : x ^ 2 < y ^ 2 := by nlinarith
        have hnum : x ^ 2 * (ftau x + 1 + (ftau x)⁻¹) < y ^ 2 * (ftau y + 1 + (ftau y)⁻¹) := by
          nlinarith [sq_nonneg x, inv_pos.mpr htx]
        exact mul_lt_mul'' hnum hq
          (mul_nonneg (sq_nonneg x) (by linarith [inv_pos.mpr htx]))
          (div_pos (sq_pos_of_pos (fdc_pos y)) hty).le
      have hpx : 0 ≤ x * fc x / fdc x := div_nonneg (mul_nonneg hx (fc_pos x).le) (fdc_pos x).le
      have hpy : 0 < y * fc y / fdc y := div_pos (mul_pos (by linarith) (fc_pos y)) (fdc_pos y)
      nlinarith
    unfold fsu; linarith [add_div (ftau x * Real.sqrt (ftau x)) (x * fc x) (fdc x),
      add_div (ftau y * Real.sqrt (ftau y)) (y * fc y) (fdc y)]
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact hpos_anti a b ha hab
  · by_cases hb : 0 ≤ b
    · have h1 : fsu 0 / fdc 0 < fsu (-a) / fdc (-a) := hneg_mono 0 (-a) le_rfl (by linarith)
      rw [fsu_neg, fdc_neg, fsu_zero, ← inv_one, ← fsu_zero] at h1
      rcases eq_or_lt_of_le hb with rfl | hb'
      · exact h1
      · exact lt_trans (hpos_anti 0 b le_rfl hb') h1
    · have h1 := hneg_mono (-b) (-a) (by linarith) (by linarith)
      rwa [fsu_neg, fsu_neg, fdc_neg, fdc_neg] at h1

theorem sig_div_fdc_strictMono : StrictMono (fun σ : ℝ => σ / fdc σ) := by
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → a < b → a / fdc a < b / fdc b := by
    intro a b ha hab
    have ht := ftau_strictMono_nonneg ha hab
    have hta := ftau_pos a; have htb := ftau_pos b
    have hq := fdc_sq_div_ftau_strictAnti_nonneg ha hab
    have hsq : (a / fdc a) ^ 2 < (b / fdc b) ^ 2 := by
      rw [div_pow, div_pow]
      have hA : a ^ 2 / (fdc a) ^ 2 = (1 - (ftau a)⁻¹) / ((fdc a) ^ 2 / ftau a) := by
        have : a ^ 2 = ftau a - 1 := by unfold ftau; ring
        rw [this]; field_simp
      have hB : b ^ 2 / (fdc b) ^ 2 = (1 - (ftau b)⁻¹) / ((fdc b) ^ 2 / ftau b) := by
        have : b ^ 2 = ftau b - 1 := by unfold ftau; ring
        rw [this]; field_simp
      rw [hA, hB, div_lt_div_iff₀ (div_pos (sq_pos_of_pos (fdc_pos a)) hta)
        (div_pos (sq_pos_of_pos (fdc_pos b)) htb)]
      have hinv : (ftau b)⁻¹ < (ftau a)⁻¹ := inv_strictAnti₀ hta ht
      have h1a : 0 ≤ 1 - (ftau a)⁻¹ := by
        have : (ftau a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ftau_ge_one a); linarith
      nlinarith [div_pos (sq_pos_of_pos (fdc_pos b)) htb]
    have ha0 : 0 ≤ a / fdc a := div_nonneg ha (fdc_pos a).le
    have hb0 : 0 < b / fdc b := div_pos (by linarith) (fdc_pos b)
    nlinarith
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact hnonneg a b ha hab
  · by_cases hb : 0 ≤ b
    · have h1 : a / fdc a < 0 := div_neg_of_neg_of_pos (by linarith) (fdc_pos a)
      have h2 : 0 ≤ b / fdc b := div_nonneg hb (fdc_pos b).le
      linarith
    · have h1 := hnonneg (-b) (-a) (by linarith) (by linarith)
      rw [fdc_neg, fdc_neg, neg_div, neg_div] at h1; linarith

theorem fth_strictMono : StrictMono fth := by
  intro a b hab
  have hcot : Real.cos (fth b) / Real.sin (fth b) < Real.cos (fth a) / Real.sin (fth a) := by
    rw [cot_fth_eq, cot_fth_eq]
    linarith [inv_fsu_div_fdc_strictAnti hab, sig_div_fdc_strictMono hab]
  have hsa := sin_fth_pos a; have hsb := sin_fth_pos b
  have hsin_diff : 0 < Real.sin (fth b - fth a) := by
    rw [Real.sin_sub]
    rw [div_lt_div_iff₀ hsb hsa] at hcot
    linarith
  have hma := fth_mem_Ioo a; have hmb := fth_mem_Ioo b
  by_contra hle; push Not at hle
  have hrange : Real.sin (fth b - fth a) ≤ 0 := by
    rw [← neg_neg (fth b - fth a), Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

theorem fth_eq_arccos_cos (σ : ℝ) : fth σ = Real.arccos (Real.cos (fth σ)) := by
  have hm := fth_mem_Ioo σ
  exact (Real.arccos_cos hm.1.le (by linarith [Real.pi_pos])).symm

theorem fth_tendsto_atBot : Tendsto fth atBot (nhds 0) := by
  have hcos_lim : Tendsto (fun σ => Real.cos (fth σ)) atBot (nhds 1) := by
    have hsu_sig : Tendsto (fun σ => fsu σ * σ) atBot (nhds 0) := by
      refine squeeze_zero_norm' (a := fun σ => (1 + σ ^ 2)⁻¹) ?_ ?_
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with σ hσ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (fsu_pos σ), abs_of_neg (by linarith : σ < 0)]
        have hden : 0 < ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
          nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ), fc_pos σ]
        have hinv : fsu σ = (ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ)⁻¹ := by
          rw [← inv_inv (fsu σ), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
        have hge : ftau σ * (-σ) ≤ ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
          have hc1 : ftau σ ≤ fc σ := by linarith [fc_gt_tau_add_half σ]
          nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ)]
        rw [hinv, inv_mul_eq_div, div_le_iff₀ hden, ← div_eq_inv_mul]
        change -σ ≤ (ftau σ * Real.sqrt (ftau σ) + -σ * fc σ) / ftau σ
        rw [le_div_iff₀ (ftau_pos σ)]; linarith
      · have hsq : Tendsto (fun σ : ℝ => 1 + σ ^ 2) atBot atTop := by
          refine tendsto_atTop_mono (fun σ => show -σ ≤ 1 + σ ^ 2 by nlinarith) ?_
          exact tendsto_neg_atBot_atTop
        exact tendsto_inv_atTop_zero.comp hsq
    have hsu_dc : Tendsto (fun σ => fsu σ * fdc σ) atBot (nhds 0) := by
      refine squeeze_zero_norm' (a := fun σ => 3 * (1 + σ ^ 2)⁻¹) ?_ ?_
      · filter_upwards [eventually_le_atBot (-1 : ℝ)] with σ hσ
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (fsu_pos σ) (fdc_pos σ))]
        have hden : 0 < ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
          nlinarith [ftau_pos σ, Real.sqrt_pos.mpr (ftau_pos σ), fc_pos σ]
        have hinv : fsu σ = (ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ)⁻¹ := by
          rw [← inv_inv (fsu σ), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
        have hdc_ub : fdc σ ≤ 3 * Real.sqrt (ftau σ) := by
          have hsq : (fdc σ) ^ 2 ≤ (3 * Real.sqrt (ftau σ)) ^ 2 := by
            rw [fdc_sq, mul_pow, Real.sq_sqrt (ftau_pos σ).le]
            linarith [fc_lt_tau_add_one σ, ftau_ge_one σ]
          nlinarith [fdc_pos σ, Real.sqrt_pos.mpr (ftau_pos σ)]
        have hden_lb : ftau σ * Real.sqrt (ftau σ) ≤ ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ := by
          nlinarith [fc_pos σ]
        rw [hinv, inv_mul_eq_div, div_le_iff₀ hden]
        have h1 : 3 * (1 + σ ^ 2)⁻¹ * (ftau σ * Real.sqrt (ftau σ)) = 3 * Real.sqrt (ftau σ) := by
          unfold ftau; field_simp
        have h2 : 3 * (1 + σ ^ 2)⁻¹ * (ftau σ * Real.sqrt (ftau σ)) ≤
            3 * (1 + σ ^ 2)⁻¹ * (ftau σ * Real.sqrt (ftau σ) + (-σ) * fc σ) :=
          mul_le_mul_of_nonneg_left hden_lb (by positivity)
        linarith
      · have hsq : Tendsto (fun σ : ℝ => 1 + σ ^ 2) atBot atTop := by
          refine tendsto_atTop_mono (fun σ => show -σ ≤ 1 + σ ^ 2 by nlinarith) ?_
          exact tendsto_neg_atBot_atTop
        simpa using (tendsto_inv_atTop_zero.comp hsq).const_mul 3
    have hnum : Tendsto (fun σ => 1 - fsu σ * σ) atBot (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsu_sig
    have hden : Tendsto (fun σ => Real.sqrt ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2))
        atBot (nhds 1) := by
      have hsq : Tendsto (fun σ => (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) atBot (nhds 1) := by
        simpa using (hnum.pow 2).add (hsu_dc.pow 2)
      have h := (Real.continuous_sqrt.tendsto 1).comp hsq
      rw [Real.sqrt_one] at h
      exact h
    have hdiv : Tendsto (fun σ => (1 - fsu σ * σ) /
        Real.sqrt ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2)) atBot (nhds 1) := by
      have h := hnum.div hden one_ne_zero
      rw [div_one] at h
      exact h
    refine hdiv.congr fun σ => ?_
    rw [cos_fth]
    have hR : Real.sqrt ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) = (fR σ)⁻¹ := by
      rw [← fR_inv_sq, Real.sqrt_sq (inv_pos.mpr (fR_pos σ)).le]
    rw [hR, div_inv_eq_mul]
  have harc := (Real.continuous_arccos.tendsto 1).comp hcos_lim
  rw [Real.arccos_one] at harc
  exact harc.congr fun σ => (fth_eq_arccos_cos σ).symm

theorem fth_tendsto_atTop : Tendsto fth atTop (nhds (2 * Real.pi / 3)) := by
  have hcos_lim : Tendsto (fun σ => Real.cos (fth σ)) atTop (nhds (-(1 / 2 : ℝ))) := by
    have hinv_ss : Tendsto (fun σ => (fsu σ * σ)⁻¹) atTop (nhds 0) := by
      have htop : Tendsto (fun σ => fsu σ * σ) atTop atTop := by
        refine tendsto_atTop_mono' atTop (f₁ := id) ?_ tendsto_id
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
        have h1 : 1 ≤ fsu σ := by rw [← fsu_zero]; exact (fsu_strictMono.monotone (by linarith))
        dsimp only [id]; nlinarith
      exact tendsto_inv_atTop_zero.comp htop
    have htau_div : Tendsto (fun σ => ftau σ / σ ^ 2) atTop (nhds 1) := by
      have h0 : Tendsto (fun σ : ℝ => (σ ^ 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
      have h1 : Tendsto (fun σ : ℝ => 1 + (σ ^ 2)⁻¹) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add h0
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
      have hne : σ ≠ 0 := by linarith
      unfold ftau; field_simp; ring
    have hc_div : Tendsto (fun σ => fc σ / σ ^ 2) atTop (nhds 1) := by
      have h0 : Tendsto (fun σ : ℝ => (σ ^ 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0))
      have hrad : Tendsto (fun σ => (ftau σ / σ ^ 2) ^ 2 + (ftau σ / σ ^ 2) * (σ ^ 2)⁻¹ +
          ((σ ^ 2)⁻¹) ^ 2) atTop (nhds 1) := by
        have := ((htau_div.pow 2).add (htau_div.mul h0)).add (h0.pow 2)
        simpa using this
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hrad
      rw [Real.sqrt_one] at hsqrt
      refine hsqrt.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
      have hne : σ ≠ 0 := by linarith
      have hpos : 0 < σ ^ 2 := by positivity
      have hsq : (fc σ / σ ^ 2) ^ 2 = (ftau σ / σ ^ 2) ^ 2 + (ftau σ / σ ^ 2) * (σ ^ 2)⁻¹ +
          ((σ ^ 2)⁻¹) ^ 2 := by
        rw [div_pow, fc_sq]; field_simp
      dsimp only [Function.comp_apply]
      rw [← hsq, Real.sqrt_sq (div_pos (fc_pos σ) hpos).le]
    have hdc_sq_div : Tendsto (fun σ => (fdc σ / σ) ^ 2) atTop (nhds 3) := by
      have h0 : Tendsto (fun σ : ℝ => 2 * (σ ^ 2)⁻¹) atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠
          0))).const_mul 2
        simpa using h
      have hsum : Tendsto (fun σ => 2 * (fc σ / σ ^ 2) + ftau σ / σ ^ 2 + 2 * (σ ^ 2)⁻¹)
          atTop (nhds 3) := by
        have h := ((hc_div.const_mul 2).add htau_div).add h0
        rwa [show (2 : ℝ) * 1 + 1 + 0 = 3 by norm_num] at h
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
      have hne : σ ≠ 0 := by linarith
      rw [div_pow, fdc_sq]; field_simp
    have hnum : Tendsto (fun σ => (fsu σ * σ)⁻¹ - 1) atTop (nhds (-1)) := by
      simpa using hinv_ss.sub tendsto_const_nhds
    have hden : Tendsto (fun σ => Real.sqrt (((fsu σ * σ)⁻¹ - 1) ^ 2 + (fdc σ / σ) ^ 2))
        atTop (nhds 2) := by
      have hrad : Tendsto (fun σ => ((fsu σ * σ)⁻¹ - 1) ^ 2 + (fdc σ / σ) ^ 2) atTop (nhds 4) := by
        have h := (hnum.pow 2).add hdc_sq_div
        rwa [show (-1 : ℝ) ^ 2 + 3 = 4 by norm_num] at h
      have h := (Real.continuous_sqrt.tendsto 4).comp hrad
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4] at h
      exact h
    have hdiv : Tendsto (fun σ => ((fsu σ * σ)⁻¹ - 1) /
        Real.sqrt (((fsu σ * σ)⁻¹ - 1) ^ 2 + (fdc σ / σ) ^ 2)) atTop (nhds (-(1 / 2 : ℝ))) := by
      have h := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
      rwa [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num] at h
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
    have hσ0 : 0 < σ := by linarith
    have hss : 0 < fsu σ * σ := mul_pos (fsu_pos σ) hσ0
    have hR : Real.sqrt ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) = (fR σ)⁻¹ := by
      rw [← fR_inv_sq, Real.sqrt_sq (inv_pos.mpr (fR_pos σ)).le]
    have hscale : Real.sqrt (((fsu σ * σ)⁻¹ - 1) ^ 2 + (fdc σ / σ) ^ 2) =
        (fsu σ * σ)⁻¹ * (fR σ)⁻¹ := by
      have hrad_eq : ((fsu σ * σ)⁻¹ - 1) ^ 2 + (fdc σ / σ) ^ 2 =
          (fsu σ * σ)⁻¹ ^ 2 * ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) := by
        have hσne := hσ0.ne'; have hsune := (fsu_pos σ).ne'
        field_simp
      rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hss).le, hR]
    rw [hscale, cos_fth]
    have hRne := (fR_pos σ).ne'; have hssne := hss.ne'; have hsune := (fsu_pos σ).ne'
    have hσne := hσ0.ne'
    field_simp
  have harc := (Real.continuous_arccos.tendsto (-(1 / 2 : ℝ))).comp hcos_lim
  have harc_val : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← hcos23, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [harc_val] at harc
  exact harc.congr fun σ => (fth_eq_arccos_cos σ).symm

/-! ### 3. Three `d_r`-Elimination Identities & `(S1)–(S4)` Rational Sandwiches -/

theorem cpow_half_sq (w : ℂ) : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow w 2

theorem arg_cpow_half {w : ℂ} (hw : w ≠ 0) : (w ^ ((1 : ℂ) / 2)).arg = w.arg / 2 := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.arg_exp]
  have him : (Complex.log w * ((1 : ℂ) / 2)).im = w.arg / 2 := by
    have h12 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
  rw [him, toIocMod_eq_self]
  have hm := Complex.arg_mem_Ioc w
  refine ⟨by linarith [hm.1, Real.pi_pos], by linarith [hm.2, Real.pi_pos]⟩

theorem norm_cpow_half (w : ℂ) : ‖w ^ ((1 : ℂ) / 2)‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖w ^ ((1 : ℂ) / 2)‖ ^ 2 = (Real.sqrt ‖w‖) ^ 2 := by
    rw [← norm_pow, cpow_half_sq, Real.sq_sqrt (norm_nonneg w)]
  nlinarith [norm_nonneg (w ^ ((1 : ℂ) / 2)), Real.sqrt_nonneg ‖w‖]

/-- First `d_r`-elimination identity: exact rational expression for `g(z_c)²` free of `d_r`. -/
theorem fg_zc_sq (σ : ℝ) :
    (fg σ (fzc σ)) ^ 2 =
      (-2 * Complex.I * (fdc σ : ℂ) * fzcInv σ *
        (((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I)) /
      (((fsu σ : ℂ) ^ 3) * ((((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I) ^ 2)) := by
  unfold fg
  rw [div_pow, mul_pow, mul_pow, cpow_half_sq, cpow_half_sq, cpow_half_sq]
  have hzc_ne : fzc σ ≠ 0 := fzc_ne_zero σ
  have hzci_ne : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
  have hzc_eq : fzc σ = (fzcInv σ)⁻¹ := rfl
  have hzc_inv_mul : fzc σ * fzcInv σ = 1 := inv_mul_cancel₀ hzci_ne
  have hconj_inv : (starRingEnd ℂ (fzc σ))⁻¹ = starRingEnd ℂ (fzcInv σ) := by
    rw [hzc_eq, map_inv₀, inv_inv]
  have hre_im : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [fzcInv]
  have hconj_re_im : starRingEnd ℂ (fzcInv σ) =
      ((1 - fsu σ * σ : ℝ) : ℂ) + ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [fzcInv]
  have hf0 : 1 - fzc σ / starRingEnd ℂ (fzc σ) =
      fzc σ * (-2 * Complex.I * (fsu σ : ℂ) * (fdc σ : ℂ)) := by
    rw [div_eq_mul_inv, hconj_inv]
    conv_lhs => rw [← hzc_inv_mul]
    rw [← mul_sub, hconj_re_im, hre_im]; push_cast; ring
  have hr1_inv : ((fr1 σ : ℂ))⁻¹ = ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ) := by
    unfold fr1; rw [Complex.ofReal_inv, inv_inv]
  have hr2_inv : ((fr2 σ : ℂ))⁻¹ = ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ) := by
    unfold fr2; rw [Complex.ofReal_inv, inv_inv]
  have hf12 : (1 - fzc σ / (fr1 σ : ℂ)) * (1 - fzc σ / (fr2 σ : ℂ)) =
      (fzc σ) ^ 2 * (4 * (fu σ : ℂ) *
        (((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I)) := by
    have h1 : 1 - fzc σ / (fr1 σ : ℂ) = fzc σ * (fzcInv σ - ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ)) :=
      by
      rw [div_eq_mul_inv, hr1_inv]
      conv_lhs => rw [← hzc_inv_mul]
      rw [← mul_sub]
    have h2 : 1 - fzc σ / (fr2 σ : ℂ) = fzc σ * (fzcInv σ - ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ)) :=
      by
      rw [div_eq_mul_inv, hr2_inv]
      conv_lhs => rw [← hzc_inv_mul]
      rw [← mul_sub]
    rw [h1, h2, hre_im]
    have hsum : (fdc σ) ^ 2 + (fdr σ) ^ 2 = 4 * fc σ := by rw [fdc_sq, fdr_sq]; ring
    have hsumC : ((fdc σ : ℂ)) ^ 2 + ((fdr σ : ℂ)) ^ 2 = 4 * (fc σ : ℂ) := by exact_mod_cast hsum
    have hfuC : (fu σ : ℂ) = (fsu σ : ℂ) ^ 2 := by unfold fu; push_cast; rfl
    rw [hfuC]; push_cast
    linear_combination -(fzc σ) ^ 2 * (fsu σ : ℂ) ^ 2 * hsumC +
      (fzc σ) ^ 2 * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) ^ 2 * Complex.I_sq
  have hden1 : 1 - (fs σ : ℂ) * fzc σ =
      fzc σ * (-(fsu σ : ℂ) * (((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I)) := by
    conv_lhs => rw [← hzc_inv_mul]
    rw [mul_comm (fs σ : ℂ), ← mul_sub, hre_im]
    have hfsC : (fs σ : ℂ) = 1 + (fsu σ : ℂ) ^ 2 := by unfold fs fu; push_cast; rfl
    rw [hfsC]; push_cast; ring
  have hden_ne_base : (((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I) ≠ 0 := by
    intro h; have him := congrArg Complex.im h
    simp only [ofReal_add, add_im, ofReal_im, add_zero, mul_im, ofReal_re, I_im,
      mul_one, I_re, mul_zero, zero_add, zero_im] at him
    exact (fdc_pos σ).ne' him
  have hden_ne : ((((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I) ^ 2) ≠ 0 :=
    pow_ne_zero 2 hden_ne_base
  have hsuC_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hfuC : (fu σ : ℂ) = (fsu σ : ℂ) ^ 2 := by unfold fu; push_cast; rfl
  rw [mul_assoc, hf0, hf12, hden1, hfuC]
  have hdL : (2 * (fsu σ : ℂ) ^ 2 * fzc σ *
      (fzc σ * (-(fsu σ : ℂ) * (((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I)))) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsuC_ne))
      hzc_ne)
      (mul_ne_zero hzc_ne (mul_ne_zero (neg_ne_zero.mpr hsuC_ne) hden_ne_base)))
  have hdR : (fsu σ : ℂ) ^ 3 * (((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hsuC_ne) hden_ne
  rw [div_eq_div_iff hdL hdR]
  linear_combination
    8 * Complex.I * (fsu σ : ℂ) ^ 6 * (fdc σ : ℂ) * (fzc σ) ^ 3 *
      (((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I) *
      (((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I) ^ 2 * hzc_inv_mul

/-- Second `d_r`-elimination identity: `|(σ² - c) + i σ d_c|² = 3 τ²`. -/
theorem dr_free_factor_norm_sq (σ : ℝ) :
    (σ ^ 2 - fc σ) ^ 2 + (σ * fdc σ) ^ 2 = 3 * (ftau σ) ^ 2 := by
  have hc := fc_sq σ; have hdc := fdc_sq σ
  have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
  nlinarith

/-- Third `d_r`-elimination identity: exact formula for `‖g(z_c)‖²`. -/
theorem fg_zc_norm_sq (σ : ℝ) :
    ‖fg σ (fzc σ)‖ ^ 2 =
      2 * Real.sqrt 3 * ftau σ * fdc σ /
      ((fsu σ) ^ 3 * fR σ * ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2)) := by
  rw [← norm_pow, fg_zc_sq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fdc_pos σ), norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (fsu_pos σ)]
  have hnorm_zci : ‖fzcInv σ‖ = (fR σ)⁻¹ := by
    unfold fR fzc; rw [norm_inv, inv_inv]
  have hnorm_fac : ‖((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I‖ =
      Real.sqrt 3 * ftau σ := by
    have hsq : ‖((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I‖ ^ 2 =
        (Real.sqrt 3 * ftau σ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_add]
      linarith [dr_free_factor_norm_sq σ]
    have hpos3t : 0 < Real.sqrt 3 * ftau σ :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) (ftau_pos σ)
    nlinarith [norm_nonneg (((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I)]
  have hnorm_den : ‖((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I‖ ^ 2 =
      (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  rw [hnorm_zci, hnorm_fac, hnorm_den]
  have hR := (fR_pos σ).ne'
  have hsu := (fsu_pos σ).ne'
  have hden : (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos σ))).ne'
  field_simp

/-- Sandwich `(S1)` upper bound: `c < τ + 1/2 + 3/(8τ)` for all `σ ∈ ℝ`. -/
theorem fc_lt_S1 (σ : ℝ) : fc σ < ftau σ + 1 / 2 + 3 / (8 * ftau σ) := by
  have ht := ftau_pos σ
  have hsq : (fc σ) ^ 2 < (ftau σ + 1 / 2 + 3 / (8 * ftau σ)) ^ 2 := by
    rw [fc_sq]
    have hdiff : (ftau σ + 1 / 2 + 3 / (8 * ftau σ)) ^ 2 - ((ftau σ) ^ 2 + ftau σ + 1) =
        (24 * ftau σ + 9) / (64 * (ftau σ) ^ 2) := by field_simp; ring
    have hpos : 0 < (24 * ftau σ + 9) / (64 * (ftau σ) ^ 2) := by positivity
    linarith
  nlinarith [fc_pos σ, div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : 0 < 8 * ftau σ)]

/-- Sandwich `(S1)` fine lower bound: `τ + 1/2 + 3/(8τ) - 3/(16τ²) < c` for all `σ ∈ ℝ`. -/
theorem fc_gt_S1_fine (σ : ℝ) :
    ftau σ + 1 / 2 + 3 / (8 * ftau σ) - 3 / (16 * (ftau σ) ^ 2) < fc σ := by
  have ht := ftau_ge_one σ; have htp := ftau_pos σ
  have hsq : (ftau σ + 1 / 2 + 3 / (8 * ftau σ) - 3 / (16 * (ftau σ) ^ 2)) ^ 2 < (fc σ) ^ 2 := by
    rw [fc_sq]
    have hdiff : ((ftau σ) ^ 2 + ftau σ + 1) -
        (ftau σ + 1 / 2 + 3 / (8 * ftau σ) - 3 / (16 * (ftau σ) ^ 2)) ^ 2 =
        (12 * (ftau σ) ^ 2 + 36 * ftau σ - 9) / (256 * (ftau σ) ^ 4) := by field_simp; ring
    have hpos : 0 < (12 * (ftau σ) ^ 2 + 36 * ftau σ - 9) / (256 * (ftau σ) ^ 4) :=
      div_pos (by nlinarith) (by positivity)
    linarith
  nlinarith [fc_pos σ]

/-- Sandwich `(S2)` upper bound: `d_r < |σ| + 3/(8 τ |σ|)` for all `σ ≠ 0`. -/
theorem fdr_lt_S2 {σ : ℝ} (hσ : σ ≠ 0) : fdr σ < |σ| + 3 / (8 * ftau σ * |σ|) := by
  have ha : 0 < |σ| := abs_pos.mpr hσ; have ht := ftau_pos σ
  have hsq : (fdr σ) ^ 2 < (|σ| + 3 / (8 * ftau σ * |σ|)) ^ 2 := by
    rw [fdr_sq]
    have hc := fc_lt_S1 σ
    have h2 : |σ| ^ 2 = ftau σ - 1 := by rw [sq_abs]; unfold ftau; ring
    have hexp : (|σ| + 3 / (8 * ftau σ * |σ|)) ^ 2 =
        |σ| ^ 2 + 3 / (4 * ftau σ) + (3 / (8 * ftau σ * |σ|)) ^ 2 := by field_simp; ring
    have hpos : 0 < (3 / (8 * ftau σ * |σ|)) ^ 2 := by positivity
    have h38 : 2 * (3 / (8 * ftau σ)) = 3 / (4 * ftau σ) := by ring
    linarith
  nlinarith [fdr_pos σ, div_pos (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 8 * ftau σ * |σ|)]

/-- Sandwich `(S3)` upper bound: `d_c < √(3τ+3) + 3/(8 τ √(3τ+3))` for all `σ ∈ ℝ`. -/
theorem fdc_lt_S3 (σ : ℝ) :
    fdc σ < Real.sqrt (3 * ftau σ + 3) + 3 / (8 * ftau σ * Real.sqrt (3 * ftau σ + 3)) := by
  have ht := ftau_pos σ
  have hs_pos : 0 < Real.sqrt (3 * ftau σ + 3) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (fdc σ) ^ 2 <
      (Real.sqrt (3 * ftau σ + 3) + 3 / (8 * ftau σ * Real.sqrt (3 * ftau σ + 3))) ^ 2 := by
    rw [fdc_sq]
    have hc := fc_lt_S1 σ
    have hrt : (Real.sqrt (3 * ftau σ + 3)) ^ 2 = 3 * ftau σ + 3 := Real.sq_sqrt (by linarith)
    have hexp : (Real.sqrt (3 * ftau σ + 3) + 3 / (8 * ftau σ * Real.sqrt (3 * ftau σ + 3))) ^ 2 =
        (Real.sqrt (3 * ftau σ + 3)) ^ 2 + 3 / (4 * ftau σ) +
        (3 / (8 * ftau σ * Real.sqrt (3 * ftau σ + 3))) ^ 2 := by field_simp; ring
    have hpos : 0 < (3 / (8 * ftau σ * Real.sqrt (3 * ftau σ + 3))) ^ 2 := by positivity
    have h38 : 2 * (3 / (8 * ftau σ)) = 3 / (4 * ftau σ) := by ring
    linarith
  nlinarith [fdc_pos σ, div_pos (by norm_num : (0 : ℝ) < 3)
    (by positivity : 0 < 8 * ftau σ * Real.sqrt (3 * ftau σ + 3))]

/-- Sandwich `(S4)` upper bound: `|σ| < √τ (1 - 1/(2τ))` for all `σ ∈ ℝ`. -/
theorem abs_sig_lt_S4 (σ : ℝ) : |σ| < Real.sqrt (ftau σ) * (1 - 1 / (2 * ftau σ)) := by
  have ht := ftau_ge_one σ; have htp := ftau_pos σ
  have hsq : |σ| ^ 2 < (Real.sqrt (ftau σ) * (1 - 1 / (2 * ftau σ))) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt htp.le]
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hexp : ftau σ * (1 - 1 / (2 * ftau σ)) ^ 2 = ftau σ - 1 + 1 / (4 * ftau σ) := by
      field_simp; ring
    have hpos : 0 < 1 / (4 * ftau σ) := by positivity
    linarith
  have hpos_r : 0 < Real.sqrt (ftau σ) * (1 - 1 / (2 * ftau σ)) := by
    refine mul_pos (Real.sqrt_pos.mpr htp) ?_
    have : 1 / (2 * ftau σ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  nlinarith [abs_nonneg σ]

/-- Sandwich `(S4)` lower bound: `√τ (1 - 1/(2τ) - 1/(4τ²)) < |σ|` for `τ ≥ 2`. -/
theorem abs_sig_gt_S4 {σ : ℝ} (hτ : 2 ≤ ftau σ) :
    Real.sqrt (ftau σ) * (1 - 1 / (2 * ftau σ) - 1 / (4 * (ftau σ) ^ 2)) < |σ| := by
  have htp : 0 < ftau σ := by linarith
  have hsq : (Real.sqrt (ftau σ) * (1 - 1 / (2 * ftau σ) - 1 / (4 * (ftau σ) ^ 2))) ^ 2 < |σ| ^ 2 :=
    by
    rw [sq_abs, mul_pow, Real.sq_sqrt htp.le]
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hdiff : (ftau σ - 1) -
        ftau σ * (1 - 1 / (2 * ftau σ) - 1 / (4 * (ftau σ) ^ 2)) ^ 2 =
        (4 * (ftau σ) ^ 2 - 4 * ftau σ - 1) / (16 * (ftau σ) ^ 3) := by field_simp; ring
    have hpos : 0 < (4 * (ftau σ) ^ 2 - 4 * ftau σ - 1) / (16 * (ftau σ) ^ 3) :=
      div_pos (by nlinarith) (by positivity)
    linarith
  nlinarith [abs_nonneg σ]

/-! ### 4. Reusable Pure-`Int` Fixed-Scale Interval Engine (`ZIv` & `FerrariZBox`) -/

/-- Structural-recursion binary integer square root `⌊√n⌋` for `n < 2^(2*bits)` (kernel-reducible).
-/
def isqrtBits (n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc =>
    let cand := acc + 2 ^ b
    if cand * cand ≤ n then isqrtBits n b cand else isqrtBits n b acc

/-- Closed fixed-scale integer interval `[lo / S, hi / S]`. -/
structure ZIv where
  /-- The integer lower endpoint. -/
  lo : ℤ
  /-- The integer upper endpoint. -/
  hi : ℤ
deriving DecidableEq, Repr

/-- Membership in the real interval represented at scale `S`. -/
def ZIv.Mem (S : ℕ) (I : ZIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

/-- A singleton integer interval at scale `S`. -/
def ZIv.const (S : ℕ) (n : ℤ) : ZIv := ⟨n * (S : ℤ), n * (S : ℤ)⟩
/-- The sum of two intervals at the same scale. -/
def ZIv.add (I J : ZIv) : ZIv := ⟨I.lo + J.lo, I.hi + J.hi⟩
/-- The difference of two intervals at the same scale. -/
def ZIv.sub (I J : ZIv) : ZIv := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- Integer division, rounded down for a positive denominator. -/
def zDivLo (x d : ℤ) : ℤ := x / d
/-- Integer division, rounded up for a positive denominator. -/
def zDivHi (x d : ℤ) : ℤ := (x + d - 1) / d

/-- The outward-rounded product of two fixed-scale intervals. -/
def ZIv.mul (S : ℕ) (I J : ZIv) : ZIv :=
  let p1 := I.lo * J.lo; let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo; let p4 := I.hi * J.hi
  ⟨zDivLo (min (min p1 p2) (min p3 p4)) (S : ℤ),
   zDivHi (max (max p1 p2) (max p3 p4)) (S : ℤ)⟩

/-- The outward-rounded square, accounting for an interval containing zero. -/
def ZIv.sq (S : ℕ) (I : ZIv) : ZIv :=
  if 0 ≤ I.lo then ⟨zDivLo (I.lo * I.lo) (S : ℤ), zDivHi (I.hi * I.hi) (S : ℤ)⟩
  else if I.hi ≤ 0 then ⟨zDivLo (I.hi * I.hi) (S : ℤ), zDivHi (I.lo * I.lo) (S : ℤ)⟩
  else ⟨0, zDivHi (max (I.lo * I.lo) (I.hi * I.hi)) (S : ℤ)⟩

/-- Outward-rounded multiplication by a nonnegative rational number. -/
def ZIv.scaleQ (num den : ℤ) (I : ZIv) : ZIv :=
  ⟨zDivLo (num * I.lo) den, zDivHi (num * I.hi) den⟩

theorem zDivLo_le {x d : ℤ} (hd : 0 < d) : ((zDivLo x d : ℤ) : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
  unfold zDivLo
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : (x / d) * d ≤ x := by
    have hmod := Int.emod_nonneg x (ne_of_gt hd)
    have hdiv := Int.mul_ediv_add_emod x d
    linarith
  exact_mod_cast h1

theorem le_zDivHi {x d : ℤ} (hd : 0 < d) : (x : ℝ) / (d : ℝ) ≤ ((zDivHi x d : ℤ) : ℝ) := by
  unfold zDivHi
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h1 : x ≤ ((x + d - 1) / d) * d := by
    have hlt := Int.emod_lt_of_pos (x + d - 1) hd
    have hdiv := Int.mul_ediv_add_emod (x + d - 1) d
    linarith
  exact_mod_cast h1

theorem ZIv.mem_const {S : ℕ} (hS : 0 < S) (n : ℤ) : (ZIv.const S n).Mem S (n : ℝ) := by
  unfold ZIv.Mem ZIv.const
  have hSR : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  push_cast; rw [mul_div_cancel_right₀ _ hSR]; exact ⟨le_rfl, le_rfl⟩

theorem ZIv.mem_add {S : ℕ} {I J : ZIv} {x y : ℝ} (hx : I.Mem S x) (hy : J.Mem S y) :
    (I.add J).Mem S (x + y) := by
  unfold ZIv.Mem ZIv.add; push_cast
  rw [add_div, add_div]; exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem ZIv.mem_sub {S : ℕ} {I J : ZIv} {x y : ℝ} (hx : I.Mem S x) (hy : J.Mem S y) :
    (I.sub J).Mem S (x - y) := by
  unfold ZIv.Mem ZIv.sub; push_cast
  rw [sub_div, sub_div]; exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem ZIv.mem_mul {S : ℕ} (hS : 0 < S) {I J : ZIv} {x y : ℝ}
    (hx : I.Mem S x) (hy : J.Mem S y) : (I.mul S J).Mem S (x * y) := by
  have hSZ : (0 : ℤ) < (S : ℤ) := Int.natCast_pos.mpr hS
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlo1 : (I.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hSR).mp hx.1
  have hhi1 : x * (S : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
  have hlo2 : (J.lo : ℝ) ≤ y * (S : ℝ) := (div_le_iff₀ hSR).mp hy.1
  have hhi2 : y * (S : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ hSR).mp hy.2
  set p1 := I.lo * J.lo; set p2 := I.lo * J.hi; set p3 := I.hi * J.lo; set p4 := I.hi * J.hi
  have hmin : ((min (min p1 p2) (min p3 p4) : ℤ) : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := by
    simp only [Int.cast_min, Int.cast_mul, min_le_iff, p1, p2, p3, p4]
    by_cases hy0 : 0 ≤ y * (S : ℝ)
    · by_cases hx0 : 0 ≤ (I.lo : ℝ)
      · left; left; nlinarith
      · left; right; nlinarith
    · by_cases hx0 : 0 ≤ (I.hi : ℝ)
      · right; left; nlinarith
      · right; right; nlinarith
  have hmax : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ ((max (max p1 p2) (max p3 p4) : ℤ) : ℝ) := by
    simp only [Int.cast_max, Int.cast_mul, le_max_iff, p1, p2, p3, p4]
    by_cases hy0 : 0 ≤ y * (S : ℝ)
    · by_cases hx0 : 0 ≤ (I.hi : ℝ)
      · right; right; nlinarith
      · right; left; nlinarith
    · by_cases hx0 : 0 ≤ (I.lo : ℝ)
      · left; right; nlinarith
      · left; left; nlinarith
  unfold ZIv.Mem ZIv.mul
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hSR]
    refine le_trans (zDivLo_le hSZ) ?_
    rw [Int.cast_natCast, div_le_iff₀ hSR]; linarith
  · rw [le_div_iff₀ hSR]
    refine le_trans ?_ (le_zDivHi hSZ)
    rw [Int.cast_natCast, le_div_iff₀ hSR]; linarith

theorem ZIv.mem_sq {S : ℕ} (hS : 0 < S) {I : ZIv} {x : ℝ} (hx : I.Mem S x) :
    (I.sq S).Mem S (x ^ 2) := by
  have hSZ : (0 : ℤ) < (S : ℤ) := Int.natCast_pos.mpr hS
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlo : (I.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hSR).mp hx.1
  have hhi : x * (S : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
  unfold ZIv.Mem ZIv.sq
  split_ifs with h1 h2
  · have h1R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    constructor
    · rw [div_le_iff₀ hSR]; refine le_trans (zDivLo_le hSZ) ?_
      rw [Int.cast_natCast, div_le_iff₀ hSR]; push_cast; nlinarith
    · rw [le_div_iff₀ hSR]; refine le_trans ?_ (le_zDivHi hSZ)
      rw [Int.cast_natCast, le_div_iff₀ hSR]; push_cast; nlinarith
  · have h2R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · rw [div_le_iff₀ hSR]; refine le_trans (zDivLo_le hSZ) ?_
      rw [Int.cast_natCast, div_le_iff₀ hSR]; push_cast; nlinarith
    · rw [le_div_iff₀ hSR]; refine le_trans ?_ (le_zDivHi hSZ)
      rw [Int.cast_natCast, le_div_iff₀ hSR]; push_cast; nlinarith
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · rw [le_div_iff₀ hSR]; refine le_trans ?_ (le_zDivHi hSZ)
      rw [Int.cast_natCast, le_div_iff₀ hSR]; simp only [Int.cast_max, Int.cast_mul, le_max_iff]
      by_cases hx0 : 0 ≤ x * (S : ℝ)
      · right; nlinarith
      · left; nlinarith

theorem ZIv.mem_scaleQ {S : ℕ} (hS : 0 < S) {num den : ℤ} (hnum : 0 ≤ num) (hden : 0 < den)
    {I : ZIv} {x : ℝ} (hx : I.Mem S x) :
    (I.scaleQ num den).Mem S (((num : ℝ) / (den : ℝ)) * x) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hlo : (I.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hSR).mp hx.1
  have hhi : x * (S : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hSR).mp hx.2
  unfold ZIv.Mem ZIv.scaleQ
  constructor
  · rw [div_le_iff₀ hSR]; refine le_trans (zDivLo_le hden) ?_
    rw [div_le_iff₀ hdenR]; push_cast; field_simp; nlinarith
  · rw [le_div_iff₀ hSR]; refine le_trans ?_ (le_zDivHi hden)
    rw [le_div_iff₀ hdenR]; push_cast; field_simp; nlinarith

/-- Self-certifying fixed-scale `Int` witness box enclosing all 6 Ferrari radicals on `[a/S, b/S]`.
-/
structure FerrariZBox where
  /-- Lower endpoint of the scaled parameter interval. -/
  a : ℤ
  /-- Upper endpoint of the scaled parameter interval. -/
  b : ℤ
  /-- Lower scaled bound for √τ at the left endpoint. -/
  stALo : ℤ
  /-- Upper scaled bound for √τ at the left endpoint. -/
  stAHi : ℤ
  /-- Lower scaled bound for √τ at the right endpoint. -/
  stBLo : ℤ
  /-- Upper scaled bound for √τ at the right endpoint. -/
  stBHi : ℤ
  /-- Lower scaled bound for c at the left endpoint. -/
  cALo : ℤ
  /-- Upper scaled bound for c at the left endpoint. -/
  cAHi : ℤ
  /-- Lower scaled bound for c at the right endpoint. -/
  cBLo : ℤ
  /-- Upper scaled bound for c at the right endpoint. -/
  cBHi : ℤ
  /-- Lower scaled bound for √u. -/
  suLo : ℤ
  /-- Upper scaled bound for √u. -/
  suHi : ℤ
  /-- Lower scaled bound for the real separation radical. -/
  drLo : ℤ
  /-- Upper scaled bound for the real separation radical. -/
  drHi : ℤ
  /-- Lower scaled bound for the imaginary radical. -/
  dcLo : ℤ
  /-- Upper scaled bound for the imaginary radical. -/
  dcHi : ℤ
deriving DecidableEq, Repr

/-- The parameter interval of a Ferrari certificate box. -/
def FerrariZBox.sigIv (B : FerrariZBox) : ZIv := ⟨B.a, B.b⟩
/-- The radical `c` interval selected from its endpoint bounds. -/
def FerrariZBox.cIv (B : FerrariZBox) : ZIv :=
  if 0 ≤ B.a then ⟨B.cALo, B.cBHi⟩ else ⟨B.cBLo, B.cAHi⟩
/-- The interval enclosing the positive square root of `u`. -/
def FerrariZBox.suIv (B : FerrariZBox) : ZIv := ⟨B.suLo, B.suHi⟩
/-- The interval enclosing the real-root separation radical. -/
def FerrariZBox.drIv (B : FerrariZBox) : ZIv := ⟨B.drLo, B.drHi⟩
/-- The interval enclosing the complex-root imaginary radical. -/
def FerrariZBox.dcIv (B : FerrariZBox) : ZIv := ⟨B.dcLo, B.dcHi⟩
/-- The outward-rounded interval for `1 + σ²`. -/
def FerrariZBox.tauIv (S : ℕ) (B : FerrariZBox) : ZIv :=
  let Sz : ℤ := (S : ℤ); let S2 := Sz * Sz
  let tLo2 := S2 + if 0 ≤ B.a then B.a * B.a else B.b * B.b
  let tHi2 := S2 + if 0 ≤ B.a then B.b * B.b else B.a * B.a
  ⟨zDivLo tLo2 Sz, zDivHi tHi2 Sz⟩

/-- All six Ferrari quantities lie in their certified intervals. -/
def FerrariZBox.Mem (S : ℕ) (B : FerrariZBox) (σ : ℝ) : Prop :=
  B.sigIv.Mem S σ ∧ (B.tauIv S).Mem S (ftau σ) ∧ B.cIv.Mem S (fc σ) ∧
  B.suIv.Mem S (fsu σ) ∧ B.drIv.Mem S (fdr σ) ∧ B.dcIv.Mem S (fdc σ)

/-- Pure-`Int` multiplication validity check (ZERO `Nat.sqrt`, ZERO `Rat`, ZERO division). -/
def FerrariZBox.valid (S : ℕ) (B : FerrariZBox) : Bool :=
  let Sz : ℤ := (S : ℤ); let S2 := Sz * Sz; let S4 := S2 * S2
  let ta2 := S2 + B.a * B.a; let tb2 := S2 + B.b * B.b
  let tLo2 := if 0 ≤ B.a then ta2 else tb2
  let tHi2 := if 0 ≤ B.a then tb2 else ta2
  let cLo := if 0 ≤ B.a then B.cALo else B.cBLo
  let cHi := if 0 ≤ B.a then B.cBHi else B.cAHi
  decide (0 < Sz) && decide (B.a ≤ B.b) && decide (0 ≤ B.a ∨ B.b ≤ 0) &&
  decide (0 ≤ B.stALo ∧ B.stALo * B.stALo ≤ ta2 ∧ 0 ≤ B.stAHi ∧ ta2 ≤ B.stAHi * B.stAHi) &&
  decide (0 ≤ B.stBLo ∧ B.stBLo * B.stBLo ≤ tb2 ∧ 0 ≤ B.stBHi ∧ tb2 ≤ B.stBHi * B.stBHi) &&
  decide (0 ≤ B.cALo ∧ B.cALo * B.cALo * S2 ≤ ta2 * ta2 + ta2 * S2 + S4) &&
  decide (0 ≤ B.cAHi ∧ ta2 * ta2 + ta2 * S2 + S4 ≤ B.cAHi * B.cAHi * S2) &&
  decide (0 ≤ B.cBLo ∧ B.cBLo * B.cBLo * S2 ≤ tb2 * tb2 + tb2 * S2 + S4) &&
  decide (0 ≤ B.cBHi ∧ tb2 * tb2 + tb2 * S2 + S4 ≤ B.cBHi * B.cBHi * S2) &&
  decide (0 ≤ B.drLo ∧ B.drLo * B.drLo ≤ 2 * cLo * Sz - tLo2 - 2 * S2) &&
  decide (0 ≤ B.drHi ∧ 2 * cHi * Sz - tHi2 - 2 * S2 ≤ B.drHi * B.drHi) &&
  decide (0 ≤ B.dcLo ∧ B.dcLo * B.dcLo ≤ 2 * cLo * Sz + tLo2 + 2 * S2) &&
  decide (0 ≤ B.dcHi ∧ 2 * cHi * Sz + tHi2 + 2 * S2 ≤ B.dcHi * B.dcHi) &&
  (if 0 ≤ B.a then
    decide (B.suLo * S2 ≤ ta2 * B.stALo + B.a * B.cALo * Sz) &&
    decide (tb2 * B.stBHi + B.b * B.cBHi * Sz ≤ B.suHi * S2)
   else
    decide (0 < tb2 * B.stBLo + (-B.b) * B.cBLo * Sz) &&
    decide (B.suLo * (ta2 * B.stAHi + (-B.a) * B.cAHi * Sz) ≤ S4) &&
    decide (S4 ≤ B.suHi * (tb2 * B.stBLo + (-B.b) * B.cBLo * Sz)))

private theorem zbox_sqrt_tau_bounds {S : ℕ} {x stLo stHi : ℤ} (hSR : (0 : ℝ) < (S : ℝ))
    (hlo0 : 0 ≤ stLo) (hlo : stLo * stLo ≤ (S : ℤ) * (S : ℤ) + x * x)
    (hhi0 : 0 ≤ stHi) (hhi : (S : ℤ) * (S : ℤ) + x * x ≤ stHi * stHi) :
    (stLo : ℝ) / (S : ℝ) ≤ Real.sqrt (ftau ((x : ℝ) / (S : ℝ))) ∧
    Real.sqrt (ftau ((x : ℝ) / (S : ℝ))) ≤ (stHi : ℝ) / (S : ℝ) := by
  have ht : (S : ℝ) ^ 2 + (x : ℝ) ^ 2 = ftau ((x : ℝ) / (S : ℝ)) * (S : ℝ) ^ 2 := by
    unfold ftau; field_simp
  have hloR : (stLo : ℝ) * (stLo : ℝ) ≤ (S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ) ≤ (stHi : ℝ) * (stHi : ℝ) := by
    exact_mod_cast hhi
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
  have h0L : 0 ≤ (stLo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hlo0) hSR.le
  have h0H : 0 ≤ (stHi : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hhi0) hSR.le
  constructor
  · have hsq : ((stLo : ℝ) / (S : ℝ)) ^ 2 ≤ (Real.sqrt (ftau ((x : ℝ) / (S : ℝ)))) ^ 2 := by
      rw [Real.sq_sqrt (ftau_pos _).le, div_pow, div_le_iff₀ hS2]; linarith
    nlinarith [Real.sqrt_nonneg (ftau ((x : ℝ) / (S : ℝ)))]
  · have hsq : (Real.sqrt (ftau ((x : ℝ) / (S : ℝ)))) ^ 2 ≤ ((stHi : ℝ) / (S : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (ftau_pos _).le, div_pow, le_div_iff₀ hS2]; linarith
    nlinarith [Real.sqrt_nonneg (ftau ((x : ℝ) / (S : ℝ)))]

private theorem zbox_fc_bounds {S : ℕ} {x cLo cHi : ℤ} (hSR : (0 : ℝ) < (S : ℝ))
    (hlo0 : 0 ≤ cLo)
    (hlo : cLo * cLo * ((S : ℤ) * (S : ℤ)) ≤
      ((S : ℤ) * (S : ℤ) + x * x) * ((S : ℤ) * (S : ℤ) + x * x) +
      ((S : ℤ) * (S : ℤ) + x * x) * ((S : ℤ) * (S : ℤ)) +
      ((S : ℤ) * (S : ℤ)) * ((S : ℤ) * (S : ℤ)))
    (hhi0 : 0 ≤ cHi)
    (hhi : ((S : ℤ) * (S : ℤ) + x * x) * ((S : ℤ) * (S : ℤ) + x * x) +
      ((S : ℤ) * (S : ℤ) + x * x) * ((S : ℤ) * (S : ℤ)) +
      ((S : ℤ) * (S : ℤ)) * ((S : ℤ) * (S : ℤ)) ≤
      cHi * cHi * ((S : ℤ) * (S : ℤ))) :
    (cLo : ℝ) / (S : ℝ) ≤ fc ((x : ℝ) / (S : ℝ)) ∧
    fc ((x : ℝ) / (S : ℝ)) ≤ (cHi : ℝ) / (S : ℝ) := by
  have ht : (S : ℝ) ^ 2 + (x : ℝ) ^ 2 = ftau ((x : ℝ) / (S : ℝ)) * (S : ℝ) ^ 2 := by
    unfold ftau; field_simp
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
  have hS4 : (0 : ℝ) < (S : ℝ) ^ 4 := pow_pos hSR 4
  have hrad : ((S : ℝ) ^ 2 + (x : ℝ) ^ 2) ^ 2 + ((S : ℝ) ^ 2 + (x : ℝ) ^ 2) * (S : ℝ) ^ 2 + (S : ℝ)
    ^ 4 =
      (fc ((x : ℝ) / (S : ℝ))) ^ 2 * (S : ℝ) ^ 4 := by
    rw [ht, fc_sq]; ring
  have hloR : (cLo : ℝ) ^ 2 * (S : ℝ) ^ 2 ≤ (fc ((x : ℝ) / (S : ℝ))) ^ 2 * (S : ℝ) ^ 4 := by
    have hc : (cLo : ℝ) * (cLo : ℝ) * ((S : ℝ) * (S : ℝ)) ≤
        ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) * ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) +
        ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) * ((S : ℝ) * (S : ℝ)) +
        ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) := by exact_mod_cast hlo
    linarith
  have hhiR : (fc ((x : ℝ) / (S : ℝ))) ^ 2 * (S : ℝ) ^ 4 ≤ (cHi : ℝ) ^ 2 * (S : ℝ) ^ 2 := by
    have hc : ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) * ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) +
        ((S : ℝ) * (S : ℝ) + (x : ℝ) * (x : ℝ)) * ((S : ℝ) * (S : ℝ)) +
        ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
        (cHi : ℝ) * (cHi : ℝ) * ((S : ℝ) * (S : ℝ)) := by exact_mod_cast hhi
    linarith
  have h0L : 0 ≤ (cLo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hlo0) hSR.le
  have h0H : 0 ≤ (cHi : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hhi0) hSR.le
  constructor
  · have hsq : ((cLo : ℝ) / (S : ℝ)) ^ 2 ≤ (fc ((x : ℝ) / (S : ℝ))) ^ 2 := by
      rw [div_pow, div_le_iff₀ hS2]; nlinarith
    nlinarith [fc_pos ((x : ℝ) / (S : ℝ))]
  · have hsq : (fc ((x : ℝ) / (S : ℝ))) ^ 2 ≤ ((cHi : ℝ) / (S : ℝ)) ^ 2 := by
      rw [div_pow, le_div_iff₀ hS2]; nlinarith
    nlinarith [fc_pos ((x : ℝ) / (S : ℝ))]

private theorem zbox_rad_mono {S : ℕ} {u v x : ℝ} {cLo cHi tLo2 tHi2 drLo drHi dcLo dcHi : ℤ}
    (hSZ : (0 : ℤ) < (S : ℤ)) (hSR : (0 : ℝ) < (S : ℝ))
    (hu : 0 ≤ u) (hux : u ≤ x) (hxv : x ≤ v)
    (htL : (tLo2 : ℝ) = ftau u * (S : ℝ) ^ 2) (htH : (tHi2 : ℝ) = ftau v * (S : ℝ) ^ 2)
    (hcL : (cLo : ℝ) / (S : ℝ) ≤ fc u) (hcH : fc v ≤ (cHi : ℝ) / (S : ℝ))
    (hdrLo0 : 0 ≤ drLo) (hdrHi0 : 0 ≤ drHi) (hdcLo0 : 0 ≤ dcLo) (hdcHi0 : 0 ≤ dcHi)
    (hdrL : drLo * drLo ≤ 2 * cLo * (S : ℤ) - tLo2 - 2 * ((S : ℤ) * (S : ℤ)))
    (hdrH : 2 * cHi * (S : ℤ) - tHi2 - 2 * ((S : ℤ) * (S : ℤ)) ≤ drHi * drHi)
    (hdcL : dcLo * dcLo ≤ 2 * cLo * (S : ℤ) + tLo2 + 2 * ((S : ℤ) * (S : ℤ)))
    (hdcH : 2 * cHi * (S : ℤ) + tHi2 + 2 * ((S : ℤ) * (S : ℤ)) ≤ dcHi * dcHi) :
    (zDivLo tLo2 (S : ℤ) : ℝ) / (S : ℝ) ≤ ftau x ∧ ftau x ≤ (zDivHi tHi2 (S : ℤ) : ℝ) / (S : ℝ) ∧
    (cLo : ℝ) / (S : ℝ) ≤ fc x ∧ fc x ≤ (cHi : ℝ) / (S : ℝ) ∧
    (drLo : ℝ) / (S : ℝ) ≤ fdr x ∧ fdr x ≤ (drHi : ℝ) / (S : ℝ) ∧
    (dcLo : ℝ) / (S : ℝ) ≤ fdc x ∧ fdc x ≤ (dcHi : ℝ) / (S : ℝ) := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
  have hx0 : 0 ≤ x := le_trans hu hux
  have ht_lo : ftau u ≤ ftau x := by
    rcases eq_or_lt_of_le hux with rfl | h
    · exact le_rfl
    · exact (ftau_strictMono_nonneg hu h).le
  have ht_hi : ftau x ≤ ftau v := by
    rcases eq_or_lt_of_le hxv with rfl | h
    · exact le_rfl
    · exact (ftau_strictMono_nonneg hx0 h).le
  have hc_lo : fc u ≤ fc x := by
    rcases eq_or_lt_of_le hux with rfl | h
    · exact le_rfl
    · exact (fc_strictMono_nonneg hu h).le
  have hc_hi : fc x ≤ fc v := by
    rcases eq_or_lt_of_le hxv with rfl | h
    · exact le_rfl
    · exact (fc_strictMono_nonneg hx0 h).le
  have hdr_lo : fdr u ≤ fdr x := by
    rcases eq_or_lt_of_le hux with rfl | h
    · exact le_rfl
    · exact (fdr_strictMono_nonneg hu h).le
  have hdr_hi : fdr x ≤ fdr v := by
    rcases eq_or_lt_of_le hxv with rfl | h
    · exact le_rfl
    · exact (fdr_strictMono_nonneg hx0 h).le
  have hdc_lo : fdc u ≤ fdc x := by
    rcases eq_or_lt_of_le hux with rfl | h
    · exact le_rfl
    · exact (fdc_strictMono_nonneg hu h).le
  have hdc_hi : fdc x ≤ fdc v := by
    rcases eq_or_lt_of_le hxv with rfl | h
    · exact le_rfl
    · exact (fdc_strictMono_nonneg hx0 h).le
  have hcL' : (cLo : ℝ) ≤ fc u * (S : ℝ) := (div_le_iff₀ hSR).mp hcL
  have hcH' : fc v * (S : ℝ) ≤ (cHi : ℝ) := (le_div_iff₀ hSR).mp hcH
  refine ⟨?_, ?_, le_trans hcL hc_lo, le_trans hc_hi hcH, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ ht_lo
    rw [div_le_iff₀ hSR]; refine le_trans (zDivLo_le hSZ) ?_
    rw [Int.cast_natCast, div_le_iff₀ hSR, htL]; ring_nf; exact le_rfl
  · refine le_trans ht_hi ?_
    rw [le_div_iff₀ hSR]; refine le_trans ?_ (le_zDivHi hSZ)
    rw [Int.cast_natCast, le_div_iff₀ hSR, htH]; ring_nf; exact le_rfl
  · refine le_trans ?_ hdr_lo
    have h0 : 0 ≤ (drLo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hdrLo0) hSR.le
    have hR : (drLo : ℝ) * (drLo : ℝ) ≤ 2 * (cLo : ℝ) * (S : ℝ) - (tLo2 : ℝ) - 2 * ((S : ℝ) * (S :
      ℝ)) := by
      exact_mod_cast hdrL
    have hsq : ((drLo : ℝ) / (S : ℝ)) ^ 2 ≤ (fdr u) ^ 2 := by
      rw [fdr_sq, div_pow, div_le_iff₀ hS2]
      nlinarith only [hR, htL, hcL', hSR]
    nlinarith only [hsq, h0, fdr_pos u]
  · refine le_trans hdr_hi ?_
    have h0 : 0 ≤ (drHi : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hdrHi0) hSR.le
    have hR : 2 * (cHi : ℝ) * (S : ℝ) - (tHi2 : ℝ) - 2 * ((S : ℝ) * (S : ℝ)) ≤ (drHi : ℝ) * (drHi :
      ℝ) := by
      exact_mod_cast hdrH
    have hsq : (fdr v) ^ 2 ≤ ((drHi : ℝ) / (S : ℝ)) ^ 2 := by
      rw [fdr_sq, div_pow, le_div_iff₀ hS2]
      nlinarith only [hR, htH, hcH', hSR]
    nlinarith only [hsq, h0, fdr_pos v]
  · refine le_trans ?_ hdc_lo
    have h0 : 0 ≤ (dcLo : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hdcLo0) hSR.le
    have hR : (dcLo : ℝ) * (dcLo : ℝ) ≤ 2 * (cLo : ℝ) * (S : ℝ) + (tLo2 : ℝ) + 2 * ((S : ℝ) * (S :
      ℝ)) := by
      exact_mod_cast hdcL
    have hsq : ((dcLo : ℝ) / (S : ℝ)) ^ 2 ≤ (fdc u) ^ 2 := by
      rw [fdc_sq, div_pow, div_le_iff₀ hS2]
      nlinarith only [hR, htL, hcL', hSR]
    nlinarith only [hsq, h0, fdc_pos u]
  · refine le_trans hdc_hi ?_
    have h0 : 0 ≤ (dcHi : ℝ) / (S : ℝ) := div_nonneg (by exact_mod_cast hdcHi0) hSR.le
    have hR : 2 * (cHi : ℝ) * (S : ℝ) + (tHi2 : ℝ) + 2 * ((S : ℝ) * (S : ℝ)) ≤ (dcHi : ℝ) * (dcHi :
      ℝ) := by
      exact_mod_cast hdcH
    have hsq : (fdc v) ^ 2 ≤ ((dcHi : ℝ) / (S : ℝ)) ^ 2 := by
      rw [fdc_sq, div_pow, le_div_iff₀ hS2]
      nlinarith only [hR, htH, hcH', hSR]
    nlinarith only [hsq, h0, fdc_pos v]

private theorem zbox_su_nonneg {S : ℕ} {a b stALo stBHi cALo cBHi suLo suHi : ℤ} {σ : ℝ}
    (hSR : (0 : ℝ) < (S : ℝ)) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hσ : (a : ℝ) / (S : ℝ) ≤ σ ∧ σ ≤ (b : ℝ) / (S : ℝ))
    (hstA : (stALo : ℝ) / (S : ℝ) ≤ Real.sqrt (ftau ((a : ℝ) / (S : ℝ))))
    (hstB : Real.sqrt (ftau ((b : ℝ) / (S : ℝ))) ≤ (stBHi : ℝ) / (S : ℝ))
    (hcA : (cALo : ℝ) / (S : ℝ) ≤ fc ((a : ℝ) / (S : ℝ)))
    (hcB : fc ((b : ℝ) / (S : ℝ)) ≤ (cBHi : ℝ) / (S : ℝ))
    (hlo : suLo * ((S : ℤ) * (S : ℤ)) ≤ ((S : ℤ) * (S : ℤ) + a * a) * stALo + a * cALo * (S : ℤ))
    (hhi : ((S : ℤ) * (S : ℤ) + b * b) * stBHi + b * cBHi * (S : ℤ) ≤ suHi * ((S : ℤ) * (S : ℤ))) :
    (suLo : ℝ) / (S : ℝ) ≤ fsu σ ∧ fsu σ ≤ (suHi : ℝ) / (S : ℝ) := by
  set aR : ℝ := (a : ℝ) / (S : ℝ); set bR : ℝ := (b : ℝ) / (S : ℝ)
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := sq_pos_of_pos hSR
  have hta : (S : ℝ) ^ 2 + (a : ℝ) ^ 2 = ftau aR * (S : ℝ) ^ 2 := by
    unfold ftau; dsimp [aR]; field_simp
  have htb : (S : ℝ) ^ 2 + (b : ℝ) ^ 2 = ftau bR * (S : ℝ) ^ 2 := by
    unfold ftau; dsimp [bR]; field_simp
  have haR : 0 ≤ aR := div_nonneg (by exact_mod_cast ha0) hSR.le
  have hbR : 0 ≤ bR := div_nonneg (by exact_mod_cast le_trans ha0 hab) hSR.le
  have hloR : (suLo : ℝ) * (S : ℝ) ^ 2 ≤
      ((S : ℝ) ^ 2 + (a : ℝ) ^ 2) * (stALo : ℝ) + (a : ℝ) * (cALo : ℝ) * (S : ℝ) := by
    have hcast : (suLo : ℝ) * ((S : ℝ) * (S : ℝ)) ≤
        ((S : ℝ) * (S : ℝ) + (a : ℝ) * (a : ℝ)) * (stALo : ℝ) + (a : ℝ) * (cALo : ℝ) * (S : ℝ) := by
      exact_mod_cast hlo
    linarith
  have hhiR : ((S : ℝ) ^ 2 + (b : ℝ) ^ 2) * (stBHi : ℝ) + (b : ℝ) * (cBHi : ℝ) * (S : ℝ) ≤
      (suHi : ℝ) * (S : ℝ) ^ 2 := by
    have hcast : ((S : ℝ) * (S : ℝ) + (b : ℝ) * (b : ℝ)) * (stBHi : ℝ) + (b : ℝ) * (cBHi : ℝ) * (S :
      ℝ) ≤
        (suHi : ℝ) * ((S : ℝ) * (S : ℝ)) := by exact_mod_cast hhi
    linarith
  have h1 : (suLo : ℝ) / (S : ℝ) ≤ fsu aR := by
    unfold fsu
    have hEq : ftau aR * ((stALo : ℝ) / (S : ℝ)) + aR * ((cALo : ℝ) / (S : ℝ)) =
        (((S : ℝ) ^ 2 + (a : ℝ) ^ 2) * (stALo : ℝ) + (a : ℝ) * (cALo : ℝ) * (S : ℝ)) / (S : ℝ) ^ 3
          := by
      rw [hta]; dsimp [aR]; field_simp
    have hstep : (suLo : ℝ) / (S : ℝ) ≤ ftau aR * ((stALo : ℝ) / (S : ℝ)) + aR * ((cALo : ℝ) / (S :
      ℝ)) := by
      rw [hEq, div_le_div_iff₀ hSR (pow_pos hSR 3)]; nlinarith [hS2]
    nlinarith [ftau_pos aR]
  have h2 : fsu bR ≤ (suHi : ℝ) / (S : ℝ) := by
    unfold fsu
    have hEq : ftau bR * ((stBHi : ℝ) / (S : ℝ)) + bR * ((cBHi : ℝ) / (S : ℝ)) =
        (((S : ℝ) ^ 2 + (b : ℝ) ^ 2) * (stBHi : ℝ) + (b : ℝ) * (cBHi : ℝ) * (S : ℝ)) / (S : ℝ) ^ 3
          := by
      rw [htb]; dsimp [bR]; field_simp
    have hstep : ftau bR * ((stBHi : ℝ) / (S : ℝ)) + bR * ((cBHi : ℝ) / (S : ℝ)) ≤ (suHi : ℝ) / (S :
      ℝ) := by
      rw [hEq, div_le_div_iff₀ (pow_pos hSR 3) hSR]; nlinarith [hS2]
    nlinarith [ftau_pos bR]
  exact ⟨le_trans h1 (fsu_strictMono.monotone hσ.1), le_trans (fsu_strictMono.monotone hσ.2) h2⟩

private theorem zbox_su_neg {S : ℕ} {a b stAHi stBLo cAHi cBLo suLo suHi : ℤ} {σ : ℝ}
    (hSR : (0 : ℝ) < (S : ℝ)) (ha0 : a < 0) (hb0 : b ≤ 0)
    (hσ : (a : ℝ) / (S : ℝ) ≤ σ ∧ σ ≤ (b : ℝ) / (S : ℝ))
    (hstA : Real.sqrt (ftau ((a : ℝ) / (S : ℝ))) ≤ (stAHi : ℝ) / (S : ℝ))
    (hstB : (stBLo : ℝ) / (S : ℝ) ≤ Real.sqrt (ftau ((b : ℝ) / (S : ℝ))))
    (hcA : fc ((a : ℝ) / (S : ℝ)) ≤ (cAHi : ℝ) / (S : ℝ))
    (hcB : (cBLo : ℝ) / (S : ℝ) ≤ fc ((b : ℝ) / (S : ℝ)))
    (hdenB : 0 < ((S : ℤ) * (S : ℤ) + b * b) * stBLo + (-b) * cBLo * (S : ℤ))
    (hlo : suLo * (((S : ℤ) * (S : ℤ) + a * a) * stAHi + (-a) * cAHi * (S : ℤ)) ≤
      ((S : ℤ) * (S : ℤ)) * ((S : ℤ) * (S : ℤ)))
    (hhi : ((S : ℤ) * (S : ℤ)) * ((S : ℤ) * (S : ℤ)) ≤
      suHi * (((S : ℤ) * (S : ℤ) + b * b) * stBLo + (-b) * cBLo * (S : ℤ))) :
    (suLo : ℝ) / (S : ℝ) ≤ fsu σ ∧ fsu σ ≤ (suHi : ℝ) / (S : ℝ) := by
  set aR : ℝ := (a : ℝ) / (S : ℝ); set bR : ℝ := (b : ℝ) / (S : ℝ)
  have hS3 : (0 : ℝ) < (S : ℝ) ^ 3 := pow_pos hSR 3
  have hta : (S : ℝ) ^ 2 + (a : ℝ) ^ 2 = ftau aR * (S : ℝ) ^ 2 := by
    unfold ftau; dsimp [aR]; field_simp
  have htb : (S : ℝ) ^ 2 + (b : ℝ) ^ 2 = ftau bR * (S : ℝ) ^ 2 := by
    unfold ftau; dsimp [bR]; field_simp
  have haR : aR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast ha0) hSR
  have hbR : bR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb0) hSR.le
  have hinvA : fsu aR = (ftau aR * Real.sqrt (ftau aR) + (-aR) * fc aR)⁻¹ := by
    rw [← inv_inv (fsu aR), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
  have hinvB : fsu bR = (ftau bR * Real.sqrt (ftau bR) + (-bR) * fc bR)⁻¹ := by
    rw [← inv_inv (fsu bR), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
  set numA : ℝ := ((S : ℝ) ^ 2 + (a : ℝ) ^ 2) * (stAHi : ℝ) + (-(a : ℝ)) * (cAHi : ℝ) * (S : ℝ)
  set numB : ℝ := ((S : ℝ) ^ 2 + (b : ℝ) ^ 2) * (stBLo : ℝ) + (-(b : ℝ)) * (cBLo : ℝ) * (S : ℝ)
  have hdA_pos : 0 < ftau aR * Real.sqrt (ftau aR) + (-aR) * fc aR := by
    nlinarith [ftau_pos aR, Real.sqrt_pos.mpr (ftau_pos aR), fc_pos aR]
  have hdA_le : (ftau aR * Real.sqrt (ftau aR) + (-aR) * fc aR) * (S : ℝ) ^ 3 ≤ numA := by
    have h1' : ftau aR * Real.sqrt (ftau aR) + (-aR) * fc aR ≤
        ftau aR * ((stAHi : ℝ) / (S : ℝ)) + (-aR) * ((cAHi : ℝ) / (S : ℝ)) := by
      nlinarith only [hstA, hcA, ftau_pos aR, haR]
    have hEq : (ftau aR * ((stAHi : ℝ) / (S : ℝ)) + (-aR) * ((cAHi : ℝ) / (S : ℝ))) * (S : ℝ) ^ 3 =
      numA := by
      dsimp only [numA]; rw [hta]; dsimp [aR]; field_simp
    linarith [mul_le_mul_of_nonneg_right h1' hS3.le]
  have hnumA_pos : 0 < numA := lt_of_lt_of_le (mul_pos hdA_pos hS3) hdA_le
  have hloR : (suLo : ℝ) * numA ≤ (S : ℝ) ^ 4 := by
    have hcast : (suLo : ℝ) * (((S : ℝ) * (S : ℝ) + (a : ℝ) * (a : ℝ)) * (stAHi : ℝ) +
        (-(a : ℝ)) * (cAHi : ℝ) * (S : ℝ)) ≤ ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) := by
      exact_mod_cast hlo
    dsimp only [numA]; linarith
  have h1 : (suLo : ℝ) / (S : ℝ) ≤ fsu aR := by
    rw [hinvA, div_le_iff₀ hSR, inv_mul_eq_div, le_div_iff₀ hdA_pos]
    by_cases hsu0 : (suLo : ℝ) ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hsu0 hdA_pos.le) hSR.le
    · push Not at hsu0
      have hmul : (suLo : ℝ) * (ftau aR * Real.sqrt (ftau aR) + -aR * fc aR) * (S : ℝ) ^ 3 ≤
          (S : ℝ) * (S : ℝ) ^ 3 := by
        have hstep := mul_le_mul_of_nonneg_left hdA_le hsu0.le
        have hS4 : (S : ℝ) ^ 4 = (S : ℝ) * (S : ℝ) ^ 3 := by ring
        linarith
      exact le_of_mul_le_mul_right hmul hS3
  have hnumB_pos : 0 < numB := by
    have hcast : (0 : ℝ) < ((S : ℝ) * (S : ℝ) + (b : ℝ) * (b : ℝ)) * (stBLo : ℝ) +
        (-(b : ℝ)) * (cBLo : ℝ) * (S : ℝ) := by exact_mod_cast hdenB
    dsimp only [numB]; linarith
  have hdB_ge : numB ≤ (ftau bR * Real.sqrt (ftau bR) + (-bR) * fc bR) * (S : ℝ) ^ 3 := by
    have h1' : ftau bR * ((stBLo : ℝ) / (S : ℝ)) + (-bR) * ((cBLo : ℝ) / (S : ℝ)) ≤
        ftau bR * Real.sqrt (ftau bR) + (-bR) * fc bR := by
      nlinarith only [hstB, hcB, ftau_pos bR, hbR]
    have hEq : (ftau bR * ((stBLo : ℝ) / (S : ℝ)) + (-bR) * ((cBLo : ℝ) / (S : ℝ))) * (S : ℝ) ^ 3 =
      numB := by
      dsimp only [numB]; rw [htb]; dsimp [bR]; field_simp
    linarith [mul_le_mul_of_nonneg_right h1' hS3.le]
  have hdB_pos : 0 < ftau bR * Real.sqrt (ftau bR) + (-bR) * fc bR := by
    have : 0 < (ftau bR * Real.sqrt (ftau bR) + (-bR) * fc bR) * (S : ℝ) ^ 3 :=
      lt_of_lt_of_le hnumB_pos hdB_ge
    exact pos_of_mul_pos_left this hS3.le
  have hhiR : (S : ℝ) ^ 4 ≤ (suHi : ℝ) * numB := by
    have hcast : ((S : ℝ) * (S : ℝ)) * ((S : ℝ) * (S : ℝ)) ≤
        (suHi : ℝ) * (((S : ℝ) * (S : ℝ) + (b : ℝ) * (b : ℝ)) * (stBLo : ℝ) +
        (-(b : ℝ)) * (cBLo : ℝ) * (S : ℝ)) := by exact_mod_cast hhi
    dsimp only [numB]; linarith
  have h2 : fsu bR ≤ (suHi : ℝ) / (S : ℝ) := by
    rw [hinvB, le_div_iff₀ hSR, inv_mul_eq_div, div_le_iff₀ hdB_pos]
    have hsu_pos : 0 < (suHi : ℝ) := by
      have hS4_pos : 0 < (S : ℝ) ^ 4 := pow_pos hSR 4
      nlinarith only [hhiR, hnumB_pos, hS4_pos]
    have hmul : (S : ℝ) * (S : ℝ) ^ 3 ≤
        (suHi : ℝ) * (ftau bR * Real.sqrt (ftau bR) + -bR * fc bR) * (S : ℝ) ^ 3 := by
      have hstep := mul_le_mul_of_nonneg_left hdB_ge hsu_pos.le
      have hS4 : (S : ℝ) ^ 4 = (S : ℝ) * (S : ℝ) ^ 3 := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hS3
  exact ⟨le_trans h1 (fsu_strictMono.monotone hσ.1), le_trans (fsu_strictMono.monotone hσ.2) h2⟩

theorem ferrariZBox_sound {S : ℕ} {B : FerrariZBox} {σ : ℝ}
    (hv : B.valid S = true) (hσ : B.sigIv.Mem S σ) : B.Mem S σ := by
  unfold FerrariZBox.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSZ, hab⟩, hsign⟩,
    ⟨hstALo0, hstALo, hstAHi0, hstAHi⟩⟩,
    ⟨hstBLo0, hstBLo, hstBHi0, hstBHi⟩⟩,
    ⟨hcALo0, hcALo⟩⟩, ⟨hcAHi0, hcAHi⟩⟩,
    ⟨hcBLo0, hcBLo⟩⟩, ⟨hcBHi0, hcBHi⟩⟩,
    ⟨hdrLo0, hdrLo⟩⟩, ⟨hdrHi0, hdrHi⟩⟩,
    ⟨hdcLo0, hdcLo⟩⟩, ⟨hdcHi0, hdcHi⟩⟩, hsu_chk⟩
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSZ
  have hstA := zbox_sqrt_tau_bounds hSR hstALo0 hstALo hstAHi0 hstAHi
  have hstB := zbox_sqrt_tau_bounds hSR hstBLo0 hstBLo hstBHi0 hstBHi
  have hcA := zbox_fc_bounds hSR hcALo0 hcALo hcAHi0 hcAHi
  have hcB := zbox_fc_bounds hSR hcBLo0 hcBLo hcBHi0 hcBHi
  have hta : (((S : ℤ) * (S : ℤ) + B.a * B.a : ℤ) : ℝ) = ftau ((B.a : ℝ) / (S : ℝ)) * (S : ℝ) ^ 2 :=
    by
    unfold ftau; push_cast; field_simp
  have htb : (((S : ℤ) * (S : ℤ) + B.b * B.b : ℤ) : ℝ) = ftau ((B.b : ℝ) / (S : ℝ)) * (S : ℝ) ^ 2 :=
    by
    unfold ftau; push_cast; field_simp
  unfold FerrariZBox.Mem FerrariZBox.tauIv FerrariZBox.cIv FerrariZBox.suIv
    FerrariZBox.drIv FerrariZBox.dcIv
  by_cases ha0 : 0 ≤ B.a
  · simp only [ha0, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hdrLo hdrHi hdcLo hdcHi hsu_chk ⊢
    have hsu := zbox_su_nonneg hSR ha0 hab hσ hstA.1 hstB.2 hcA.1 hcB.2 hsu_chk.1 hsu_chk.2
    have hrad := zbox_rad_mono hSZ hSR (div_nonneg (by exact_mod_cast ha0) hSR.le) hσ.1 hσ.2
      hta htb hcA.1 hcB.2 hdrLo0 hdrHi0 hdcLo0 hdcHi0 hdrLo hdrHi hdcLo hdcHi
    rcases hrad with ⟨ht1, ht2, hc1, hc2, hdr1, hdr2, hdc1, hdc2⟩
    exact ⟨hσ, ⟨ht1, ht2⟩, ⟨hc1, hc2⟩, hsu, ⟨hdr1, hdr2⟩, ⟨hdc1, hdc2⟩⟩
  · simp only [ha0, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at hdrLo hdrHi hdcLo hdcHi hsu_chk ⊢
    have hb0 : B.b ≤ 0 := hsign.resolve_left ha0
    have hsu := zbox_su_neg hSR (lt_of_not_ge ha0) hb0 hσ hstA.2 hstB.1 hcA.2 hcB.1
      hsu_chk.1.1 hsu_chk.1.2 hsu_chk.2
    have hnb : 0 ≤ -((B.b : ℝ) / (S : ℝ)) := by
      have : (B.b : ℝ) / (S : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb0)
        hSR.le
      linarith
    have hσ' : (B.a : ℝ) / (S : ℝ) ≤ σ ∧ σ ≤ (B.b : ℝ) / (S : ℝ) := hσ
    have hrad := zbox_rad_mono (u := -((B.b : ℝ) / (S : ℝ))) (v := -((B.a : ℝ) / (S : ℝ))) (x := -σ)
      hSZ hSR hnb (by linarith [hσ'.2]) (by linarith [hσ'.1])
      (by rw [ftau_neg]; exact htb) (by rw [ftau_neg]; exact hta)
      (by rw [fc_neg]; exact hcB.1) (by rw [fc_neg]; exact hcA.2)
      hdrLo0 hdrHi0 hdcLo0 hdcHi0 hdrLo hdrHi hdcLo hdcHi
    rcases hrad with ⟨ht1, ht2, hc1, hc2, hdr1, hdr2, hdc1, hdc2⟩
    rw [ftau_neg] at ht1 ht2
    rw [fc_neg] at hc1 hc2
    rw [fdr_neg] at hdr1 hdr2
    rw [fdc_neg] at hdc1 hdc2
    exact ⟨hσ, ⟨ht1, ht2⟩, ⟨hc1, hc2⟩, hsu, ⟨hdr1, hdr2⟩, ⟨hdc1, hdc2⟩⟩

/-- Heuristic (untrusted) builder of a `FerrariZBox` on `[a/S, b/S]`, certified by
`FerrariZBox.valid`. -/
def mkFerrariZBox (S : ℕ) (a b : ℤ) : FerrariZBox :=
  let Sz : ℤ := (S : ℤ); let S2 := Sz * Sz; let S4 := S2 * S2
  let ta2 := S2 + a * a; let tb2 := S2 + b * b
  let stALo : ℤ := (isqrtBits ta2.toNat 24 0 : ℤ); let stAHi := stALo + 1
  let stBLo : ℤ := (isqrtBits tb2.toNat 24 0 : ℤ); let stBHi := stBLo + 1
  let cALo : ℤ := (isqrtBits ((ta2 * ta2 + ta2 * S2 + S4) / S2).toNat 28 0 : ℤ); let cAHi := cALo +
    1
  let cBLo : ℤ := (isqrtBits ((tb2 * tb2 + tb2 * S2 + S4) / S2).toNat 28 0 : ℤ); let cBHi := cBLo +
    1
  let tLo2 := if 0 ≤ a then ta2 else tb2
  let tHi2 := if 0 ≤ a then tb2 else ta2
  let cLo := if 0 ≤ a then cALo else cBLo
  let cHi := if 0 ≤ a then cBHi else cAHi
  let drLo : ℤ := (isqrtBits (max 0 (2 * cLo * Sz - tLo2 - 2 * S2)).toNat 24 0 : ℤ)
  let drHi : ℤ := (isqrtBits (max 0 (2 * cHi * Sz - tHi2 - 2 * S2)).toNat 24 0 : ℤ) + 1
  let dcLo : ℤ := (isqrtBits (max 0 (2 * cLo * Sz + tLo2 + 2 * S2)).toNat 24 0 : ℤ)
  let dcHi : ℤ := (isqrtBits (max 0 (2 * cHi * Sz + tHi2 + 2 * S2)).toNat 24 0 : ℤ) + 1
  let suLo : ℤ :=
    if 0 ≤ a then zDivLo (ta2 * stALo + a * cALo * Sz) S2
    else zDivLo S4 (ta2 * stAHi + (-a) * cAHi * Sz)
  let suHi : ℤ :=
    if 0 ≤ a then zDivHi (tb2 * stBHi + b * cBHi * Sz) S2
    else zDivHi S4 (tb2 * stBLo + (-b) * cBLo * Sz)
  ⟨a, b, stALo, stAHi, stBLo, stBHi, cALo, cAHi, cBLo, cBHi, suLo, suHi, drLo, drHi, dcLo, dcHi⟩

/-- Uniform integer-grid checker over `[lo/S, (lo + count * step)/S]`. -/
def checkZRange (S : ℕ) (lo step : ℤ) (count : ℕ) (P : FerrariZBox → Bool) : Bool :=
  (List.range count).all fun i =>
    let a := lo + step * (i : ℤ)
    let b := lo + step * ((i + 1 : ℕ) : ℤ)
    let B := mkFerrariZBox S a b
    B.valid S && P B

theorem checkZRange_sound {S count : ℕ} {lo step : ℤ} {P : FerrariZBox → Bool}
    (hS : 0 < S) (hcnt : 0 < count) (hstep : 0 < step)
    (hcheck : checkZRange S lo step count P = true)
    {σ : ℝ} (hσ : (lo : ℝ) / (S : ℝ) ≤ σ ∧ σ ≤ ((lo + step * (count : ℤ) : ℤ) : ℝ) / (S : ℝ)) :
    ∃ B : FerrariZBox, B.Mem S σ ∧ P B = true := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hstR : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep
  have hlo_le : (lo : ℝ) ≤ σ * (S : ℝ) := (div_le_iff₀ hSR).mp hσ.1
  have hhi_ge : σ * (S : ℝ) ≤ (lo : ℝ) + (step : ℝ) * (count : ℝ) := by
    have h1 := (le_div_iff₀ hSR).mp hσ.2; push_cast at h1; linarith
  let idx : ℕ := min (count - 1) (Nat.floor ((σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ)))
  have hidx_lt : idx < count := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hcnt zero_lt_one)
  have hall := (List.all_eq_true.mp hcheck) idx (List.mem_range.mpr hidx_lt)
  simp only [Bool.and_eq_true] at hall
  set a : ℤ := lo + step * (idx : ℤ)
  set b : ℤ := lo + step * ((idx + 1 : ℕ) : ℤ)
  have hnonneg : 0 ≤ (σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ) :=
    div_nonneg (by linarith) hstR.le
  have ha_le : (a : ℝ) / (S : ℝ) ≤ σ := by
    have h1 : (idx : ℝ) ≤ (σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ) :=
      le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le hnonneg)
    rw [le_div_iff₀ hstR] at h1
    rw [div_le_iff₀ hSR]; push_cast [a]; linarith
  have hb_ge : σ ≤ (b : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ hSR]; push_cast [b]
    by_cases hmin : Nat.floor ((σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ)) ≤ count - 1
    · have hidx_eq : idx = Nat.floor ((σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ)) := min_eq_right hmin
      have h1 : (σ * (S : ℝ) - (lo : ℝ)) / (step : ℝ) < ((idx + 1 : ℕ) : ℝ) := by
        rw [hidx_eq]; push_cast; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hstR] at h1; push_cast at h1; linarith
    · have hidx_eq : idx = count - 1 := min_eq_left (le_of_not_ge hmin)
      have hsucc : (idx : ℝ) + 1 = (count : ℝ) := by
        have : idx + 1 = count := by lia
        exact_mod_cast this
      nlinarith
  exact ⟨mkFerrariZBox S a b, ferrariZBox_sound hall.1 ⟨ha_le, hb_ge⟩, hall.2⟩

end RealRooted.BigDescents132.Lee
