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

import Mathlib.Analysis.Complex.CauchyIntegral
public import RealRooted.CombinatorialExamples.BigDescents132.Branches

/-!
# Cauchy for big-descents polynomials

The exact two-cut contour identity and its oscillatory main term.

We use Mathlib’s rectangular Cauchy theorem on four rotated slit rectangles.
This specializes the contour argument directly to the chosen principal branches.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology MeasureTheory Set

/-! ### 5. Removable Singularity at `z = 1/s` & 4-Rectangle Log-Plane Cauchy–Goursat -/

private theorem plin_at_inv_s (σ : ℝ) :
    plin (((fs σ)⁻¹ : ℝ) : ℂ) (fs σ) = ((fu σ / fs σ : ℝ) : ℂ) := by
  unfold plin
  have hsne : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
  have hfu : (fu σ : ℂ) = (fs σ : ℂ) - 1 := by unfold fs; push_cast; ring
  push_cast; rw [hfu]; field_simp [hsne]; ring

private theorem continuousAt_cpow_half_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (h : 0 ≤ (f z).re ∨ (f z).im ≠ 0) : ContinuousAt (fun w => (f w) ^ ((1 : ℂ) / 2)) z :=
  (Complex.continuousAt_cpow_const_of_re_pos h (by norm_num)).comp hf

private theorem continuousAt_sqrtUpper_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (h : 0 ≤ (f z).im) : ContinuousAt (fun w => sqrtUpper (f w)) z :=
  (continuousAt_sqrtUpper h).comp hf

private theorem continuousAt_sqrtLower_comp {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (h : (f z).im ≤ 0) : ContinuousAt (fun w => sqrtLower (f w)) z :=
  (continuousAt_sqrtLower h).comp hf

private theorem differentiableAt_sqrtUpper_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (h : 0 < (f z).im) : DifferentiableAt ℂ (fun w => sqrtUpper (f w)) z :=
  (differentiableAt_sqrtUpper h).comp z hf

private theorem differentiableAt_sqrtLower_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (h : (f z).im < 0) : DifferentiableAt ℂ (fun w => sqrtLower (f w)) z :=
  (differentiableAt_sqrtLower h).comp z hf

private theorem continuousAt_one_sub_div (a z : ℂ) :
    ContinuousAt (fun w : ℂ => 1 - w / a) z :=
  continuousAt_const.sub (continuousAt_id.div_const a)

private theorem differentiableAt_one_sub_div (a z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => 1 - w / a) z :=
  (differentiableAt_const _).sub (differentiableAt_id.div_const a)

private theorem SD2_SD3_at_inv_s (σ : ℝ) :
    sD2 σ (((fs σ)⁻¹ : ℝ) : ℂ) = ((fu σ / fs σ : ℝ) : ℂ) ∧
    sD3 σ (((fs σ)⁻¹ : ℝ) : ℂ) = ((fu σ / fs σ : ℝ) : ℂ) ∧
    ContinuousAt (sD2 σ) (((fs σ)⁻¹ : ℝ) : ℂ) ∧
    ContinuousAt (sD3 σ) (((fs σ)⁻¹ : ℝ) : ℂ) := by
  set z : ℂ := (((fs σ)⁻¹ : ℝ) : ℂ)
  set fp : ℂ := 1 - z / fzc σ
  set fm : ℂ := 1 - z / starRingEnd ℂ (fzc σ)
  have hfp_im : 0 < fp.im := by
    have hEq : fp = 1 - ((fs σ)⁻¹ : ℝ) * fzcInv σ := by
      dsimp only [fp, z]; unfold fzc; rw [div_eq_mul_inv, inv_inv]
    rw [hEq]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have him : (fzcInv σ).im = -(fsu σ * fdc σ) := rfl
    rw [him]
    have hpos : 0 < (fs σ)⁻¹ * (fsu σ * fdc σ) :=
      mul_pos (inv_pos.mpr (fs_pos σ)) (mul_pos (fsu_pos σ) (fdc_pos σ))
    linarith
  have hfm_conj : fm = starRingEnd ℂ fp := by
    dsimp only [fm, fp, z]; simp only [map_sub, map_one, map_div₀, Complex.conj_ofReal]
  have hfm_im : fm.im < 0 := by rw [hfm_conj, Complex.conj_im]; linarith
  have hf1_eq : 1 - z / (fr1 σ : ℂ) = ((1 - (fs σ)⁻¹ / fr1 σ : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; rfl
  have hf2_eq : 1 - z / (fr2 σ : ℂ) = ((1 - (fs σ)⁻¹ / fr2 σ : ℝ) : ℂ) := by
    dsimp only [z]; push_cast; rfl
  have hf1_pos : 0 < 1 - (fs σ)⁻¹ / fr1 σ := by
    have h := inv_fs_lt_fr1 σ; rw [sub_pos, div_lt_one (fr1_pos σ)]; exact h
  have hf2_pos : 0 < 1 - (fs σ)⁻¹ / fr2 σ := by
    have h := lt_trans (inv_fs_lt_fr1 σ) (fr1_lt_fr2 σ); rw [sub_pos, div_lt_one (fr2_pos σ)]; exact
      h
  have hprod_pm : fp ^ ((1 : ℂ) / 2) * fm ^ ((1 : ℂ) / 2) = (‖fp‖ : ℂ) := by
    have harg_ne : fp.arg ≠ Real.pi := by
      have h2 : fp.arg < Real.pi := by
        rcases lt_or_eq_of_le (Complex.arg_le_pi fp) with h | h
        · exact h
        · exfalso; have hs := Complex.sin_arg fp; rw [h, Real.sin_pi] at hs
          have hne : fp ≠ 0 := by
            intro h0; rw [h0, Complex.zero_im] at hfp_im; exact lt_irrefl 0 hfp_im
          linarith [div_pos hfp_im (norm_pos_iff.mpr hne)]
      exact h2.ne
    have hcc := Complex.cpow_conj fp ((1 : ℂ) / 2) harg_ne
    have hc12 : starRingEnd ℂ ((1 : ℂ) / 2) = ((1 : ℂ) / 2) := by rw [map_div₀, map_one, map_ofNat]
    rw [hc12, ← hfm_conj] at hcc
    have hconj_m : fm ^ ((1 : ℂ) / 2) = starRingEnd ℂ (fp ^ ((1 : ℂ) / 2)) := by
      have := congrArg (starRingEnd ℂ) hcc; simpa using this.symm
    rw [hconj_m, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cpow_half,
      Real.sq_sqrt (norm_nonneg fp)]
  have hSD2_eq_SD3 : sD2 σ z = sD3 σ z := by
    unfold sD2 sD3
    rw [show 1 - z / fzc σ = fp from rfl, show 1 - z / starRingEnd ℂ (fzc σ) = fm from rfl,
      sqrtLower_eq_cpow_of_im_neg hfm_im, sqrtUpper_eq_cpow_of_im_pos hfp_im,
      hf1_eq, hf2_eq, sqrtUpper_ofReal_nonneg hf1_pos.le, sqrtUpper_ofReal_nonneg hf2_pos.le,
      sqrtLower_ofReal_nonneg hf1_pos.le, sqrtLower_ofReal_nonneg hf2_pos.le]
  have hSD2_val : sD2 σ z = ((‖fp‖ * Real.sqrt (1 - (fs σ)⁻¹ / fr1 σ) * Real.sqrt (1 - (fs σ)⁻¹ /
    fr2 σ) : ℝ) : ℂ) := by
    unfold sD2
    rw [show 1 - z / fzc σ = fp from rfl, show 1 - z / starRingEnd ℂ (fzc σ) = fm from rfl,
      sqrtLower_eq_cpow_of_im_neg hfm_im, hprod_pm, hf1_eq, hf2_eq,
      sqrtUpper_ofReal_nonneg hf1_pos.le, sqrtUpper_ofReal_nonneg hf2_pos.le]
    push_cast; rfl
  set r : ℝ := ‖fp‖ * Real.sqrt (1 - (fs σ)⁻¹ / fr1 σ) * Real.sqrt (1 - (fs σ)⁻¹ / fr2 σ)
  have hr_pos : 0 < r := by
    have hfp_ne : fp ≠ 0 := by intro h; rw [h, Complex.zero_im] at hfp_im; exact lt_irrefl 0 hfp_im
    exact mul_pos (mul_pos (norm_pos_iff.mpr hfp_ne) (Real.sqrt_pos.mpr hf1_pos)) (Real.sqrt_pos.mpr
      hf2_pos)
  have hr_sq : r ^ 2 = (fu σ / fs σ) ^ 2 := by
    have hC : ((r : ℂ)) ^ 2 = (((fu σ / fs σ : ℝ) : ℂ)) ^ 2 := by
      rw [← hSD2_val, SD2_sq]
      have hD := delta_sub_plin_sq z (fs σ)
      have h1sz : 1 - (fs σ : ℂ) * z = 0 := by
        dsimp only [z]; rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (fs_pos
          σ).ne'), sub_self]
      rw [h1sz, mul_zero, zero_mul, sub_eq_zero] at hD
      rw [hD, plin_at_inv_s]
    exact_mod_cast hC
  have hr_eq : r = fu σ / fs σ := by
    have hpos2 : 0 < fu σ / fs σ := div_pos (fu_pos σ) (fs_pos σ)
    nlinarith only [hr_sq, hr_pos, hpos2]
  have hSD2_final : sD2 σ z = ((fu σ / fs σ : ℝ) : ℂ) := by rw [hSD2_val, hr_eq]
  have hSD3_final : sD3 σ z = ((fu σ / fs σ : ℝ) : ℂ) := by rw [← hSD2_eq_SD3, hSD2_final]
  have hf1_im : (1 - z / (fr1 σ : ℂ)).im = 0 := by rw [hf1_eq, Complex.ofReal_im]
  have hf2_im : (1 - z / (fr2 σ : ℂ)).im = 0 := by rw [hf2_eq, Complex.ofReal_im]
  have hcont_SD2 : ContinuousAt (sD2 σ) z := by
    unfold sD2
    refine (((continuousAt_cpow_half_comp (continuousAt_one_sub_div _ z) (Or.inr hfp_im.ne')).mul
      (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ z) hfm_im.le)).mul
      (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ z) hf1_im.ge)).mul
      (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ z) hf2_im.ge)
  have hcont_SD3 : ContinuousAt (sD3 σ) z := by
    unfold sD3
    refine (((continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ z) hfp_im.le).mul
      (continuousAt_cpow_half_comp (continuousAt_one_sub_div _ z) (Or.inr hfm_im.ne))).mul
      (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ z) hf1_im.le)).mul
      (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ z) hf2_im.le)
  exact ⟨hSD2_final, hSD3_final, hcont_SD2, hcont_SD3⟩

private theorem continuousAt_Brect_of_ne {SD : ℂ → ℂ} {σ : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzs : z ≠ (((fs σ)⁻¹ : ℝ) : ℂ)) (hSD : ContinuousAt SD z) :
    ContinuousAt (brect SD σ) z := by
  have h1sz : 1 - (fs σ : ℂ) * z ≠ 0 := by
    intro h; apply hzs
    have hsC : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
    rw [Complex.ofReal_inv]
    have : (fs σ : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    calc z = (fs σ : ℂ)⁻¹ * ((fs σ : ℂ) * z) := by rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
      _ = (fs σ : ℂ)⁻¹ := by rw [this, mul_one]
  have hden : 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'))
      hz0) h1sz
  have hPlin : ContinuousAt (fun w : ℂ => plin w (fs σ)) z := by
    unfold plin; exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
      (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hquot : ContinuousAt (fun w : ℂ => (SD w - plin w (fs σ)) / (2 * (fu σ : ℂ) * w * (1 - (fs σ
    : ℂ) * w))) z :=
    (hSD.sub hPlin).div
      (((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub (continuousAt_const.mul
        continuousAt_id))))
      hden
  refine hquot.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hzs] with w hw
  unfold brect; simp only [hw, ↓reduceIte]

private theorem continuousAt_Brect_at_inv_s {SD : ℂ → ℂ} {σ : ℝ}
    (hsq : ∀ w : ℂ, (SD w) ^ 2 = delta w (fs σ))
    (hval : SD (((fs σ)⁻¹ : ℝ) : ℂ) = ((fu σ / fs σ : ℝ) : ℂ))
    (hSD : ContinuousAt SD (((fs σ)⁻¹ : ℝ) : ℂ)) :
    ContinuousAt (brect SD σ) (((fs σ)⁻¹ : ℝ) : ℂ) := by
  set z0 : ℂ := (((fs σ)⁻¹ : ℝ) : ℂ)
  have hPlin_cont : ContinuousAt (fun w : ℂ => plin w (fs σ)) z0 := by
    unfold plin; exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
      (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hsum_cont : ContinuousAt (fun w : ℂ => SD w + plin w (fs σ)) z0 := hSD.add hPlin_cont
  have hsum_val : SD z0 + plin z0 (fs σ) = ((2 * fu σ / fs σ : ℝ) : ℂ) := by
    rw [hval, plin_at_inv_s]; push_cast; ring
  have hsum_ne : SD z0 + plin z0 (fs σ) ≠ 0 := by
    rw [hsum_val]; exact Complex.ofReal_ne_zero.mpr (div_pos (by linarith [fu_pos σ]) (fs_pos
      σ)).ne'
  have hrat_cont : ContinuousAt
      (fun w : ℂ => 2 * ((fs σ : ℂ) ^ 2 * w ^ 2 - (fs σ : ℂ) * w + 1) / (SD w + plin w (fs σ))) z0
        := by
    have hnum : ContinuousAt (fun w : ℂ => 2 * ((fs σ : ℂ) ^ 2 * w ^ 2 - (fs σ : ℂ) * w + 1)) z0 :=
      by
      refine continuousAt_const.mul (((continuousAt_const.mul (continuousAt_id.pow 2)).sub
        (continuousAt_const.mul continuousAt_id)).add continuousAt_const)
    exact hnum.div hsum_cont hsum_ne
  have hne_nhds : ∀ᶠ w in 𝓝 z0, SD w + plin w (fs σ) ≠ 0 :=
    hsum_cont.eventually_ne hsum_ne
  have hne0_nhds : ∀ᶠ w in 𝓝 z0, w ≠ 0 :=
    isOpen_ne.mem_nhds (Complex.ofReal_ne_zero.mpr (inv_pos.mpr (fs_pos σ)).ne')
  refine hrat_cont.congr ?_
  filter_upwards [hne_nhds, hne0_nhds] with w hsw hw0
  by_cases hws : w = z0
  · subst hws; unfold brect; simp only [z0, ↓reduceIte, hsum_val]
    have hsne : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
    have hune : (fu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'
    push_cast; field_simp [hsne, hune]; ring
  · unfold brect; have hws' : w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := hws
    simp only [hws', ↓reduceIte]
    have h1sw : 1 - (fs σ : ℂ) * w ≠ 0 := by
      intro h; apply hws
      have hsC : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
      dsimp only [z0]; rw [Complex.ofReal_inv]
      have : (fs σ : ℂ) * w = 1 := (sub_eq_zero.mp h).symm
      calc w = (fs σ : ℂ)⁻¹ * ((fs σ : ℂ) * w) := by rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
        _ = (fs σ : ℂ)⁻¹ := by rw [this, mul_one]
    have hden : 2 * (fu σ : ℂ) * w * (1 - (fs σ : ℂ) * w) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos
        σ).ne')) hw0) h1sw
    rw [div_eq_div_iff hsw hden]
    have hD := delta_sub_plin_sq w (fs σ)
    have hsm1 : (fs σ : ℂ) - 1 = (fu σ : ℂ) := by unfold fs; push_cast; ring
    rw [hsm1, ← hsq w] at hD
    linear_combination -hD

private theorem exp_div_fzc_eq (σ u v : ℝ) :
    Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / fzc σ =
      ((Real.exp u / fR σ : ℝ) : ℂ) * Complex.exp (((v - fth σ : ℝ) : ℂ) * Complex.I) := by
  rw [fzc_polar, Complex.exp_add, ← Complex.ofReal_exp, div_eq_mul_inv, mul_inv,
    ← Complex.exp_neg, ← Complex.ofReal_inv]
  have h1 : (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
      (((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp (-((fth σ : ℂ) * Complex.I)) =
      ((Real.exp u / fR σ : ℝ) : ℂ) *
        (Complex.exp ((v : ℂ) * Complex.I) * Complex.exp (-((fth σ : ℂ) * Complex.I))) := by
    push_cast; ring
  have hre : (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
      ((((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp (-((fth σ : ℂ) * Complex.I))) =
      (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
        (((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp (-((fth σ : ℂ) * Complex.I)) := by ring
  rw [hre, h1, ← Complex.exp_add]
  congr 2; push_cast; ring

private theorem exp_div_conj_fzc_eq (σ u v : ℝ) :
    Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / starRingEnd ℂ (fzc σ) =
      ((Real.exp u / fR σ : ℝ) : ℂ) * Complex.exp (((v + fth σ : ℝ) : ℂ) * Complex.I) := by
  have hconj : starRingEnd ℂ (fzc σ) = (fR σ : ℂ) * Complex.exp (-((fth σ : ℂ) * Complex.I)) := by
    rw [fzc_polar, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  rw [hconj, Complex.exp_add, ← Complex.ofReal_exp, div_eq_mul_inv, mul_inv,
    ← Complex.exp_neg, neg_neg, ← Complex.ofReal_inv]
  have h1 : (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
      (((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp ((fth σ : ℂ) * Complex.I) =
      ((Real.exp u / fR σ : ℝ) : ℂ) *
        (Complex.exp ((v : ℂ) * Complex.I) * Complex.exp ((fth σ : ℂ) * Complex.I)) := by
    push_cast; ring
  have hre : (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
      ((((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp ((fth σ : ℂ) * Complex.I)) =
      (Real.exp u : ℂ) * Complex.exp ((v : ℂ) * Complex.I) *
        (((fR σ)⁻¹ : ℝ) : ℂ) * Complex.exp ((fth σ : ℂ) * Complex.I) := by ring
  rw [hre, h1, ← Complex.exp_add]
  congr 2; push_cast; ring

private theorem one_sub_exp_div_fzc_re_im (σ u v : ℝ) :
    (1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / fzc σ).re =
      1 - (Real.exp u / fR σ) * Real.cos (v - fth σ) ∧
    (1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / fzc σ).im =
      -(Real.exp u / fR σ) * Real.sin (v - fth σ) := by
  rw [exp_div_fzc_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private theorem one_sub_exp_div_conj_fzc_re_im (σ u v : ℝ) :
    (1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / starRingEnd ℂ (fzc σ)).re =
      1 - (Real.exp u / fR σ) * Real.cos (v + fth σ) ∧
    (1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / starRingEnd ℂ (fzc σ)).im =
      -(Real.exp u / fR σ) * Real.sin (v + fth σ) := by
  rw [exp_div_conj_fzc_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private theorem one_sub_exp_div_real_im (r u v : ℝ) :
    (1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / (r : ℂ)).im =
      -(Real.exp u / r) * Real.sin v := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, mul_div_right_comm, ← Complex.ofReal_div]
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private theorem one_sub_exp_div_fzc_slit {σ u v : ℝ} (hv1 : -Real.pi ≤ v) (hv2 : v ≤ 0) :
    1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / fzc σ ∈ Complex.slitPlane := by
  have hm := fth_mem_Ioo σ
  have hri := one_sub_exp_div_fzc_re_im σ u v
  have hpos : 0 < Real.exp u / fR σ := div_pos (Real.exp_pos u) (fR_pos σ)
  rw [Complex.mem_slitPlane_iff]
  rcases lt_trichotomy (v - fth σ) (-Real.pi) with hlt | heq | hgt
  · right; rw [hri.2]
    have hsin : 0 < Real.sin (v - fth σ) := by
      rw [← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hsin).ne
  · left; rw [hri.1, heq, Real.cos_neg, Real.cos_pi]; linarith
  · right; rw [hri.2]
    have hsin : Real.sin (v - fth σ) < 0 := by
      rw [← neg_neg (v - fth σ), Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpos) hsin).ne'

private theorem one_sub_exp_div_conj_fzc_slit {σ u v : ℝ} (hv1 : 0 ≤ v) (hv2 : v ≤ Real.pi) :
    1 - Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane :=
      by
  have hm := fth_mem_Ioo σ
  have hri := one_sub_exp_div_conj_fzc_re_im σ u v
  have hpos : 0 < Real.exp u / fR σ := div_pos (Real.exp_pos u) (fR_pos σ)
  rw [Complex.mem_slitPlane_iff]
  rcases lt_trichotomy (v + fth σ) Real.pi with hlt | heq | hgt
  · right; rw [hri.2]
    have hsin : 0 < Real.sin (v + fth σ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) hsin).ne
  · left; rw [hri.1, heq, Real.cos_pi]; linarith
  · right; rw [hri.2]
    have hsin : Real.sin (v + fth σ) < 0 := by
      have hsub : v + fth σ = (v + fth σ - Real.pi) + Real.pi := by ring
      rw [hsub, Real.sin_add_pi, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpos) hsin).ne'

private theorem exp_ne_inv_s_of_ne_zero {σ u v : ℝ} (hv1 : -Real.pi ≤ v) (hv2 : v ≤ Real.pi) (hv0 :
  v ≠ 0) :
    Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
  intro h
  have hre_im : Complex.exp ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((Real.exp u * Real.cos v : ℝ) : ℂ) + ((Real.exp u * Real.sin v : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ←
      Complex.ofReal_sin]
    push_cast; ring
  by_cases hpi : v = Real.pi ∨ v = -Real.pi
  · have hre := congrArg Complex.re h
    rw [hre_im] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im] at hre
    rcases hpi with rfl | rfl
    · rw [Real.cos_pi] at hre; linarith [Real.exp_pos u, inv_pos.mpr (fs_pos σ)]
    · rw [Real.cos_neg, Real.cos_pi] at hre; linarith [Real.exp_pos u, inv_pos.mpr (fs_pos σ)]
  · push Not at hpi
    have him := congrArg Complex.im h
    rw [hre_im] at him
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at him
    rcases lt_or_gt_of_ne hv0 with hlt | hgt
    · have hsin : Real.sin v < 0 := by
        rw [← neg_neg v, Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [lt_of_le_of_ne hv1 (Ne.symm
          hpi.2)])
      linarith [mul_neg_of_pos_of_neg (Real.exp_pos u) hsin]
    · have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hgt (lt_of_le_of_ne hv2 hpi.1)
      linarith [mul_pos (Real.exp_pos u) hsin]

private theorem differentiableAt_Brect_of_SD {SD : ℂ → ℂ} {σ : ℝ} {z : ℂ}
    (hz0 : z ≠ 0) (hzs : z ≠ (((fs σ)⁻¹ : ℝ) : ℂ)) (hSD : DifferentiableAt ℂ SD z) :
    DifferentiableAt ℂ (brect SD σ) z := by
  have h1sz : 1 - (fs σ : ℂ) * z ≠ 0 := by
    intro h; apply hzs
    have hsC : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
    rw [Complex.ofReal_inv]
    have : (fs σ : ℂ) * z = 1 := (sub_eq_zero.mp h).symm
    calc z = (fs σ : ℂ)⁻¹ * ((fs σ : ℂ) * z) := by rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
      _ = (fs σ : ℂ)⁻¹ := by rw [this, mul_one]
  have hden : 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'))
      hz0) h1sz
  have hPlin : DifferentiableAt ℂ (fun w : ℂ => plin w (fs σ)) z := by
    unfold plin; exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
      differentiableAt_id)).add
      ((differentiableAt_const _).mul (differentiableAt_id.pow 2))
  have hquot : DifferentiableAt ℂ
      (fun w : ℂ => (SD w - plin w (fs σ)) / (2 * (fu σ : ℂ) * w * (1 - (fs σ : ℂ) * w))) z :=
    (hSD.sub hPlin).div
      ((((differentiableAt_const _).mul differentiableAt_id).mul
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)))) hden
  refine hquot.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hzs] with w hw
  unfold brect; simp only [hw, ↓reduceIte]

private theorem rect_cauchy_of_SD {SD : ℂ → ℂ} (σ : ℝ) (n : ℕ) {a b y₁ y₂ : ℝ}
    (hab : a ≤ b) (hy : y₁ ≤ y₂)
    (hcont : ∀ w : ℂ, w.re ∈ Icc a b → w.im ∈ Icc y₁ y₂ → ContinuousAt (brect SD σ) (Complex.exp w))
    (hdiff : ∀ w : ℂ, w.re ∈ Ioo a b → w.im ∈ Ioo y₁ y₂ → DifferentiableAt ℂ (brect SD σ)
      (Complex.exp w)) :
    let F : ℂ → ℂ := fun w => brect SD σ (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
    (∫ x : ℝ in a..b, F ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + (y₂ : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in y₁..y₂, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in y₁..y₂, F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  intro F
  let z0 : ℂ := ⟨a, y₁⟩
  let w0 : ℂ := ⟨b, y₂⟩
  have hz_re : z0.re = a := rfl; have hz_im : z0.im = y₁ := rfl
  have hw_re : w0.re = b := rfl; have hw_im : w0.im = y₂ := rfl
  have hHc : ContinuousOn F (uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im) := by
    intro w hw
    rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le hab, Set.uIcc_of_le hy] at hw
    have h1 := (hcont w hw.1 hw.2).comp Complex.continuous_exp.continuousAt
    have h2 : ContinuousAt (fun p : ℂ => Complex.exp (-(n : ℂ) * p)) w :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)
    exact (h1.mul h2).continuousWithinAt
  have hHd : DifferentiableOn ℂ F
      (Ioo (min z0.re w0.re) (max z0.re w0.re) ×ℂ Ioo (min z0.im w0.im) (max z0.im w0.im)) := by
    intro w hw
    rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, min_eq_left hab, max_eq_right hab,
      min_eq_left hy, max_eq_right hy] at hw
    have h1 := (hdiff w hw.1 hw.2).comp w (Complex.differentiableAt_exp)
    have h2 : DifferentiableAt ℂ (fun p : ℂ => Complex.exp (-(n : ℂ) * p)) w :=
      Complex.differentiableAt_exp.comp w ((differentiableAt_const _).mul differentiableAt_id)
    exact (h1.mul h2).differentiableWithinAt
  simpa [hz_re, hz_im, hw_re, hw_im] using
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z0 w0 hHc hHd

private theorem rect1_cauchy (σ : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    let F : ℂ → ℂ := fun w => brect (sD1 σ) σ (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-Real.pi)..(-fth σ), F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-Real.pi)..(-fth σ), F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hm := fth_mem_Ioo σ
  refine rect_cauchy_of_SD σ n hab (by linarith [Real.pi_pos]) ?_ ?_
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero hw.1 (by linarith [hw.2, hm.1, Real.pi_pos]) (by
        linarith [hw.2, hm.1])
    refine continuousAt_Brect_of_ne (Complex.exp_ne_zero w) hne ?_
    unfold sD1
    have hslit : 1 - Complex.exp w / fzc σ ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_fzc_slit hw.1 (by linarith [hw.2, hm.1])
    have him_m : 0 ≤ (1 - Complex.exp w / starRingEnd ℂ (fzc σ)).im := by
      rw [hw_eq, (one_sub_exp_div_conj_fzc_re_im σ w.re w.im).2]
      have hsin : Real.sin (w.im + fth σ) ≤ 0 := by
        rw [← neg_neg (w.im + fth σ), Real.sin_neg, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.2]) (by linarith [hw.1, hm.1])
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos σ)).le)
        hsin
    have him_r : ∀ r : ℝ, 0 < r → 0 ≤ (1 - Complex.exp w / (r : ℂ)).im := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : Real.sin w.im ≤ 0 := by
        rw [← neg_neg w.im, Real.sin_neg, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.2, hm.1]) (by linarith [hw.1])
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le) hsin
    have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fzc σ) (Complex.exp w))
      ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
    exact ((hc1.mul (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) him_m)).mul
      (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
      (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero hw.1.le (by linarith [hw.2, hm.1, Real.pi_pos]) (by
        linarith [hw.2, hm.1])
    refine differentiableAt_Brect_of_SD (Complex.exp_ne_zero w) hne ?_
    unfold sD1
    have hslit : 1 - Complex.exp w / fzc σ ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_fzc_slit hw.1.le (by linarith [hw.2, hm.1])
    have him_m : 0 < (1 - Complex.exp w / starRingEnd ℂ (fzc σ)).im := by
      rw [hw_eq, (one_sub_exp_div_conj_fzc_re_im σ w.re w.im).2]
      have hsin : Real.sin (w.im + fth σ) < 0 := by
        rw [← neg_neg (w.im + fth σ), Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2]) (by linarith [hw.1, hm.1])
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (Real.exp_pos _) (fR_pos σ))) hsin
    have him_r : ∀ r : ℝ, 0 < r → 0 < (1 - Complex.exp w / (r : ℂ)).im := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : Real.sin w.im < 0 := by
        rw [← neg_neg w.im, Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2, hm.1]) (by linarith [hw.1])
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (Real.exp_pos _) hr)) hsin
    exact ((((differentiableAt_one_sub_div _ _).cpow_const hslit).mul
      (differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) him_m)).mul
      (differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr1_pos
        σ)))).mul
      (differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))

private theorem rect2_cauchy (σ : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    let F : ℂ → ℂ := fun w => brect (sD2 σ) σ (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-fth σ)..(0 : ℝ), F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-fth σ)..(0 : ℝ), F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hm := fth_mem_Ioo σ
  refine rect_cauchy_of_SD σ n hab (by linarith) ?_ ?_
  · intro w _ hw
    by_cases hzs : Complex.exp w = (((fs σ)⁻¹ : ℝ) : ℂ)
    · rw [hzs]; have h := SD2_SD3_at_inv_s σ
      exact continuousAt_Brect_at_inv_s (SD2_sq σ) h.1 h.2.2.1
    · have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      refine continuousAt_Brect_of_ne (Complex.exp_ne_zero w) hzs ?_
      unfold sD2
      have hslit : 1 - Complex.exp w / fzc σ ∈ Complex.slitPlane := by
        rw [hw_eq]; exact one_sub_exp_div_fzc_slit (by linarith [hw.1, hm.2, Real.pi_pos]) hw.2
      have him_m : (1 - Complex.exp w / starRingEnd ℂ (fzc σ)).im ≤ 0 := by
        rw [hw_eq, (one_sub_exp_div_conj_fzc_re_im σ w.re w.im).2]
        have hsin : 0 ≤ Real.sin (w.im + fth σ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1]) (by linarith [hw.2, hm.2,
            Real.pi_pos])
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos
          σ)).le) hsin
      have him_r : ∀ r : ℝ, 0 < r → 0 ≤ (1 - Complex.exp w / (r : ℂ)).im := by
        intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
        have hsin : Real.sin w.im ≤ 0 := by
          rw [← neg_neg w.im, Real.sin_neg, neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.2]) (by linarith [hw.1, hm.2,
            Real.pi_pos])
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le) hsin
      have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fzc σ) (Complex.exp w))
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact ((hc1.mul (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) him_m)).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero (by linarith [hw.1, hm.2, Real.pi_pos]) (by linarith
        [hw.2, Real.pi_pos]) hw.2.ne
    refine differentiableAt_Brect_of_SD (Complex.exp_ne_zero w) hne ?_
    unfold sD2
    have hslit : 1 - Complex.exp w / fzc σ ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_fzc_slit (by linarith [hw.1, hm.2, Real.pi_pos]) hw.2.le
    have him_m : (1 - Complex.exp w / starRingEnd ℂ (fzc σ)).im < 0 := by
      rw [hw_eq, (one_sub_exp_div_conj_fzc_re_im σ w.re w.im).2]
      have hsin : 0 < Real.sin (w.im + fth σ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1]) (by linarith [hw.2, hm.2, Real.pi_pos])
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (Real.exp_pos _) (fR_pos σ))) hsin
    have him_r : ∀ r : ℝ, 0 < r → 0 < (1 - Complex.exp w / (r : ℂ)).im := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : Real.sin w.im < 0 := by
        rw [← neg_neg w.im, Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2]) (by linarith [hw.1, hm.2,
          Real.pi_pos])
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (Real.exp_pos _) hr)) hsin
    exact ((((differentiableAt_one_sub_div _ _).cpow_const hslit).mul
      (differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) him_m)).mul
      (differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr1_pos
        σ)))).mul
      (differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))

private theorem rect3_cauchy (σ : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    let F : ℂ → ℂ := fun w => brect (sD3 σ) σ (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (0 : ℝ)..(fth σ), F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (0 : ℝ)..(fth σ), F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hm := fth_mem_Ioo σ
  refine rect_cauchy_of_SD σ n hab hm.1.le ?_ ?_
  · intro w _ hw
    by_cases hzs : Complex.exp w = (((fs σ)⁻¹ : ℝ) : ℂ)
    · rw [hzs]; have h := SD2_SD3_at_inv_s σ
      exact continuousAt_Brect_at_inv_s (SD3_sq σ) h.2.1 h.2.2.2
    · have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
      refine continuousAt_Brect_of_ne (Complex.exp_ne_zero w) hzs ?_
      unfold sD3
      have hslit : 1 - Complex.exp w / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
        rw [hw_eq]; exact one_sub_exp_div_conj_fzc_slit hw.1 (by linarith [hw.2, hm.2, Real.pi_pos])
      have him_p : 0 ≤ (1 - Complex.exp w / fzc σ).im := by
        rw [hw_eq, (one_sub_exp_div_fzc_re_im σ w.re w.im).2]
        have hsin : Real.sin (w.im - fth σ) ≤ 0 := by
          rw [← neg_neg (w.im - fth σ), Real.sin_neg, neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.2]) (by linarith [hw.1, hm.2,
            Real.pi_pos])
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos
          σ)).le) hsin
      have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp w / (r : ℂ)).im ≤ 0 := by
        intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
        have hsin : 0 ≤ Real.sin w.im :=
          Real.sin_nonneg_of_nonneg_of_le_pi hw.1 (by linarith [hw.2, hm.2, Real.pi_pos])
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le) hsin
      have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ))
        (Complex.exp w))
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact (((continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) him_p).mul hc2).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero (by linarith [hw.1, Real.pi_pos]) (by linarith
        [hw.2, hm.2, Real.pi_pos]) hw.1.ne'
    refine differentiableAt_Brect_of_SD (Complex.exp_ne_zero w) hne ?_
    unfold sD3
    have hslit : 1 - Complex.exp w / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_conj_fzc_slit hw.1.le (by linarith [hw.2, hm.2,
        Real.pi_pos])
    have him_p : 0 < (1 - Complex.exp w / fzc σ).im := by
      rw [hw_eq, (one_sub_exp_div_fzc_re_im σ w.re w.im).2]
      have hsin : Real.sin (w.im - fth σ) < 0 := by
        rw [← neg_neg (w.im - fth σ), Real.sin_neg, neg_lt_zero]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2]) (by linarith [hw.1, hm.2,
          Real.pi_pos])
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (Real.exp_pos _) (fR_pos σ))) hsin
    have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp w / (r : ℂ)).im < 0 := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : 0 < Real.sin w.im :=
        Real.sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw.2, hm.2, Real.pi_pos])
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (Real.exp_pos _) hr)) hsin
    exact (((differentiableAt_sqrtUpper_comp (differentiableAt_one_sub_div _ _) him_p).mul
      ((differentiableAt_one_sub_div _ _).cpow_const hslit)).mul
      (differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr1_pos
        σ)))).mul
      (differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))

private theorem rect4_cauchy (σ : ℝ) (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    let F : ℂ → ℂ := fun w => brect (sD4 σ) σ (Complex.exp w) * Complex.exp (-(n : ℂ) * w)
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, F ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (fth σ)..Real.pi, F ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (fth σ)..Real.pi, F ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
  have hm := fth_mem_Ioo σ
  refine rect_cauchy_of_SD σ n hab (by linarith [Real.pi_pos]) ?_ ?_
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero (by linarith [hw.1, hm.1, Real.pi_pos]) hw.2 (by
        linarith [hw.1, hm.1])
    refine continuousAt_Brect_of_ne (Complex.exp_ne_zero w) hne ?_
    unfold sD4
    have hslit : 1 - Complex.exp w / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_conj_fzc_slit (by linarith [hw.1, hm.1]) hw.2
    have him_p : (1 - Complex.exp w / fzc σ).im ≤ 0 := by
      rw [hw_eq, (one_sub_exp_div_fzc_re_im σ w.re w.im).2]
      have hsin : 0 ≤ Real.sin (w.im - fth σ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1]) (by linarith [hw.2, hm.1])
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos σ)).le)
        hsin
    have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp w / (r : ℂ)).im ≤ 0 := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : 0 ≤ Real.sin w.im :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hw.1, hm.1]) hw.2
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le) hsin
    have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ))
      (Complex.exp w))
      ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
    exact (((continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) him_p).mul hc2).mul
      (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
      (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
  · intro w _ hw
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hne : Complex.exp w ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
      rw [hw_eq]; exact exp_ne_inv_s_of_ne_zero (by linarith [hw.1, hm.1, Real.pi_pos]) hw.2.le (by
        linarith [hw.1, hm.1])
    refine differentiableAt_Brect_of_SD (Complex.exp_ne_zero w) hne ?_
    unfold sD4
    have hslit : 1 - Complex.exp w / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
      rw [hw_eq]; exact one_sub_exp_div_conj_fzc_slit (by linarith [hw.1, hm.1]) hw.2.le
    have him_p : (1 - Complex.exp w / fzc σ).im < 0 := by
      rw [hw_eq, (one_sub_exp_div_fzc_re_im σ w.re w.im).2]
      have hsin : 0 < Real.sin (w.im - fth σ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1]) (by linarith [hw.2, hm.1])
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (Real.exp_pos _) (fR_pos σ))) hsin
    have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp w / (r : ℂ)).im < 0 := by
      intro r hr; rw [hw_eq, one_sub_exp_div_real_im r w.re w.im]
      have hsin : 0 < Real.sin w.im :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1, hm.1]) hw.2
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (Real.exp_pos _) hr)) hsin
    exact (((differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) him_p).mul
      ((differentiableAt_one_sub_div _ _).cpow_const hslit)).mul
      (differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr1_pos
        σ)))).mul
      (differentiableAt_sqrtLower_comp (differentiableAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))

/-! ### 6. Seam Jumps, Outer-Circle Decay & Exact Two-Cut Representation -/

/-- Exact complex-cut integral `I_cpx(n, σ)`. -/
noncomputable def icpx (n : ℕ) (σ : ℝ) : ℝ :=
  -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
    ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
      (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re

/-- Exact real-cut integral `I_real(n, σ)` over `[r_1(σ), r_2(σ)]`. -/
noncomputable def ireal (n : ℕ) (σ : ℝ) : ℝ :=
  (1 / (2 * Real.pi * fu σ)) *
    ∫ r in (fr1 σ)..(fr2 σ),
      ‖1 - (r : ℂ) / fzc σ‖ * Real.sqrt ((r / fr1 σ - 1) * (1 - r / fr2 σ)) /
        (r ^ (n + 2) * (fs σ * r - 1))

/-- Leading oscillatory asymptotic main term `M_n(σ) = 2 α_n R^{-n} |g(z_c)| cos(nθ + ψ)`. -/
noncomputable def mmain (n : ℕ) (σ : ℝ) : ℝ :=
  2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖ * Real.cos ((n : ℝ) * fth σ + fpsi σ)

theorem fg_ray_norm_le (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖fg σ (fzc σ * (1 + (x : ℂ)))‖ ≤
      Real.sqrt 2 / (fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ)) := by
  set z : ℂ := fzc σ * (1 + (x : ℂ))
  have h1x : 1 ≤ 1 + x := by linarith
  have h1xp : 0 < 1 + x := by linarith
  have hz_norm : ‖z‖ = fR σ * (1 + x) := by
    dsimp only [z]; rw [norm_mul]; unfold fR
    have h1xC : (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1xC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1xp]
  have hfac_le : ∀ a : ℂ, fR σ ≤ ‖a‖ → ‖1 - z / a‖ ≤ 2 * (1 + x) := by
    intro a ha
    have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (fR_pos σ) ha
    have hdiv : ‖z / a‖ ≤ 1 + x := by
      rw [norm_div, hz_norm, div_le_iff₀ ha_pos]
      nlinarith
    calc ‖1 - z / a‖ ≤ ‖(1 : ℂ)‖ + ‖z / a‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + x) := by rw [norm_one]; linarith
      _ ≤ 2 * (1 + x) := by linarith
  have hR1 : fR σ ≤ ‖(fr1 σ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fr1_pos σ)]; exact (fR_lt_fr1 σ).le
  have hR2 : fR σ ≤ ‖(fr2 σ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fr2_pos σ)]
    exact (lt_trans (fR_lt_fr1 σ) (fr1_lt_fr2 σ)).le
  have hRc : fR σ ≤ ‖starRingEnd ℂ (fzc σ)‖ := by simp [fR]
  have hnum_le : ‖(1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) *
      (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2) * (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2)‖ ≤
      2 * Real.sqrt 2 * (1 + x) ^ 2 := by
    rw [norm_mul, norm_mul, norm_cpow_half, norm_cpow_half, norm_cpow_half]
    have h0 := Real.sqrt_le_sqrt (hfac_le _ hRc)
    have h1 := Real.sqrt_le_sqrt (hfac_le _ hR1)
    have h2 := Real.sqrt_le_sqrt (hfac_le _ hR2)
    have hprod : Real.sqrt ‖1 - z / starRingEnd ℂ (fzc σ)‖ * Real.sqrt ‖1 - z / (fr1 σ : ℂ)‖ *
        Real.sqrt ‖1 - z / (fr2 σ : ℂ)‖ ≤
        Real.sqrt (2 * (1 + x)) * Real.sqrt (2 * (1 + x)) * Real.sqrt (2 * (1 + x)) :=
      mul_le_mul (mul_le_mul h0 h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h2
        (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq : Real.sqrt (2 * (1 + x)) * Real.sqrt (2 * (1 + x)) = 2 * (1 + x) :=
      Real.mul_self_sqrt (by linarith)
    have hrt : Real.sqrt (2 * (1 + x)) ≤ Real.sqrt 2 * (1 + x) := by
      rw [Real.sqrt_mul (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
      have hsq1 : (Real.sqrt (1 + x)) ^ 2 ≤ (1 + x) ^ 2 := by rw [Real.sq_sqrt h1xp.le]; nlinarith
      nlinarith [Real.sqrt_nonneg (1 + x)]
    calc Real.sqrt ‖1 - z / starRingEnd ℂ (fzc σ)‖ * Real.sqrt ‖1 - z / (fr1 σ : ℂ)‖ *
          Real.sqrt ‖1 - z / (fr2 σ : ℂ)‖
        ≤ 2 * (1 + x) * Real.sqrt (2 * (1 + x)) := by rw [hsq] at hprod; exact hprod
      _ ≤ 2 * (1 + x) * (Real.sqrt 2 * (1 + x)) := mul_le_mul_of_nonneg_left hrt (by linarith)
      _ = 2 * Real.sqrt 2 * (1 + x) ^ 2 := by ring
  have h1sz_lb : fs σ * fR σ * Real.sin (fth σ) * (1 + x) ≤ ‖1 - (fs σ : ℂ) * z‖ := by
    have him : (1 - (fs σ : ℂ) * z).im = -(fs σ * fR σ * Real.sin (fth σ) * (1 + x)) := by
      have hzc_im : (fzc σ).im = fR σ * Real.sin (fth σ) := by rw [fzc_im_eq, sin_fth]; ring
      dsimp only [z]
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.one_re, hzc_im]; ring
    have habs : |(1 - (fs σ : ℂ) * z).im| ≤ ‖1 - (fs σ : ℂ) * z‖ := Complex.abs_im_le_norm _
    rw [him, abs_neg, abs_of_pos (mul_pos (mul_pos (mul_pos (fs_pos σ) (fR_pos σ)) (sin_fth_pos σ))
      h1xp)] at habs
    exact habs
  have hden_lb : 2 * fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ) * (1 + x) ^ 2 ≤
      ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (fu_pos σ), hz_norm]
    have hmul := mul_le_mul_of_nonneg_left h1sz_lb
      (mul_nonneg (mul_nonneg (by linarith [fu_pos σ] : (0 : ℝ) ≤ 2 * fu σ) (fR_pos σ).le) h1xp.le)
    linarith
  have hden_pos : 0 < 2 * fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ) * (1 + x) ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by linarith [fu_pos σ]) (fs_pos σ)) (sq_pos_of_pos (fR_pos
      σ)))
      (sin_fth_pos σ)) (sq_pos_of_pos h1xp)
  unfold fg
  rw [norm_div]
  calc ‖(1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) * (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2) *
          (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2)‖ / ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z)‖
      ≤ (2 * Real.sqrt 2 * (1 + x) ^ 2) / (2 * fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ) * (1 + x)
        ^ 2) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_lb
    _ = Real.sqrt 2 / (fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ)) := by
        have h1x2 : (1 + x) ^ 2 ≠ 0 := (sq_pos_of_pos h1xp).ne'
        have hfu := (fu_pos σ).ne'; have hfs := (fs_pos σ).ne'
        have hR2 := (sq_pos_of_pos (fR_pos σ)).ne'; have hsin := (sin_fth_pos σ).ne'
        field_simp

theorem continuousOn_fg_ray (σ : ℝ) :
    ContinuousOn (fun x : ℝ => fg σ (fzc σ * (1 + (x : ℂ)))) (Ici (0 : ℝ)) := by
  intro x hx
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  set z : ℂ := fzc σ * (1 + (x : ℂ))
  have hz_cont : ContinuousAt (fun t : ℝ => fzc σ * (1 + (t : ℂ))) x :=
    continuousAt_const.mul (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
  have hm := fth_mem_Ioo σ
  have hz_eq : z = Complex.exp ((Real.log (fR σ * (1 + x)) : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) :=
    by
    have hpos : 0 < fR σ * (1 + x) := mul_pos (fR_pos σ) (by linarith)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hpos]
    dsimp only [z]; rw [fzc_polar]; push_cast; ring
  have hslit_m : 1 - z / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
    rw [hz_eq]; exact one_sub_exp_div_conj_fzc_slit hm.1.le (by linarith [hm.2, Real.pi_pos])
  have him_1 : (1 - z / (fr1 σ : ℂ)).im < 0 := by
    have h := ray_factor_im_neg (σ := σ) hx0 (inv_pos.mpr (fr1_pos σ))
    rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
  have him_2 : (1 - z / (fr2 σ : ℂ)).im < 0 := by
    have h := ray_factor_im_neg (σ := σ) hx0 (inv_pos.mpr (fr2_pos σ))
    rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
  have him_s : (1 - (fs σ : ℂ) * z).im < 0 := by
    have h := ray_factor_im_neg (σ := σ) hx0 (fs_pos σ); rwa [mul_comm] at h
  have hden_ne : 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) ≠ 0 := by
    have hz_ne : z ≠ 0 := by rw [hz_eq]; exact Complex.exp_ne_zero _
    have h1sz : 1 - (fs σ : ℂ) * z ≠ 0 := by
      intro h; rw [h, Complex.zero_im] at him_s; exact lt_irrefl 0 him_s
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos
      σ).ne')) hz_ne) h1sz
  have hc_fg : ContinuousAt (fg σ) z := by
    unfold fg
    have hc0 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ)) z)
      ((Complex.mem_slitPlane_iff.mp hslit_m).imp le_of_lt id)
    have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fr1 σ : ℂ) z) (Or.inr
      him_1.ne)
    have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fr2 σ : ℂ) z) (Or.inr
      him_2.ne)
    have hden : ContinuousAt (fun w : ℂ => 2 * (fu σ : ℂ) * w * (1 - (fs σ : ℂ) * w)) z :=
      ((continuousAt_const.mul continuousAt_id).mul (continuousAt_const.sub (continuousAt_const.mul
        continuousAt_id)))
    exact ((hc0.mul hc1).mul hc2).div hden hden_ne
  exact (ContinuousAt.comp (g := fg σ) (f := fun t : ℝ => fzc σ * (1 + (t : ℂ))) hc_fg
    hz_cont).continuousWithinAt

theorem integrableOn_Icpx {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (n + 1)) *
      (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) (Ioi
        (0 : ℝ)) := by
  set C : ℝ := Real.sqrt 2 / (fu σ * fs σ * (fR σ) ^ 2 * Real.sin (fth σ))
  have hbase : IntegrableOn (fun x : ℝ => C * (x ^ 0 * Real.sqrt x / (1 + x) ^ (n + 0 + 1))) (Ioi (0
    : ℝ)) :=
    (integrableOn_beta_Ioi (n := n) (k := 0) (p := 0) (by lia)).const_mul C
  refine hbase.mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (n + 1)) *
        (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) (Ioi
          (0 : ℝ)) := by
      have h1 : ContinuousOn (fun x : ℝ => Real.sqrt x / (1 + x) ^ (n + 1)) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.div Real.continuous_sqrt.continuousOn
          ((continuous_const.add continuous_id).pow (n + 1)).continuousOn fun x hx => ?_
        have hpos : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
        exact (pow_pos hpos (n + 1)).ne'
      have h2 : ContinuousOn (fun x : ℝ =>
          (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re)
            (Ioi (0 : ℝ)) :=
        Complex.continuous_re.continuousOn.comp
          (((continuousOn_fg_ray σ).mono Ioi_subset_Ici_self).mul continuousOn_const) (mapsTo_univ _
            _)
      exact h1.mul h2
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hnn : 0 ≤ Real.sqrt x / (1 + x) ^ (n + 1) :=
      div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    have hre_le : |(fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) *
      Complex.I))).re| ≤ C := by
      calc |(fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re|
          ≤ ‖fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖fg σ (fzc σ * (1 + (x : ℂ)))‖ * 1 := by
            rw [norm_mul, show -((n : ℂ) * (fth σ : ℂ) * Complex.I) = ((-(n * fth σ) : ℝ) : ℂ) *
              Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        _ ≤ C := by rw [mul_one]; exact fg_ray_norm_le σ hx0.le
    simp only [pow_zero, one_mul, add_zero]
    rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hre_le hnn

private theorem seam_pi (σ u : ℝ) :
    brect (sD1 σ) σ (Complex.exp ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I)) =
    brect (sD4 σ) σ (Complex.exp ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I)) := by
  set r : ℝ := Real.exp u
  have hr : 0 < r := Real.exp_pos u
  have hz1 : Complex.exp ((u : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]; push_cast [r]; ring
  have hz4 : Complex.exp ((u : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I]; push_cast [r]; ring
  rw [hz1, hz4]
  suffices hSD : sD1 σ ((-r : ℝ) : ℂ) = sD4 σ ((-r : ℝ) : ℂ) by unfold brect; rw [hSD]
  have hf1 : 1 - ((-r : ℝ) : ℂ) / (fr1 σ : ℂ) = ((1 + r / fr1 σ : ℝ) : ℂ) := by push_cast; ring
  have hf2 : 1 - ((-r : ℝ) : ℂ) / (fr2 σ : ℂ) = ((1 + r / fr2 σ : ℝ) : ℂ) := by push_cast; ring
  have hf1_pos : 0 ≤ 1 + r / fr1 σ := by positivity [fr1_pos σ]
  have hf2_pos : 0 ≤ 1 + r / fr2 σ := by positivity [fr2_pos σ]
  have him_p : (1 - ((-r : ℝ) : ℂ) / fzc σ).im < 0 := by
    have hEq : 1 - ((-r : ℝ) : ℂ) / fzc σ = 1 + (r : ℂ) * fzcInv σ := by
      unfold fzc; rw [div_eq_mul_inv, inv_inv]; push_cast; ring
    rw [hEq]; simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_add]
    have him : (fzcInv σ).im = -(fsu σ * fdc σ) := rfl
    rw [him]; nlinarith [mul_pos (fsu_pos σ) (fdc_pos σ)]
  have him_m : 0 < (1 - ((-r : ℝ) : ℂ) / starRingEnd ℂ (fzc σ)).im := by
    have hEq : 1 - ((-r : ℝ) : ℂ) / starRingEnd ℂ (fzc σ) = starRingEnd ℂ (1 - ((-r : ℝ) : ℂ) / fzc
      σ) := by
      simp only [map_sub, map_one, map_div₀, Complex.conj_ofReal]
    rw [hEq, Complex.conj_im]; linarith
  unfold sD1 sD4
  rw [sqrtLower_eq_cpow_of_im_neg him_p, sqrtUpper_eq_cpow_of_im_pos him_m,
    hf1, hf2, sqrtUpper_ofReal_nonneg hf1_pos, sqrtUpper_ofReal_nonneg hf2_pos,
    sqrtLower_ofReal_nonneg hf1_pos, sqrtLower_ofReal_nonneg hf2_pos]

private theorem seam_zero (σ u : ℝ) :
    brect (sD3 σ) σ (Complex.exp (u : ℂ)) - brect (sD2 σ) σ (Complex.exp (u : ℂ)) =
      if fr1 σ < Real.exp u ∧ Real.exp u < fr2 σ then
        Complex.I * ((‖1 - (Real.exp u : ℂ) / fzc σ‖ *
          Real.sqrt ((Real.exp u / fr1 σ - 1) * (1 - Real.exp u / fr2 σ)) /
          (fu σ * Real.exp u * (fs σ * Real.exp u - 1)) : ℝ) : ℂ)
      else 0 := by
  set r : ℝ := Real.exp u
  have hr : 0 < r := Real.exp_pos u
  rw [← Complex.ofReal_exp]
  change brect (sD3 σ) σ (r : ℂ) - brect (sD2 σ) σ (r : ℂ) =
    if fr1 σ < r ∧ r < fr2 σ then
      Complex.I * ((‖1 - (r : ℂ) / fzc σ‖ *
        Real.sqrt ((r / fr1 σ - 1) * (1 - r / fr2 σ)) /
        (fu σ * r * (fs σ * r - 1)) : ℝ) : ℂ)
    else 0
  by_cases hzs : (r : ℂ) = (((fs σ)⁻¹ : ℝ) : ℂ)
  · have hrs : r = (fs σ)⁻¹ := by exact_mod_cast hzs
    have hnot : ¬(fr1 σ < r ∧ r < fr2 σ) := fun h => absurd (hrs ▸ h.1) (not_lt.mpr (inv_fs_lt_fr1
      σ).le)
    simp only [hzs, hnot, ↓reduceIte, brect, sub_self]
  · set fp : ℂ := 1 - (r : ℂ) / fzc σ
    set fm : ℂ := 1 - (r : ℂ) / starRingEnd ℂ (fzc σ)
    have hfp_im : 0 < fp.im := by
      have hEq : fp = 1 - (r : ℂ) * fzcInv σ := by
        dsimp only [fp]; unfold fzc; rw [div_eq_mul_inv, inv_inv]
      rw [hEq]; simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      have him : (fzcInv σ).im = -(fsu σ * fdc σ) := rfl
      rw [him]; nlinarith [mul_pos (fsu_pos σ) (fdc_pos σ)]
    have hfm_conj : fm = starRingEnd ℂ fp := by
      dsimp only [fm, fp]; simp only [map_sub, map_one, map_div₀, Complex.conj_ofReal]
    have hfm_im : fm.im < 0 := by rw [hfm_conj, Complex.conj_im]; linarith
    have hprod_pm : fp ^ ((1 : ℂ) / 2) * fm ^ ((1 : ℂ) / 2) = (‖fp‖ : ℂ) := by
      have harg_ne : fp.arg ≠ Real.pi := by
        rcases lt_or_eq_of_le (Complex.arg_le_pi fp) with h | h
        · exact h.ne
        · exfalso; have hs := Complex.sin_arg fp; rw [h, Real.sin_pi] at hs
          have hne : fp ≠ 0 := by
            intro h0; rw [h0, Complex.zero_im] at hfp_im; exact lt_irrefl 0 hfp_im
          linarith [div_pos hfp_im (norm_pos_iff.mpr hne)]
      have hcc := Complex.cpow_conj fp ((1 : ℂ) / 2) harg_ne
      have hc12 : starRingEnd ℂ ((1 : ℂ) / 2) = ((1 : ℂ) / 2) := by
        rw [map_div₀, map_one, map_ofNat]
      rw [hc12, ← hfm_conj] at hcc
      have hconj_m : fm ^ ((1 : ℂ) / 2) = starRingEnd ℂ (fp ^ ((1 : ℂ) / 2)) := by
        have := congrArg (starRingEnd ℂ) hcc; simpa using this.symm
      rw [hconj_m, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cpow_half, Real.sq_sqrt
        (norm_nonneg fp)]
    have hf1_eq : 1 - (r : ℂ) / (fr1 σ : ℂ) = ((1 - r / fr1 σ : ℝ) : ℂ) := by push_cast; rfl
    have hf2_eq : 1 - (r : ℂ) / (fr2 σ : ℂ) = ((1 - r / fr2 σ : ℝ) : ℂ) := by push_cast; rfl
    have hSD3 : sD3 σ (r : ℂ) = (‖fp‖ : ℂ) * sqrtLower ((1 - r / fr1 σ : ℝ) : ℂ) * sqrtLower ((1 - r
      / fr2 σ : ℝ) : ℂ) := by
      unfold sD3; rw [show 1 - (r : ℂ) / fzc σ = fp from rfl,
        show 1 - (r : ℂ) / starRingEnd ℂ (fzc σ) = fm from rfl,
        sqrtUpper_eq_cpow_of_im_pos hfp_im, hprod_pm, hf1_eq, hf2_eq]
    have hSD2 : sD2 σ (r : ℂ) = (‖fp‖ : ℂ) * sqrtUpper ((1 - r / fr1 σ : ℝ) : ℂ) * sqrtUpper ((1 - r
      / fr2 σ : ℝ) : ℂ) := by
      unfold sD2; rw [show 1 - (r : ℂ) / fzc σ = fp from rfl,
        show 1 - (r : ℂ) / starRingEnd ℂ (fzc σ) = fm from rfl,
        sqrtLower_eq_cpow_of_im_neg hfm_im, hprod_pm, hf1_eq, hf2_eq]
    unfold brect; simp only [hzs, ↓reduceIte]
    by_cases hmid : fr1 σ < r ∧ r < fr2 σ
    · simp only [hmid, and_self, ↓reduceIte]
      have ha1 : 1 - r / fr1 σ ≤ 0 := by rw [sub_nonpos, one_le_div (fr1_pos σ)]; exact hmid.1.le
      have ha2 : 0 ≤ 1 - r / fr2 σ := by rw [sub_nonneg, div_le_one (fr2_pos σ)]; exact hmid.2.le
      have hdiff_SD : sD3 σ (r : ℂ) - sD2 σ (r : ℂ) =
          -2 * Complex.I * (‖fp‖ : ℂ) * ((Real.sqrt ((r / fr1 σ - 1) * (1 - r / fr2 σ)) : ℝ) : ℂ) :=
            by
        rw [hSD3, hSD2, sqrtLower_ofReal_nonpos ha1, sqrtLower_ofReal_nonneg ha2,
          sqrtUpper_ofReal_nonpos ha1, sqrtUpper_ofReal_nonneg ha2,
          show -(1 - r / fr1 σ) = r / fr1 σ - 1 by ring,
          Real.sqrt_mul (by linarith)]
        push_cast; ring
      have hsr : 0 < fs σ * r - 1 := by
        have h1 : (fs σ)⁻¹ < r := lt_trans (inv_fs_lt_fr1 σ) hmid.1
        have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ)
        rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2; linarith
      rw [← sub_div, show sD3 σ (r : ℂ) - plin (r : ℂ) (fs σ) - (sD2 σ (r : ℂ) - plin (r : ℂ) (fs
        σ)) =
        sD3 σ (r : ℂ) - sD2 σ (r : ℂ) by ring, hdiff_SD]
      have hune : (fu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hsrne : (fs σ : ℂ) * (r : ℂ) - 1 ≠ 0 := by
        have : (fs σ : ℂ) * (r : ℂ) - 1 = ((fs σ * r - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; exact Complex.ofReal_ne_zero.mpr hsr.ne'
      have h1srne : 1 - (fs σ : ℂ) * (r : ℂ) ≠ 0 := by
        intro h; exact hsrne (by linear_combination -h)
      rw [show (1 : ℂ) - (fs σ : ℂ) * (r : ℂ) = -((fs σ : ℂ) * (r : ℂ) - 1) by ring]
      push_cast; field_simp [hune, hrne, hsrne]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmid]
      suffices heq : sD3 σ (r : ℂ) = sD2 σ (r : ℂ) by rw [heq, sub_self]
      rcases le_or_gt r (fr1 σ) with hle1 | hgt1
      · have ha1 : 0 ≤ 1 - r / fr1 σ := by rw [sub_nonneg, div_le_one (fr1_pos σ)]; exact hle1
        have ha2 : 0 ≤ 1 - r / fr2 σ := by
          rw [sub_nonneg, div_le_one (fr2_pos σ)]; exact le_trans hle1 (fr1_lt_fr2 σ).le
        rw [hSD3, hSD2, sqrtLower_ofReal_nonneg ha1, sqrtLower_ofReal_nonneg ha2,
          sqrtUpper_ofReal_nonneg ha1, sqrtUpper_ofReal_nonneg ha2]
      · have hge2 : fr2 σ ≤ r := by by_contra hlt; exact hmid ⟨hgt1, lt_of_not_ge hlt⟩
        have ha1 : 1 - r / fr1 σ ≤ 0 := by rw [sub_nonpos, one_le_div (fr1_pos σ)]; exact hgt1.le
        have ha2 : 1 - r / fr2 σ ≤ 0 := by rw [sub_nonpos, one_le_div (fr2_pos σ)]; exact hge2
        rw [hSD3, hSD2, sqrtLower_ofReal_nonpos ha1, sqrtLower_ofReal_nonpos ha2,
          sqrtUpper_ofReal_nonpos ha1, sqrtUpper_ofReal_nonpos ha2]; ring

private theorem seam_theta_pos (σ u : ℝ) :
    brect (sD4 σ) σ (Complex.exp ((u : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) -
    brect (sD3 σ) σ (Complex.exp ((u : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) =
      if fR σ < Real.exp u then
        -2 * Complex.I * (Real.sqrt (Real.exp u / fR σ - 1) : ℂ) *
          fg σ (fzc σ * (1 + ((Real.exp u / fR σ - 1 : ℝ) : ℂ)))
      else 0 := by
  set z : ℂ := Complex.exp ((u : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)
  have hm := fth_mem_Ioo σ
  have hzs : z ≠ (((fs σ)⁻¹ : ℝ) : ℂ) :=
    exp_ne_inv_s_of_ne_zero (by linarith [hm.1, Real.pi_pos]) (by linarith [hm.2, Real.pi_pos])
      hm.1.ne'
  have hfp_eq : 1 - z / fzc σ = ((1 - Real.exp u / fR σ : ℝ) : ℂ) := by
    dsimp only [z]; rw [exp_div_fzc_eq, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]
    push_cast; rfl
  by_cases hgt : fR σ < Real.exp u
  · simp only [hgt, ↓reduceIte]
    set x : ℝ := Real.exp u / fR σ - 1
    have hx_pos : 0 < x := by dsimp only [x]; rw [sub_pos, one_lt_div (fR_pos σ)]; exact hgt
    have hz_ray : z = fzc σ * (1 + (x : ℂ)) := by
      dsimp only [z, x]; rw [fzc_polar, Complex.exp_add, ← Complex.ofReal_exp]
      have h1x : 1 + ((Real.exp u / fR σ - 1 : ℝ) : ℂ) = ((Real.exp u / fR σ : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1x]; have hR := Complex.ofReal_ne_zero.mpr (fR_pos σ).ne'; push_cast; field_simp [hR]
    have him1 : (1 - z / (fr1 σ : ℂ)).im < 0 := by
      rw [hz_ray]; have h := ray_factor_im_neg (σ := σ) hx_pos.le (inv_pos.mpr (fr1_pos σ))
      rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
    have him2 : (1 - z / (fr2 σ : ℂ)).im < 0 := by
      rw [hz_ray]; have h := ray_factor_im_neg (σ := σ) hx_pos.le (inv_pos.mpr (fr2_pos σ))
      rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
    unfold brect; simp only [hzs, ↓reduceIte]
    rw [← sub_div, show sD4 σ z - plin z (fs σ) - (sD3 σ z - plin z (fs σ)) = sD4 σ z - sD3 σ z by
      ring]
    unfold sD4 sD3 fg
    rw [hfp_eq, sqrtLower_ofReal_nonpos (by linarith : 1 - Real.exp u / fR σ ≤ 0),
      sqrtUpper_ofReal_nonpos (by linarith : 1 - Real.exp u / fR σ ≤ 0),
      sqrtLower_eq_cpow_of_im_neg him1, sqrtLower_eq_cpow_of_im_neg him2,
      show -(1 - Real.exp u / fR σ) = x by dsimp only [x]; ring, ← hz_ray]
    ring
  · simp only [hgt, ↓reduceIte]
    have hnn : 0 ≤ 1 - Real.exp u / fR σ := by
      rw [sub_nonneg, div_le_one (fR_pos σ)]; exact le_of_not_gt hgt
    have hSD : sD4 σ z = sD3 σ z := by
      unfold sD4 sD3; rw [hfp_eq, sqrtLower_ofReal_nonneg hnn, sqrtUpper_ofReal_nonneg hnn]
    unfold brect; rw [hSD, sub_self]

private theorem seam_theta_neg (σ u : ℝ) :
    brect (sD2 σ) σ (Complex.exp ((u : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) -
    brect (sD1 σ) σ (Complex.exp ((u : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) =
      if fR σ < Real.exp u then
        -2 * Complex.I * (Real.sqrt (Real.exp u / fR σ - 1) : ℂ) *
          starRingEnd ℂ (fg σ (fzc σ * (1 + ((Real.exp u / fR σ - 1 : ℝ) : ℂ))))
      else 0 := by
  set z : ℂ := Complex.exp ((u : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)
  have hcz : Complex.exp ((u : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I) = starRingEnd ℂ z := by
    dsimp only [z]; rw [← Complex.exp_conj]; congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
  rw [hcz]
  have hm := fth_mem_Ioo σ
  have hzs : starRingEnd ℂ z ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
    rw [← hcz]; exact exp_ne_inv_s_of_ne_zero (by linarith [hm.2, Real.pi_pos]) (by linarith [hm.1,
      Real.pi_pos]) (by linarith [hm.1])
  have hfm_eq : 1 - starRingEnd ℂ z / starRingEnd ℂ (fzc σ) = ((1 - Real.exp u / fR σ : ℝ) : ℂ) :=
    by
    rw [← hcz, exp_div_conj_fzc_eq, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]
    push_cast; rfl
  by_cases hgt : fR σ < Real.exp u
  · simp only [hgt, ↓reduceIte]
    set x : ℝ := Real.exp u / fR σ - 1
    have hx_pos : 0 < x := by dsimp only [x]; rw [sub_pos, one_lt_div (fR_pos σ)]; exact hgt
    have hz_ray : z = fzc σ * (1 + (x : ℂ)) := by
      dsimp only [z, x]; rw [fzc_polar, Complex.exp_add, ← Complex.ofReal_exp]
      have h1x : 1 + ((Real.exp u / fR σ - 1 : ℝ) : ℂ) = ((Real.exp u / fR σ : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1x]; have hR := Complex.ofReal_ne_zero.mpr (fR_pos σ).ne'; push_cast; field_simp [hR]
    have him1 : (1 - z / (fr1 σ : ℂ)).im < 0 := by
      rw [hz_ray]; have h := ray_factor_im_neg (σ := σ) hx_pos.le (inv_pos.mpr (fr1_pos σ))
      rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
    have him2 : (1 - z / (fr2 σ : ℂ)).im < 0 := by
      rw [hz_ray]; have h := ray_factor_im_neg (σ := σ) hx_pos.le (inv_pos.mpr (fr2_pos σ))
      rwa [Complex.ofReal_inv, ← div_eq_mul_inv] at h
    have hslit_m : 1 - z / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane :=
      one_sub_exp_div_conj_fzc_slit hm.1.le (by linarith [hm.2, Real.pi_pos])
    have hc12 : starRingEnd ℂ ((1 : ℂ) / 2) = ((1 : ℂ) / 2) := by rw [map_div₀, map_one, map_ofNat]
    have hconj_m : (1 - starRingEnd ℂ z / fzc σ) ^ ((1 : ℂ) / 2) =
        starRingEnd ℂ ((1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2)) := by
      have harg_ne : (1 - z / starRingEnd ℂ (fzc σ)).arg ≠ Real.pi := by
        intro hpi
        set w := 1 - z / starRingEnd ℂ (fzc σ)
        have hne : w ≠ 0 := Complex.slitPlane_ne_zero hslit_m
        have hs := Complex.sin_arg w; rw [hpi, Real.sin_pi] at hs
        have hc := Complex.cos_arg hne; rw [hpi, Real.cos_pi] at hc
        rcases Complex.mem_slitPlane_iff.mp hslit_m with hre | him
        · have : 0 < w.re / ‖w‖ := div_pos hre (norm_pos_iff.mpr hne)
          linarith
        · exact him ((div_eq_zero_iff.mp hs.symm).resolve_right (norm_ne_zero_iff.mpr hne))
      have hcc := Complex.cpow_conj (1 - z / starRingEnd ℂ (fzc σ)) ((1 : ℂ) / 2) harg_ne
      rw [hc12] at hcc
      have h1 : starRingEnd ℂ (1 - z / starRingEnd ℂ (fzc σ)) = 1 - starRingEnd ℂ z / fzc σ := by
        simp only [map_sub, map_one, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [h1] at hcc
      have := congrArg (starRingEnd ℂ) hcc; simpa using this.symm
    have hconj_1 : sqrtUpper (1 - starRingEnd ℂ z / (fr1 σ : ℂ)) =
        starRingEnd ℂ ((1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2)) := by
      have h1 : 1 - starRingEnd ℂ z / (fr1 σ : ℂ) = starRingEnd ℂ (1 - z / (fr1 σ : ℂ)) := by
        simp only [map_sub, map_one, map_div₀, Complex.conj_ofReal]
      rw [h1, ← sqrtLower_conj him1.le, sqrtLower_eq_cpow_of_im_neg him1]
    have hconj_2 : sqrtUpper (1 - starRingEnd ℂ z / (fr2 σ : ℂ)) =
        starRingEnd ℂ ((1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2)) := by
      have h1 : 1 - starRingEnd ℂ z / (fr2 σ : ℂ) = starRingEnd ℂ (1 - z / (fr2 σ : ℂ)) := by
        simp only [map_sub, map_one, map_div₀, Complex.conj_ofReal]
      rw [h1, ← sqrtLower_conj him2.le, sqrtLower_eq_cpow_of_im_neg him2]
    unfold brect; simp only [hzs, ↓reduceIte]
    rw [← sub_div, show sD2 σ (starRingEnd ℂ z) - plin (starRingEnd ℂ z) (fs σ) -
      (sD1 σ (starRingEnd ℂ z) - plin (starRingEnd ℂ z) (fs σ)) =
      sD2 σ (starRingEnd ℂ z) - sD1 σ (starRingEnd ℂ z) by ring]
    unfold sD2 sD1 fg
    rw [hfm_eq, sqrtLower_ofReal_nonpos (by linarith : 1 - Real.exp u / fR σ ≤ 0),
      sqrtUpper_ofReal_nonpos (by linarith : 1 - Real.exp u / fR σ ≤ 0),
      hconj_m, hconj_1, hconj_2,
      show -(1 - Real.exp u / fR σ) = x by dsimp only [x]; ring, ← hz_ray]
    simp only [map_div₀, map_mul, map_sub, map_one, map_ofNat, Complex.conj_ofReal]
    ring
  · simp only [hgt, ↓reduceIte]
    have hnn : 0 ≤ 1 - Real.exp u / fR σ := by
      rw [sub_nonneg, div_le_one (fR_pos σ)]; exact le_of_not_gt hgt
    have hSD : sD2 σ (starRingEnd ℂ z) = sD1 σ (starRingEnd ℂ z) := by
      unfold sD2 sD1; rw [hfm_eq, sqrtLower_ofReal_nonneg hnn, sqrtUpper_ofReal_nonneg hnn]
    unfold brect; rw [hSD, sub_self]

private theorem Brect_outer_bound (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, max (2 * fr2 σ) 1 ≤ ‖z‖ →
      ‖brect (sD1 σ) σ z‖ ≤ C ∧ ‖brect (sD2 σ) σ z‖ ≤ C ∧
      ‖brect (sD3 σ) σ z‖ ≤ C ∧ ‖brect (sD4 σ) σ z‖ ≤ C := by
  have hR := fR_pos σ; have hu := fu_pos σ; have hs := fs_pos σ
  have hR1 := fR_lt_fr1 σ; have h12 := fr1_lt_fr2 σ
  set K : ℝ := (2 / fR σ) ^ 2 + (1 + 2 * fs σ + fs σ * (2 * fs σ + 1))
  have hK : 0 < K := add_pos_of_nonneg_of_pos (sq_nonneg _) (by nlinarith)
  refine ⟨K / (fu σ * fs σ), div_pos hK (mul_pos hu hs), fun z hz => ?_⟩
  have ht1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have ht2 : 2 * fr2 σ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hst : 2 ≤ fs σ * ‖z‖ := by
    have := mul_lt_mul_of_pos_left ((inv_fs_lt_fr1 σ).trans h12) hs
    rw [mul_inv_cancel₀ hs.ne'] at this; nlinarith
  have hzs : z ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
    intro h
    rw [h, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hs).le, mul_inv_cancel₀ hs.ne']
      at hst
    norm_num at hst
  have hden : fu σ * fs σ * ‖z‖ ^ 2 ≤ ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z)‖ := by
    have h1 := norm_sub_norm_le ((fs σ : ℂ) * z) 1
    rw [norm_sub_rev] at h1
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hu.le,
      norm_one, Complex.norm_ofNat] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * fu σ * ‖z‖),
      mul_nonneg (mul_nonneg hu.le (norm_nonneg z)) (by linarith : 0 ≤ fs σ * ‖z‖ - 2)]
  have hfac : ∀ a : ℂ, fR σ ≤ ‖a‖ → ‖1 - z / a‖ ≤ 2 / fR σ * ‖z‖ := fun a ha =>
    calc ‖1 - z / a‖ ≤ ‖(1 : ℂ)‖ + ‖z / a‖ := norm_sub_le _ _
      _ ≤ ‖z‖ / fR σ + ‖z‖ / fR σ := by
        rw [norm_one, norm_div]
        gcongr
        rw [le_div_iff₀ hR]; linarith [fr2_pos σ]
      _ = 2 / fR σ * ‖z‖ := by ring
  have hreal : ∀ r : ℝ, fR σ ≤ r → fR σ ≤ ‖(r : ℂ)‖ := fun r hr => by
    rwa [Complex.norm_real, Real.norm_of_nonneg (hR.le.trans hr)]
  have hD : ‖delta z (fs σ)‖ ≤ ((2 / fR σ) ^ 2 * ‖z‖ ^ 2) ^ 2 := by
    rw [Delta_eq_four_div, norm_mul, norm_mul, norm_mul]
    calc _ ≤ (2 / fR σ * ‖z‖) * (2 / fR σ * ‖z‖) * (2 / fR σ * ‖z‖) *
          (2 / fR σ * ‖z‖) := by
          gcongr
          · exact hfac _ le_rfl
          · exact hfac _ (by simp [fR])
          · exact hfac _ (hreal _ hR1.le)
          · exact hfac _ (hreal _ (hR1.trans h12).le)
      _ = _ := by ring
  have hplin : ‖plin z (fs σ)‖ ≤ (1 + 2 * fs σ + fs σ * (2 * fs σ + 1)) * ‖z‖ ^ 2 := by
    have h2s : ‖2 * (fs σ : ℂ) - 1‖ ≤ 2 * fs σ + 1 := (norm_sub_le _ _).trans (by
      simp [Real.norm_of_nonneg hs.le])
    unfold plin
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, norm_one,
      Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left h2s (by positivity : 0 ≤ fs σ * ‖z‖ ^ 2)]
  have hB : ∀ {SD : ℂ → ℂ}, SD z ^ 2 = delta z (fs σ) → ‖brect SD σ z‖ ≤ K / (fu σ * fs σ) := by
    intro SD hsq
    have hSD : ‖SD z‖ ≤ (2 / fR σ) ^ 2 * ‖z‖ ^ 2 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
        (by rw [← norm_pow, hsq]; exact hD)
    simp only [brect, hzs, ↓reduceIte, norm_div]
    calc _ ≤ K * ‖z‖ ^ 2 / (fu σ * fs σ * ‖z‖ ^ 2) :=
          div_le_div₀ (by positivity) (by linarith [norm_sub_le (SD z) (plin z (fs σ))])
            (by positivity) hden
      _ = K / (fu σ * fs σ) := by field_simp
  exact ⟨hB (SD1_sq σ z), hB (SD2_sq σ z), hB (SD3_sq σ z), hB (SD4_sq σ z)⟩

private theorem Brect_inner_circle_sum (σ : ℝ) (n : ℕ) {r₁ ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt_r₁ : ε < r₁) (hr₁_4s : r₁ < (4 * fs σ)⁻¹)
    (hB_eq : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ →
      brect (sD1 σ) σ z = b132GF (fu σ) z ∧ brect (sD2 σ) σ z = b132GF (fu σ) z ∧
      brect (sD3 σ) σ z = b132GF (fu σ) z ∧ brect (sD4 σ) σ z = b132GF (fu σ) z) :
    (∫ y : ℝ in (-Real.pi)..(-fth σ), brect (sD1 σ) σ (Complex.exp ((Real.log ε : ℂ) + (y : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (-fth σ)..(0 : ℝ), brect (sD2 σ) σ (Complex.exp ((Real.log ε : ℂ) + (y : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (0 : ℝ)..(fth σ), brect (sD3 σ) σ (Complex.exp ((Real.log ε : ℂ) + (y : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (fth σ)..Real.pi, brect (sD4 σ) σ (Complex.exp ((Real.log ε : ℂ) + (y : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (y : ℂ) * Complex.I))) =
    ((2 * Real.pi : ℝ) : ℂ) * b132C (fu σ) n := by
  have hε_lt_4s : ε < (4 * fs σ)⁻¹ := hε_lt_r₁.trans hr₁_4s
  have hnorm : ∀ y : ℝ, ‖Complex.exp ((Real.log ε : ℂ) + (y : ℂ) * Complex.I)‖ = ε := fun y => by
    simp [Complex.norm_exp, Real.exp_log hε_pos]
  have hB := fun y : ℝ => hB_eq _ (by rw [hnorm y]; exact hε_pos) (by rw [hnorm y]; exact hε_lt_r₁)
  have hlt1 : 4 * fs σ * ε < 1 := by
    have h4 : 0 < 4 * fs σ := by linarith [fs_pos σ]
    have := mul_lt_mul_of_pos_left hε_lt_4s h4; rwa [mul_inv_cancel₀ h4.ne'] at this
  have hGF : ContinuousOn (b132GF (fu σ)) (Metric.closedBall 0 ε) := by
    refine continuousOn_tsum (fun k => by fun_prop)
      (summable_geometric_of_lt_one (by have := fs_pos σ; positivity) hlt1) fun k z hz => ?_
    rw [b132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul (abs_B132_eval_neg_le (fu_pos σ) k)
      (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) k) (by positivity)
      (pow_nonneg (by linarith [fs_pos σ]) k)
  have hc : Continuous fun y : ℝ =>
      b132GF (fu σ) (Complex.exp ((Real.log ε : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (y : ℂ) * Complex.I)) :=
    (hGF.comp_continuous (by fun_prop) fun y => mem_closedBall_zero_iff.2 (hnorm y).le).mul
      (by fun_prop)
  simp only [fun y => (hB y).1, fun y => (hB y).2.1, fun y => (hB y).2.2.1,
    fun y => (hB y).2.2.2]
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  exact inner_circle_integral σ n hε_pos hε_lt_4s

private theorem Brect_horiz_cont_neg_fth (σ : ℝ) (n : ℕ) (a b : ℝ) :
    ContinuousOn (fun x : ℝ => brect (sD1 σ) σ (Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I))) (uIcc a b) ∧
    ContinuousOn (fun x : ℝ => brect (sD2 σ) σ (Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I))) (uIcc a b) := by
  have hm := fth_mem_Ioo σ
  constructor <;> intro x _
  · have hne := exp_ne_inv_s_of_ne_zero (σ := σ) (u := x) (v := -fth σ) (by linarith [hm.2,
    Real.pi_pos]) (by linarith [hm.1, Real.pi_pos]) (by linarith [hm.1])
    have hB := continuousAt_Brect_of_ne (SD := sD1 σ) (Complex.exp_ne_zero _) hne (by
      unfold sD1
      have hslit := one_sub_exp_div_fzc_slit (σ := σ) (u := x) (v := -fth σ) (by linarith [hm.2,
        Real.pi_pos]) (by linarith [hm.1])
      have him_m : 0 ≤ (1 - Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I) / starRingEnd ℂ
        (fzc σ)).im := by
        rw [(one_sub_exp_div_conj_fzc_re_im σ x (-fth σ)).2, neg_add_cancel, Real.sin_zero,
          mul_zero]
      have him_r : ∀ r : ℝ, 0 < r → 0 ≤ (1 - Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)
        / (r : ℂ)).im := by
        intro r hr; rw [one_sub_exp_div_real_im r x (-fth σ), Real.sin_neg]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le)
          (neg_nonpos.mpr (sin_fth_pos σ).le)
      have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fzc σ) _)
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact ((hc1.mul (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) him_m)).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ))))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I))
      x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD1 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt
  · have hne := exp_ne_inv_s_of_ne_zero (σ := σ) (u := x) (v := -fth σ) (by linarith [hm.2,
    Real.pi_pos]) (by linarith [hm.1, Real.pi_pos]) (by linarith [hm.1])
    have hB := continuousAt_Brect_of_ne (SD := sD2 σ) (Complex.exp_ne_zero _) hne (by
      unfold sD2
      have hslit := one_sub_exp_div_fzc_slit (σ := σ) (u := x) (v := -fth σ) (by linarith [hm.2,
        Real.pi_pos]) (by linarith [hm.1])
      have him_m : (1 - Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I) / starRingEnd ℂ (fzc
        σ)).im ≤ 0 := by
        rw [(one_sub_exp_div_conj_fzc_re_im σ x (-fth σ)).2, neg_add_cancel, Real.sin_zero,
          mul_zero]
      have him_r : ∀ r : ℝ, 0 < r → 0 ≤ (1 - Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)
        / (r : ℂ)).im := by
        intro r hr; rw [one_sub_exp_div_real_im r x (-fth σ), Real.sin_neg]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le)
          (neg_nonpos.mpr (sin_fth_pos σ).le)
      have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fzc σ) _)
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact ((hc1.mul (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) him_m)).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ))))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I))
      x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD2 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt

private theorem Brect_horiz_cont_zero (σ : ℝ) (n : ℕ) (a b : ℝ) :
    ContinuousOn (fun x : ℝ => brect (sD2 σ) σ (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) (uIcc a b) ∧
    ContinuousOn (fun x : ℝ => brect (sD3 σ) σ (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) (uIcc a b) := by
  constructor <;> intro x _
  · have hB : ContinuousAt (brect (sD2 σ) σ) (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    by
      by_cases hzs : Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (((fs σ)⁻¹ : ℝ) : ℂ)
      · rw [hzs]
        have h := SD2_SD3_at_inv_s σ
        exact continuousAt_Brect_at_inv_s (SD2_sq σ) h.1 h.2.2.1
      · refine continuousAt_Brect_of_ne (Complex.exp_ne_zero _) hzs ?_
        unfold sD2
        have hslit := one_sub_exp_div_fzc_slit (σ := σ) (u := x) (v := 0) (by linarith
          [Real.pi_pos]) le_rfl
        have him_m : (1 - Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) / starRingEnd ℂ (fzc
          σ)).im ≤ 0 := by
          rw [(one_sub_exp_div_conj_fzc_re_im σ x 0).2, zero_add]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos
            σ)).le) (sin_fth_pos σ).le
        have him_r : ∀ r : ℝ, 0 < r → 0 ≤ (1 - Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) /
          (r : ℂ)).im := by
          intro r _; rw [one_sub_exp_div_real_im r x 0, Real.sin_zero, mul_zero]
        have hc1 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (fzc σ) _)
          ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
        exact ((hc1.mul (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) him_m)).mul
          (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
          (continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD2 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt
  · have hB : ContinuousAt (brect (sD3 σ) σ) (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    by
      by_cases hzs : Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (((fs σ)⁻¹ : ℝ) : ℂ)
      · rw [hzs]
        have h := SD2_SD3_at_inv_s σ
        exact continuousAt_Brect_at_inv_s (SD3_sq σ) h.2.1 h.2.2.2
      · refine continuousAt_Brect_of_ne (Complex.exp_ne_zero _) hzs ?_
        unfold sD3
        have hslit := one_sub_exp_div_conj_fzc_slit (σ := σ) (u := x) (v := 0) le_rfl (by linarith
          [Real.pi_pos])
        have him_p : 0 ≤ (1 - Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) / fzc σ).im := by
          rw [(one_sub_exp_div_fzc_re_im σ x 0).2, zero_sub, Real.sin_neg]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_pos (Real.exp_pos _) (fR_pos
            σ)).le) (neg_nonpos.mpr (sin_fth_pos σ).le)
        have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) / (r :
          ℂ)).im ≤ 0 := by
          intro r _; rw [one_sub_exp_div_real_im r x 0, Real.sin_zero, mul_zero]
        have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ)) _)
          ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
        exact (((continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) him_p).mul hc2).mul
          (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
          (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ)))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD3 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt

private theorem Brect_horiz_cont_pos_fth (σ : ℝ) (n : ℕ) (a b : ℝ) :
    ContinuousOn (fun x : ℝ => brect (sD3 σ) σ (Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I))) (uIcc a b) ∧
    ContinuousOn (fun x : ℝ => brect (sD4 σ) σ (Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I))) (uIcc a b) := by
  have hm := fth_mem_Ioo σ
  constructor <;> intro x _
  · have hne := exp_ne_inv_s_of_ne_zero (σ := σ) (u := x) (by linarith [hm.1, Real.pi_pos]) (by
    linarith [hm.2, Real.pi_pos]) hm.1.ne'
    have hB := continuousAt_Brect_of_ne (SD := sD3 σ) (Complex.exp_ne_zero _) hne (by
      unfold sD3
      have hslit := one_sub_exp_div_conj_fzc_slit (σ := σ) (u := x) (v := fth σ) hm.1.le (by
        linarith [hm.2, Real.pi_pos])
      have him_p : 0 ≤ (1 - Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) / fzc σ).im := by
        rw [(one_sub_exp_div_fzc_re_im σ x (fth σ)).2, sub_self, Real.sin_zero, mul_zero]
      have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) / (r
        : ℂ)).im ≤ 0 := by
        intro r hr; rw [one_sub_exp_div_real_im r x (fth σ)]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le)
          (sin_fth_pos σ).le
      have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ)) _)
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact (((continuousAt_sqrtUpper_comp (continuousAt_one_sub_div _ _) him_p).mul hc2).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ))))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I))
      x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD3 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt
  · have hne := exp_ne_inv_s_of_ne_zero (σ := σ) (u := x) (by linarith [hm.1, Real.pi_pos]) (by
    linarith [hm.2, Real.pi_pos]) hm.1.ne'
    have hB := continuousAt_Brect_of_ne (SD := sD4 σ) (Complex.exp_ne_zero _) hne (by
      unfold sD4
      have hslit := one_sub_exp_div_conj_fzc_slit (σ := σ) (u := x) (v := fth σ) hm.1.le (by
        linarith [hm.2, Real.pi_pos])
      have him_p : (1 - Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) / fzc σ).im ≤ 0 := by
        rw [(one_sub_exp_div_fzc_re_im σ x (fth σ)).2, sub_self, Real.sin_zero, mul_zero]
      have him_r : ∀ r : ℝ, 0 < r → (1 - Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) / (r
        : ℂ)).im ≤ 0 := by
        intro r hr; rw [one_sub_exp_div_real_im r x (fth σ)]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (Real.exp_pos _) hr).le)
          (sin_fth_pos σ).le
      have hc2 := continuousAt_cpow_half_comp (continuousAt_one_sub_div (starRingEnd ℂ (fzc σ)) _)
        ((Complex.mem_slitPlane_iff.mp hslit).imp le_of_lt id)
      exact (((continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) him_p).mul hc2).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr1_pos σ)))).mul
        (continuousAt_sqrtLower_comp (continuousAt_one_sub_div _ _) (him_r _ (fr2_pos σ))))
    have hline : ContinuousAt (fun t : ℝ => (t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I) x :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hexp_c : ContinuousAt (fun t : ℝ => Complex.exp ((t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I))
      x :=
      Complex.continuous_exp.continuousAt.comp hline
    exact ((ContinuousAt.comp (g := brect (sD4 σ) σ)
        (f := fun t : ℝ => Complex.exp ((t : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)) hB hexp_c).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hline))).continuousWithinAt

private theorem Brect_real_cut_jump_exp (n : ℕ) (x : ℝ) (w : ℂ) :
    Complex.exp (-(n : ℂ) * ((x : ℂ) + w)) =
      (((Real.exp x ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * w) := by
  push_cast; rw [mul_add, Complex.exp_add, neg_mul, Complex.exp_neg, ← Complex.exp_nat_mul]

private theorem Brect_real_cut_jump_subst {S : Set ℝ} (hS : MeasurableSet S) {G f f' : ℝ → ℝ}
    (c : ℂ) {a b : ℝ} (hfab : f a ≤ f b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ f' x) :
    ∫ x in a..b, c * ((S.indicator G (f x) * f' x : ℝ) : ℂ) =
      c * ((∫ r in Ioc (f a) (f b) ∩ S, G r : ℝ) : ℂ) := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := S.indicator G)
    (a := a) (b := b) (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    fun x _ => hf' x
  simp only [Function.comp_def] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, h,
    intervalIntegral.integral_of_le hfab, integral_indicator hS, Measure.restrict_restrict hS,
    Set.inter_comm]

private theorem Brect_real_cut_jump (σ : ℝ) (n : ℕ) {a b : ℝ}
    (ha_lt_r1 : a < Real.log (fr1 σ)) (hr2_lt_b : Real.log (fr2 σ) < b) :
    (∫ x : ℝ in a..b, brect (sD3 σ) σ (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) -
    (∫ x : ℝ in a..b, brect (sD2 σ) σ (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) =
    Complex.I * ((2 * Real.pi * ireal n σ : ℝ) : ℂ) := by
  have h12 := fr1_lt_fr2 σ; have hu := (fu_pos σ).ne'
  have ha := (Real.lt_log_iff_exp_lt (fr1_pos σ)).1 ha_lt_r1
  have hb := (Real.log_lt_iff_lt_exp (fr2_pos σ)).1 hr2_lt_b
  rcases Brect_horiz_cont_zero σ n a b with ⟨h2, h3⟩
  rw [← intervalIntegral.integral_sub h3.intervalIntegrable h2.intervalIntegrable]
  refine (intervalIntegral.integral_congr (g := fun x => (Complex.I * ((1 / fu σ : ℝ) : ℂ)) *
      (((Ioo (fr1 σ) (fr2 σ)).indicator (fun r => ‖1 - (r : ℂ) / fzc σ‖ *
        Real.sqrt ((r / fr1 σ - 1) * (1 - r / fr2 σ)) / (r ^ (n + 2) * (fs σ * r - 1)))
          (Real.exp x) * Real.exp x : ℝ) : ℂ)) fun x _ => ?_).trans ?_
  · rw [← sub_mul, Brect_real_cut_jump_exp]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [seam_zero]; simp only [Set.indicator_apply, Set.mem_Ioo]
    split_ifs
    · simp only [mul_assoc, ← Complex.ofReal_mul]; congr 2; field_simp; ring
    · simp
  rw [Brect_real_cut_jump_subst measurableSet_Ioo _ (by linarith) Real.hasDerivAt_exp
      fun x => (Real.exp_pos x).le,
    Set.inter_eq_right.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha.le hb.le)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h12.le, ireal,
    mul_assoc, ← Complex.ofReal_mul]
  congr 2; rw [← mul_assoc]; congr 1; field_simp

private theorem Brect_cpx_cut_jump_point {R e θ : ℝ} (n : ℕ) (F : ℂ) (hR : 0 < R) (he : 0 < e) :
    -2 * Complex.I * (Real.sqrt (e / R - 1) : ℂ) * starRingEnd ℂ F *
        ((((e ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I))) +
      -2 * Complex.I * (Real.sqrt (e / R - 1) : ℂ) * F *
        ((((e ^ n)⁻¹ : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I))) =
    -4 * Complex.I * ((R⁻¹ ^ n : ℝ) : ℂ) *
      ((Real.sqrt (e / R - 1) / (1 + (e / R - 1)) ^ (n + 1) *
        (F * Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I))).re * (e / R) : ℝ) : ℂ) := by
  set E := Complex.exp (-((n : ℂ) * (θ : ℂ) * Complex.I)) with hE_def
  have hE : Complex.exp (-(n : ℂ) * (((-θ : ℝ) : ℂ) * Complex.I)) = starRingEnd ℂ E := by
    rw [hE_def, ← Complex.exp_conj]; congr 1
    push_cast [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]; ring
  have hE' : Complex.exp (-(n : ℂ) * ((θ : ℂ) * Complex.I)) = E := by rw [hE_def]; ring_nf
  have hW := Complex.add_conj (F * E); rw [map_mul] at hW
  have hreal : -2 * Real.sqrt (e / R - 1) * (e ^ n)⁻¹ * (2 * (F * E).re) =
      -4 * R⁻¹ ^ n * (Real.sqrt (e / R - 1) / (1 + (e / R - 1)) ^ (n + 1) * (F * E).re *
        (e / R)) := by
    rw [show 1 + (e / R - 1) = e / R by ring, pow_succ, div_pow, inv_pow]; field_simp; ring
  calc _ = Complex.I * ((-2 * Real.sqrt (e / R - 1) * (e ^ n)⁻¹ * (2 * (F * E).re) : ℝ) : ℂ) := by
        rw [hE, hE']; push_cast at hW ⊢
        linear_combination (-2 * Complex.I * (Real.sqrt (e / R - 1) : ℂ) * ((e : ℂ) ^ n)⁻¹) * hW
    _ = _ := by rw [hreal]; push_cast; ring

private theorem Brect_cpx_cut_jump (σ : ℝ) (n : ℕ) {a M : ℝ}
    (ha_lt_logR : a < Real.log (fR σ)) (hR_lt_M : fR σ < M) :
    ((∫ x : ℝ in a..(Real.log M), brect (sD2 σ) σ (Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I))) -
     (∫ x : ℝ in a..(Real.log M), brect (sD1 σ) σ (Complex.exp ((x : ℂ) + ((-fth σ : ℝ) : ℂ) *
       Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((-fth σ : ℝ) : ℂ) * Complex.I)))) +
    ((∫ x : ℝ in a..(Real.log M), brect (sD4 σ) σ (Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) *
      Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I))) -
     (∫ x : ℝ in a..(Real.log M), brect (sD3 σ) σ (Complex.exp ((x : ℂ) + ((fth σ : ℝ) : ℂ) *
       Complex.I)) *
      Complex.exp (-(n : ℂ) * ((x : ℂ) + ((fth σ : ℝ) : ℂ) * Complex.I)))) =
    Complex.I * ((2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n *
      ∫ x in (0 : ℝ)..(M / fR σ - 1), (Real.sqrt x / (1 + x) ^ (n + 1)) *
        (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) : ℝ)
          : ℂ) := by
  have hR := fR_pos σ; have hlog := Real.log_lt_log hR hR_lt_M
  have ha := (Real.lt_log_iff_exp_lt hR).1 ha_lt_logR
  rcases Brect_horiz_cont_neg_fth σ n a (Real.log M) with ⟨h1, h2⟩
  rcases Brect_horiz_cont_pos_fth σ n a (Real.log M) with ⟨h3, h4⟩
  rw [← intervalIntegral.integral_sub h2.intervalIntegrable h1.intervalIntegrable,
    ← intervalIntegral.integral_sub h4.intervalIntegrable h3.intervalIntegrable,
    ← intervalIntegral.integral_add (h2.intervalIntegrable.sub h1.intervalIntegrable)
      (h4.intervalIntegrable.sub h3.intervalIntegrable)]
  refine (intervalIntegral.integral_congr (g := fun u =>
      (-4 * Complex.I * (((fR σ)⁻¹ ^ n : ℝ) : ℂ)) *
      (((Ioi 0).indicator (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (n + 1)) *
        (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re)
          (Real.exp u / fR σ - 1) * (Real.exp u / fR σ) : ℝ) : ℂ)) fun u _ => ?_).trans ?_
  · rw [← sub_mul, ← sub_mul, seam_theta_pos, seam_theta_neg, Brect_real_cut_jump_exp,
      Brect_real_cut_jump_exp]
    simp only [Set.indicator_apply, Set.mem_Ioi, sub_pos, one_lt_div hR]
    split_ifs
    · exact Brect_cpx_cut_jump_point n _ hR (Real.exp_pos u)
    · simp
  rw [Brect_real_cut_jump_subst (f := fun u => Real.exp u / fR σ - 1) measurableSet_Ioi _
      (by gcongr; linarith) (fun u => ((Real.hasDerivAt_exp u).div_const _).sub_const 1)
      fun u => (div_pos (Real.exp_pos u) hR).le,
    Set.Ioc_inter_Ioi, max_eq_right (by rw [sub_nonpos, div_le_one hR]; exact ha.le),
    Real.exp_log (hR.trans hR_lt_M),
    ← intervalIntegral.integral_of_le (by rw [sub_nonneg, one_le_div hR]; exact hR_lt_M.le)]
  have h4 : 2 * Real.pi * (-(2 / Real.pi)) = -4 := by field_simp; norm_num
  rw [show ∀ J : ℝ, 2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n * J) = -4 * (fR σ)⁻¹ ^ n * J
    from fun J => by rw [← h4]; ring]
  push_cast; ring

private theorem Brect_outer_tendsto_zero {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    Tendsto (fun M : ℝ =>
      (∫ y : ℝ in (-Real.pi)..(-fth σ),
        brect (sD1 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
      (∫ y : ℝ in (-fth σ)..(0 : ℝ),
        brect (sD2 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
      (∫ y : ℝ in (0 : ℝ)..(fth σ),
        brect (sD3 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
      (∫ y : ℝ in (fth σ)..Real.pi,
        brect (sD4 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))))
      atTop (nhds 0) := by
  rcases Brect_outer_bound σ with ⟨C, hC_pos, hC_bound⟩
  have hm := fth_mem_Ioo σ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun M : ℝ => 2 * Real.pi * C * M⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (2 * Real.pi * C))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [eventually_gt_atTop (max (2 * fr2 σ) 1)] with M hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM.le
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hseg : ∀ {SD : ℂ → ℂ} {y₁ y₂ : ℝ}, y₁ ≤ y₂ →
      (∀ y : ℝ, ‖brect SD σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C) →
      ‖∫ y : ℝ in y₁..y₂, brect SD σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C * M⁻¹ * (y₂ - y₁) :=
          by
    intro SD y₁ y₂ hy hBD
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => brect SD σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I)))
      (C := C * M⁻¹) (a := y₁) (b := y₂)
      fun y _ => by
        rw [norm_mul]
        have hnorm_e : ‖Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M⁻¹ :=
          by
          rw [Complex.norm_exp]
          have hre : (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I)).re = -(n : ℝ) * Real.log
            M := by
            simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
              Complex.natCast_im,
              Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
                Complex.I_im]; ring
          rw [hre, show -(n : ℝ) * Real.log M = -(Real.log M * (n : ℝ)) by ring,
            Real.exp_neg, ← Real.rpow_def_of_pos hMpos, Real.rpow_natCast]
          exact inv_anti₀ hMpos (le_self_pow₀ hM1 (by lia))
        exact mul_le_mul (hBD y) hnorm_e (norm_nonneg _) hC_pos.le
    rwa [abs_of_nonneg (sub_nonneg.mpr hy)] at hle
  have hnormM : ∀ y : ℝ, max (2 * fr2 σ) 1 ≤ ‖Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)‖
    := by
    intro y
    have hre : ((Real.log M : ℂ) + (y : ℂ) * Complex.I).re = Real.log M := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im]; ring
    rw [Complex.norm_exp, hre, Real.exp_log hMpos]; exact hM.le
  set s1 : ℂ := ∫ y : ℝ in (-Real.pi)..(-fth σ),
    brect (sD1 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))
  set s2 : ℂ := ∫ y : ℝ in (-fth σ)..(0 : ℝ),
    brect (sD2 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))
  set s3 : ℂ := ∫ y : ℝ in (0 : ℝ)..(fth σ),
    brect (sD3 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))
  set s4 : ℂ := ∫ y : ℝ in (fth σ)..Real.pi,
    brect (sD4 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
      Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))
  have h1 : ‖s1‖ ≤ C * M⁻¹ * (-fth σ - -Real.pi) :=
    hseg (SD := sD1 σ) (by linarith [hm.2, Real.pi_pos]) fun y => (hC_bound _ (hnormM y)).1
  have h2 : ‖s2‖ ≤ C * M⁻¹ * (0 - -fth σ) :=
    hseg (SD := sD2 σ) (by linarith [hm.1]) fun y => (hC_bound _ (hnormM y)).2.1
  have h3 : ‖s3‖ ≤ C * M⁻¹ * (fth σ - 0) :=
    hseg (SD := sD3 σ) hm.1.le fun y => (hC_bound _ (hnormM y)).2.2.1
  have h4 : ‖s4‖ ≤ C * M⁻¹ * (Real.pi - fth σ) :=
    hseg (SD := sD4 σ) (by linarith [hm.2, Real.pi_pos]) fun y => (hC_bound _ (hnormM y)).2.2.2
  linarith [norm_add_le (s1 + s2 + s3) s4, norm_add_le (s1 + s2) s3, norm_add_le s1 s2, h1, h2, h3,
    h4]

/-- Exact two-cut integral representation of `B_n(-u(σ); 132)` for all `n ≥ 1` and `σ ∈ ℝ`. -/
theorem b132_eval_neg_eq_two_cut {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (b132 n).eval (-(fu σ)) = icpx n σ + ireal n σ := by
  rcases exists_Brect_eq_B132GF σ with ⟨r₁, hr₁_pos, hr₁_R, hr₁_4s, hB_eq⟩
  set ε : ℝ := r₁ / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_r₁ : ε < r₁ := by dsimp only [ε]; linarith
  have hε_lt_R : ε < fR σ := lt_trans hε_lt_r₁ hr₁_R
  set a : ℝ := Real.log ε
  let gC : ℝ → ℝ := fun x => (Real.sqrt x / (1 + x) ^ (n + 1)) *
    (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re
  let outSum : ℝ → ℂ := fun M =>
    (∫ y : ℝ in (-Real.pi)..(-fth σ),
      brect (sD1 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (-fth σ)..(0 : ℝ),
      brect (sD2 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (0 : ℝ)..(fth σ),
      brect (sD3 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I))) +
    (∫ y : ℝ in (fth σ)..Real.pi,
      brect (sD4 σ) σ (Complex.exp ((Real.log M : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log M : ℂ) + (y : ℂ) * Complex.I)))
  have hinner := Brect_inner_circle_sum σ n hε_pos hε_lt_r₁ hr₁_4s hB_eq
  have hM_eq : ∀ M : ℝ, max (2 * fr2 σ) 1 < M →
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I * b132C (fu σ) n =
        Complex.I * ((2 * Real.pi * ireal n σ : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n *
          ∫ x in (0 : ℝ)..(M / fR σ - 1), gC x) : ℝ) : ℂ) +
        Complex.I * outSum M := by
    intro M hM
    set b : ℝ := Real.log M
    have hr2_lt_M : fr2 σ < M := by linarith [le_max_left (2 * fr2 σ) 1, fr2_pos σ]
    have hR_lt_M : fR σ < M := lt_trans (lt_trans (fR_lt_fr1 σ) (fr1_lt_fr2 σ)) hr2_lt_M
    have ha_lt_logR : a < Real.log (fR σ) := Real.log_lt_log hε_pos hε_lt_R
    have ha_lt_r1 : a < Real.log (fr1 σ) := lt_trans ha_lt_logR (Real.log_lt_log (fR_pos σ)
      (fR_lt_fr1 σ))
    have hr2_lt_b : Real.log (fr2 σ) < b := Real.log_lt_log (fr2_pos σ) hr2_lt_M
    have hab : a ≤ b := by linarith [Real.log_lt_log (fr1_pos σ) (fr1_lt_fr2 σ)]
    have hr1 := rect1_cauchy σ n hab
    have hr2 := rect2_cauchy σ n hab
    have hr3 := rect3_cauchy σ n hab
    have hr4 := rect4_cauchy σ n hab
    dsimp only at hr1 hr2 hr3 hr4
    have hpi_cancel :
        (∫ x : ℝ in a..b, brect (sD1 σ) σ (Complex.exp ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))
          *
          Complex.exp (-(n : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))) -
        (∫ x : ℝ in a..b, brect (sD4 σ) σ (Complex.exp ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I))
          *
          Complex.exp (-(n : ℂ) * ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I))) = 0 := by
      rw [sub_eq_zero]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [seam_pi σ x]; congr 1
      have hdiff : -(n : ℂ) * ((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I) =
          -(n : ℂ) * ((x : ℂ) + ((Real.pi : ℝ) : ℂ) * Complex.I) + (n : ℂ) * (2 * Real.pi *
            Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have hreal_jump := Brect_real_cut_jump σ n ha_lt_r1 hr2_lt_b
    have hcpx_jump := Brect_cpx_cut_jump σ n ha_lt_logR hR_lt_M
    have hsum4 := congrArg₂ (· + ·) (congrArg₂ (· + ·) hr1 hr2) (congrArg₂ (· + ·) hr3 hr4)
    simp only [add_zero, smul_eq_mul] at hsum4
    dsimp only [gC, outSum, a, b] at *
    linear_combination -hsum4 - Complex.I * hinner + hpi_cancel + hreal_jump + hcpx_jump
  have hout_zero : Tendsto outSum atTop (nhds 0) := Brect_outer_tendsto_zero hn σ
  have hcpx_lim : Tendsto (fun M : ℝ => ∫ x in (0 : ℝ)..(M / fR σ - 1), gC x) atTop (nhds (∫ x in
    Ioi (0 : ℝ), gC x)) := by
    have htop : Tendsto (fun M : ℝ => M / fR σ - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_id.atTop_div_const (fR_pos σ))
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_Icpx hn σ) htop
  have hRHS_lim : Tendsto (fun M : ℝ =>
      Complex.I * ((2 * Real.pi * ireal n σ : ℝ) : ℂ) +
      Complex.I * ((2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n *
        ∫ x in (0 : ℝ)..(M / fR σ - 1), gC x) : ℝ) : ℂ) +
      Complex.I * outSum M) atTop
      (nhds (Complex.I * ((2 * Real.pi * ireal n σ : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * icpx n σ : ℝ) : ℂ) + Complex.I * 0)) := by
    refine (tendsto_const_nhds.add ?_).add (hout_zero.const_mul Complex.I)
    have hc1 : Tendsto (fun M : ℝ => 2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n *
        ∫ x in (0 : ℝ)..(M / fR σ - 1), gC x)) atTop (nhds (2 * Real.pi * icpx n σ)) :=
      (hcpx_lim.const_mul (-(2 / Real.pi) * (fR σ)⁻¹ ^ n)).const_mul (2 * Real.pi)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hc1).const_mul Complex.I
  have hLHS_lim : Tendsto (fun _ : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.I * b132C (fu σ) n)
      atTop (nhds (((2 * Real.pi : ℝ) : ℂ) * Complex.I * b132C (fu σ) n)) := tendsto_const_nhds
  have hev : (fun _ : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.I * b132C (fu σ) n) =ᶠ[atTop]
      (fun M : ℝ =>
        Complex.I * ((2 * Real.pi * ireal n σ : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n *
          ∫ x in (0 : ℝ)..(M / fR σ - 1), gC x) : ℝ) : ℂ) +
        Complex.I * outSum M) := by
    filter_upwards [eventually_gt_atTop (max (2 * fr2 σ) 1)] with M hM
    exact hM_eq M hM
  have hfinal := tendsto_nhds_unique (hLHS_lim.congr' hev) hRHS_lim
  rw [mul_zero, add_zero] at hfinal
  have h2piI : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [Real.pi_pos])) Complex.I_ne_zero
  have hB_eq_C : b132C (fu σ) n = ((icpx n σ + ireal n σ : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2piI
    rw [hfinal]; push_cast; ring
  unfold b132C at hB_eq_C
  exact_mod_cast hB_eq_C

private theorem fg_fzc_mul_exp_re (n : ℕ) (σ : ℝ) :
    -((fg σ (fzc σ) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) =
      ‖fg σ (fzc σ)‖ * Real.cos ((n : ℝ) * fth σ + fpsi σ) := by
  have hpol : fg σ (fzc σ) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) =
      (‖fg σ (fzc σ)‖ : ℂ) *
        Complex.exp ((((Complex.arg (fg σ (fzc σ)) - (n : ℝ) * fth σ : ℝ) : ℂ)) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (fg σ (fzc σ))]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hpol, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero]
  have hang : Complex.arg (fg σ (fzc σ)) - (n : ℝ) * fth σ = -((n : ℝ) * fth σ + fpsi σ) - Real.pi
    := by
    unfold fpsi; ring
  rw [hang, Real.cos_sub_pi, Real.cos_neg]; ring

private theorem Mmain_eq_c0_integral {n : ℕ} (hn : 1 ≤ n) (σ c : ℝ)
    (hc : -c = ‖fg σ (fzc σ)‖ * Real.cos ((n : ℝ) * fth σ + fpsi σ)) :
    mmain n σ = -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
      ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) * c := by
  rw [MeasureTheory.integral_mul_const]
  have hbeta := integral_Ioi_beta_eq_wallisW (n := n) (k := 0) (p := 0) (by lia)
  simp only [pow_zero, one_mul, add_zero, Nat.sub_zero] at hbeta
  rw [hbeta]
  unfold mmain alphaCoeff
  rw [mul_assoc _ ‖fg σ (fzc σ)‖, ← hc]; ring

/-- Exact complex-cut remainder formula: isolates `I_cpx(n, σ) - M_n(σ)` as a single `Ioi 0`
integral. -/
theorem icpx_sub_Mmain {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    icpx n σ - mmain n σ =
      -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
        ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
          ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
            Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re := by
  set c0 : ℝ := (fg σ (fzc σ) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re
  have hM_int := Mmain_eq_c0_integral hn σ c0 (fg_fzc_mul_exp_re n σ)
  have hint1 := integrableOn_Icpx hn σ
  have hint2 : IntegrableOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (n + 1)) * c0) (Ioi (0 : ℝ)) :=
    by
    have h1 : ∀ x : ℝ, (Real.sqrt x / (1 + x) ^ (n + 1)) * c0 =
        (x ^ 0 * Real.sqrt x / (1 + x) ^ (n + 0 + 1)) * c0 := fun x => by
      simp only [pow_zero, one_mul, add_zero]
    simp_rw [h1]
    exact (integrableOn_beta_Ioi (n := n) (k := 0) (p := 0) (by lia)).mul_const c0
  have hsub_int : (∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
        (fg σ (fzc σ * (1 + (x : ℂ))) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) -
      (∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) * c0) =
      ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
        ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
          Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re := by
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    dsimp only [c0]
    rw [sub_mul, Complex.sub_re, mul_sub]
  rw [hM_int]; unfold icpx; rw [← mul_sub, hsub_int]

end RealRooted.BigDescents132.Lee
