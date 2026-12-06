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

public import RealRooted.CombinatorialExamples.BigDescents132.Coefficients
public import RealRooted.CombinatorialExamples.BigDescents132.Phase

/-!
# Envelopes for big-descents polynomials

Uniform bounds for the complex and real cut contributions.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology

/-! ### 1. Ray Expansion Coefficients & Envelope Quantities -/

/-- The ray expansion coefficient associated with the conjugate branch point. -/
noncomputable def fl0 (σ : ℝ) : ℂ :=
  -(fzc σ) / (starRingEnd ℂ (fzc σ) - fzc σ)

/-- The ray expansion coefficient associated with the smaller real branch point. -/
noncomputable def fl1 (σ : ℝ) : ℂ :=
  -(fzc σ) / ((fr1 σ : ℂ) - fzc σ)

/-- The ray expansion coefficient associated with the larger real branch point. -/
noncomputable def fl2 (σ : ℝ) : ℂ :=
  -(fzc σ) / ((fr2 σ : ℂ) - fzc σ)

/-- The ray expansion coefficient associated with the rational denominator. -/
noncomputable def fkap (σ : ℝ) : ℂ :=
  -((fs σ : ℂ) * fzc σ) / (1 - (fs σ : ℂ) * fzc σ)

/-- The first coefficient of the normalized ray-kernel comparison. -/
noncomputable def fd1 (σ : ℝ) : ℂ :=
  fl0 σ + fl1 σ + fl2 σ - 2 - 2 * fkap σ

/-- The second coefficient of the normalized ray-kernel comparison. -/
noncomputable def fd2 (σ : ℝ) : ℂ :=
  fl0 σ * fl1 σ + fl0 σ * fl2 σ + fl1 σ * fl2 σ - 1 - 4 * fkap σ - (fkap σ) ^ 2

/-- The third coefficient of the normalized ray-kernel comparison. -/
noncomputable def fd3 (σ : ℝ) : ℂ :=
  fl0 σ * fl1 σ * fl2 σ - 2 * fkap σ - 2 * (fkap σ) ^ 2

/-- The complex Ferrari factor with real part `√u + σ`. -/
noncomputable def fY (σ : ℝ) : ℂ :=
  ((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I

/-- The complex Ferrari factor with real part `σ² - c`. -/
noncomputable def fw (σ : ℝ) : ℂ :=
  ((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I

/-- The rationalized normalization factor for the ray-kernel estimate. -/
noncomputable def fT0 (σ : ℝ) : ℂ :=
  ((fs σ : ℂ) ^ 2) / (2 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fY σ * fw σ)

/-- The linear error envelope, with the negative-parameter correction. -/
noncomputable def fA (σ : ℝ) : ℝ :=
  if σ < 0 then (4 / 3 : ℝ) * ‖fd1 σ‖ else ‖fd1 σ‖

/-- The quadratic and cubic error envelope for the normalized ray kernel. -/
noncomputable def fQ (σ : ℝ) : ℝ :=
  if σ < 0 then (4 / 3 : ℝ) * ‖fd2 σ‖ + ‖fd3 σ‖ / ‖fkap σ‖ + 4 / 3
  else ‖fd2 σ‖ + ‖fd3 σ‖ / (2 * ‖fkap σ‖) + 1

/-- The relative gap between the two positive real branch points. -/
noncomputable def fym (σ : ℝ) : ℝ :=
  fr2 σ / fr1 σ - 1

/-- The first coefficient in the real-cut error estimate. -/
noncomputable def fKA (σ : ℝ) : ℝ :=
  Real.sqrt (fym σ) * ‖(fr1 σ : ℂ) - fzc σ‖ / (4 * fu σ * ‖fg σ (fzc σ)‖ * fr1 σ)

/-- The second coefficient in the real-cut error estimate. -/
noncomputable def fKB (σ : ℝ) : ℝ :=
  Real.sqrt (fym σ) / (4 * fu σ * ‖fg σ (fzc σ)‖)

/-- The cancellation-preserving real-cut envelope. -/
noncomputable def fM0 (σ : ℝ) : ℝ :=
  fs σ * Real.sqrt (fym σ) * ‖(fr1 σ : ℂ) - fzc σ‖ /
    (2 * fu σ * ‖fg σ (fzc σ)‖ * (fs σ * fr1 σ - 1))

/-! ### 2. Fundamental Algebraic Identities & Denominator Wedge -/

theorem fsu_add_inv (σ : ℝ) :
    fsu σ + (fsu σ)⁻¹ = 2 * ftau σ * Real.sqrt (ftau σ) := by
  have h1 : (fsu σ)⁻¹ = ftau σ * Real.sqrt (ftau σ) - σ * fc σ := by
    have hmul := fsu_mul_conj σ
    have hpos := (fsu_pos σ).ne'
    apply mul_left_cancel₀ hpos
    rw [mul_inv_cancel₀ hpos]; unfold fsu at hmul ⊢; linarith
  rw [h1]; unfold fsu; ring

theorem fs_div_fsu (σ : ℝ) :
    fs σ / fsu σ = 2 * ftau σ * Real.sqrt (ftau σ) := by
  have hpos := (fsu_pos σ).ne'
  have h : fs σ / fsu σ = fsu σ + (fsu σ)⁻¹ := by unfold fs fu; field_simp; ring
  rw [h, fsu_add_inv]

theorem fsu_lt_two_tau_sqrt (σ : ℝ) :
    fsu σ < 2 * ftau σ * Real.sqrt (ftau σ) := by
  linarith [fsu_add_inv σ, inv_pos.mpr (fsu_pos σ)]

theorem fsu_ge_tau_sqrt {σ : ℝ} (hσ : 0 ≤ σ) :
    ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := by
  unfold fsu; nlinarith [fc_pos σ]

theorem fsu_ge_two_tau_sqrt_sub {σ : ℝ} (hσ : 0 ≤ σ) :
    2 * ftau σ * Real.sqrt (ftau σ) - (ftau σ * Real.sqrt (ftau σ))⁻¹ ≤ fsu σ := by
  have h1 := fsu_add_inv σ
  have ht3 : 0 < ftau σ * Real.sqrt (ftau σ) := mul_pos (ftau_pos σ) (Real.sqrt_pos.mpr (ftau_pos
    σ))
  have hinv : (fsu σ)⁻¹ ≤ (ftau σ * Real.sqrt (ftau σ))⁻¹ := inv_anti₀ ht3 (fsu_ge_tau_sqrt hσ)
  linarith

theorem fY_im (σ : ℝ) : (fY σ).im = fdc σ := by unfold fY; simp
theorem fY_re (σ : ℝ) : (fY σ).re = fsu σ + σ := by unfold fY; simp

theorem fY_ne_zero (σ : ℝ) : fY σ ≠ 0 := by
  intro h; have := congrArg Complex.im h; rw [fY_im, Complex.zero_im] at this
  exact (fdc_pos σ).ne' this

theorem fY_norm_sq (σ : ℝ) : ‖fY σ‖ ^ 2 = (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, fY_re, fY_im]; ring

theorem fY_norm_pos (σ : ℝ) : 0 < ‖fY σ‖ := norm_pos_iff.mpr (fY_ne_zero σ)

theorem fw_norm_sq (σ : ℝ) : ‖fw σ‖ ^ 2 = 3 * (ftau σ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold fw; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  linarith [dr_free_factor_norm_sq σ]

theorem fw_norm (σ : ℝ) : ‖fw σ‖ = Real.sqrt 3 * ftau σ := by
  have hpos : 0 < Real.sqrt 3 * ftau σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ftau_pos σ)
  have hsq : ‖fw σ‖ ^ 2 = (Real.sqrt 3 * ftau σ) ^ 2 := by
    rw [fw_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg (fw σ)]

theorem fw_ne_zero (σ : ℝ) : fw σ ≠ 0 := by
  intro h; have := fw_norm σ; rw [h, norm_zero] at this
  have hpos : 0 < Real.sqrt 3 * ftau σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ftau_pos σ)
  linarith

theorem one_sub_fs_fzc_eq (σ : ℝ) :
    1 - (fs σ : ℂ) * fzc σ = -((fsu σ : ℂ) * fzc σ * fY σ) := by
  have hzc_mul : fzc σ * fzcInv σ = 1 := inv_mul_cancel₀ (fzcInv_ne_zero σ)
  have hre : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [fzcInv]
  have hfsC : (fs σ : ℂ) = 1 + (fsu σ : ℂ) ^ 2 := by unfold fs fu; push_cast; rfl
  conv_lhs => rw [← hzc_mul]
  rw [mul_comm (fs σ : ℂ), ← mul_sub, hre, hfsC]; unfold fY; push_cast; ring

theorem one_sub_fs_fzc_ne_zero (σ : ℝ) : 1 - (fs σ : ℂ) * fzc σ ≠ 0 := by
  rw [one_sub_fs_fzc_eq]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne') (fzc_ne_zero σ)) (fY_ne_zero σ))

theorem fkap_eq (σ : ℝ) : fkap σ = (fs σ : ℂ) / ((fsu σ : ℂ) * fY σ) := by
  unfold fkap; rw [one_sub_fs_fzc_eq]
  have hzc := fzc_ne_zero σ
  have hsu := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hY := fY_ne_zero σ
  field_simp [hzc, hsu, hY]

theorem fkap_ne_zero (σ : ℝ) : fkap σ ≠ 0 := by
  rw [fkap_eq]
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (fs_pos σ).ne')
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne') (fY_ne_zero σ))

theorem fkap_norm (σ : ℝ) : ‖fkap σ‖ = fs σ / (fsu σ * ‖fY σ‖) := by
  rw [fkap_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (fs_pos σ), abs_of_pos (fsu_pos σ)]

theorem fkap_norm_eq_tau (σ : ℝ) : ‖fkap σ‖ = 2 * ftau σ * Real.sqrt (ftau σ) / ‖fY σ‖ := by
  rw [fkap_norm, ← div_div, fs_div_fsu]

theorem fkap_re_eq (σ : ℝ) :
    (fkap σ).re = (fs σ / fsu σ) * (fsu σ + σ) / ‖fY σ‖ ^ 2 := by
  rw [fkap_eq]
  have hY := fY_ne_zero σ
  have hsu : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have h1 : (fs σ : ℂ) / ((fsu σ : ℂ) * fY σ) =
      (((fs σ / fsu σ : ℝ) : ℂ) * starRingEnd ℂ (fY σ)) / ((‖fY σ‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : fY σ * starRingEnd ℂ (fY σ) = ((‖fY σ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hN : ((‖fY σ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (fY_norm_pos σ)).ne'
    rw [div_eq_div_iff (mul_ne_zero hsu hY) hN, ← hmul]; push_cast; field_simp [hsu]
  rw [h1, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, fY_re, zero_mul, sub_zero]

theorem fkap_re_pos {σ : ℝ} (hσ : 0 ≤ σ) : 0 < (fkap σ).re := by
  rw [fkap_re_eq]
  exact div_pos (mul_pos (div_pos (fs_pos σ) (fsu_pos σ)) (by linarith [fsu_pos σ]))
    (sq_pos_of_pos (fY_norm_pos σ))

theorem fkap_wedge (σ : ℝ) : -(1 / 2 : ℝ) * ‖fkap σ‖ ≤ (fkap σ).re := by
  rw [fkap_re_eq, fkap_norm]
  have hYpos := fY_norm_pos σ
  have hY2 := sq_pos_of_pos hYpos
  have hfs_su : 0 < fs σ / fsu σ := div_pos (fs_pos σ) (fsu_pos σ)
  have hrew : -(1 / 2 : ℝ) * (fs σ / (fsu σ * ‖fY σ‖)) =
      (fs σ / fsu σ) * (-(1 / 2 : ℝ) * ‖fY σ‖) / ‖fY σ‖ ^ 2 := by
    field_simp [hYpos.ne', (fsu_pos σ).ne']
  rw [hrew, div_le_div_iff_of_pos_right hY2]
  refine mul_le_mul_of_nonneg_left ?_ hfs_su.le
  by_cases h0 : 0 ≤ fsu σ + σ
  · linarith
  · push Not at h0
    have hsq1 : (fsu σ + σ) ^ 2 < σ ^ 2 := by nlinarith [fsu_pos σ]
    have h3 : 3 * (fsu σ + σ) ^ 2 < (fdc σ) ^ 2 := by
      have htau : ftau σ = 1 + σ ^ 2 := rfl
      nlinarith [fdc_sq σ, fc_gt_tau_add_half σ]
    have h4 : (2 * (-(fsu σ + σ))) ^ 2 < ‖fY σ‖ ^ 2 := by rw [fY_norm_sq]; linarith
    nlinarith

theorem fT0_norm (σ : ℝ) :
    ‖fT0 σ‖ = 2 * (ftau σ) ^ 2 / (Real.sqrt 3 * fdc σ * ‖fY σ‖) := by
  unfold fT0
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fs_pos σ),
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fsu_pos σ),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm]
  have hfs : fs σ = 2 * ftau σ * Real.sqrt (ftau σ) * fsu σ := by
    have := fs_div_fsu σ; field_simp [(fsu_pos σ).ne'] at this ⊢; linarith
  rw [hfs]
  have ht3 : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt (ftau_pos σ).le
  have hsu := (fsu_pos σ).ne'; have htau := (ftau_pos σ).ne'
  have hdc := (fdc_pos σ).ne'; have hY := (fY_norm_pos σ).ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  field_simp [hsu, htau, hdc, hY, h3]
  ring_nf; rw [ht3]

theorem fg_zc_ne_zero (σ : ℝ) : fg σ (fzc σ) ≠ 0 := by
  intro h; have hsq := fg_zc_norm_sq σ
  rw [h, norm_zero, zero_pow (by norm_num)] at hsq
  have hnum : 0 < 2 * Real.sqrt 3 * ftau σ * fdc σ :=
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (ftau_pos σ))
      (fdc_pos σ)
  have hpos : 0 < 2 * Real.sqrt 3 * ftau σ * fdc σ /
      ((fsu σ) ^ 3 * fR σ * ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2)) :=
    div_pos hnum
      (mul_pos (mul_pos (pow_pos (fsu_pos σ) 3) (fR_pos σ))
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos σ))))
  linarith

theorem fg_zc_norm_pos (σ : ℝ) : 0 < ‖fg σ (fzc σ)‖ := norm_pos_iff.mpr (fg_zc_ne_zero σ)

theorem fym_pos (σ : ℝ) : 0 < fym σ := by
  unfold fym; rw [sub_pos, one_lt_div (fr1_pos σ)]; exact fr1_lt_fr2 σ

theorem fym_eq (σ : ℝ) :
    fym σ = 2 * fsu σ * fdr σ / (1 + fsu σ * (σ - fdr σ)) := by
  unfold fym fr1 fr2
  field_simp [(fr1_inv_pos σ).ne', (fr2_inv_pos σ).ne']; ring

theorem fR_sq_mul_fr1_fr2 (σ : ℝ) :
    (fR σ) ^ 2 * fr1 σ * fr2 σ = (fs σ)⁻¹ ^ 2 := by
  have hinv : ((fR σ) ^ 2 * fr1 σ * fr2 σ)⁻¹ = (fs σ) ^ 2 := by
    rw [mul_inv, mul_inv, ← inv_pow, fR_inv_sq]
    unfold fr1 fr2; rw [inv_inv, inv_inv]
    have hfs : fs σ = 1 + (fsu σ) ^ 2 := rfl
    have hsu2 := fsu_sq_sub_one σ
    have hc2 := fc_sq σ; have hdr2 := fdr_sq σ; have hdc2 := fdc_sq σ
    have htau : ftau σ = 1 + σ ^ 2 := rfl
    have hprod_r : (1 + fsu σ * (σ + fdr σ)) * (1 + fsu σ * (σ - fdr σ)) =
        1 + 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * ftau σ + 1 - 2 * fc σ) := by
      linear_combination -(fsu σ) ^ 2 * hdr2 - (fsu σ) ^ 2 * htau
    have hprod_c : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 =
        1 - 2 * fsu σ * σ + (fsu σ) ^ 2 * (2 * ftau σ + 1 + 2 * fc σ) := by
      linear_combination (fsu σ) ^ 2 * hdc2 - (fsu σ) ^ 2 * htau
    rw [mul_assoc, hprod_r, hprod_c, hfs]
    linear_combination
      4 * (fsu σ) ^ 2 * htau - 4 * (fsu σ) ^ 4 * hc2 - 4 * (fsu σ) ^ 2 * hsu2
  rw [← inv_inv ((fR σ) ^ 2 * fr1 σ * fr2 σ), hinv, inv_pow]

theorem fR_mul_sqrt_fr1_fr2_inv (σ : ℝ) :
    (fR σ * Real.sqrt (fr1 σ * fr2 σ))⁻¹ = fs σ := by
  have hpos : 0 < fR σ * Real.sqrt (fr1 σ * fr2 σ) :=
    mul_pos (fR_pos σ) (Real.sqrt_pos.mpr (mul_pos (fr1_pos σ) (fr2_pos σ)))
  have hsq : (fR σ * Real.sqrt (fr1 σ * fr2 σ)) ^ 2 = (fs σ)⁻¹ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos (fr1_pos σ) (fr2_pos σ)).le, ← mul_assoc]
    exact fR_sq_mul_fr1_fr2 σ
  have hval : fR σ * Real.sqrt (fr1 σ * fr2 σ) = (fs σ)⁻¹ := by
    nlinarith [inv_pos.mpr (fs_pos σ)]
  rw [hval, inv_inv]

/-! ### 3. Exact `d_r`-Free Identities for `d_1, d_2, d_3` via Taylor Expansion of `Δ` -/

private theorem poly3_const_eq {A B a1 a2 a3 b1 b2 b3 : ℂ}
    (h : ∀ t : ℂ, t ≠ 0 → A * (1 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) = B + b1 * t + b2 * t ^ 2 + b3
      * t ^ 3) :
    A = B := by
  have h1 := h 1 (by norm_num)
  have hm1 := h (-1) (by norm_num)
  have h2 := h 2 (by norm_num)
  have hm2 := h (-2) (by norm_num)
  linear_combination (1 / 6 : ℂ) * (4 * (h1 + hm1) - (h2 + hm2))

private theorem Delta_taylor_eval_alg {z c1 c2 c3 Z s x : ℂ}
    (hz : z ≠ 0) (hzZ : z * Z = 1) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (h1 : c1 ≠ z) (h2 : c2 ≠ z) (h3 : c3 ≠ z)
    (hprod : ∀ w : ℂ, delta w s = (1 - w / z) * (1 - w / c1) * (1 - w / c2) * (1 - w / c3)) :
    (1 + (-z / (c1 - z)) * x) * (1 + (-z / (c2 - z)) * x) * (1 + (-z / (c3 - z)) * x) =
      (4 * (s ^ 2 - 3 * s ^ 2 * Z + 3 * s * Z ^ 2 - Z ^ 3) +
       6 * s * (s - 2 * s * Z + Z ^ 2) * x +
       4 * s ^ 2 * (1 - Z) * x ^ 2 + s ^ 2 * x ^ 3) /
      (4 * (s ^ 2 - 3 * s ^ 2 * Z + 3 * s * Z ^ 2 - Z ^ 3)) := by
  set D1 : ℂ := 4 * (s ^ 2 - 3 * s ^ 2 * Z + 3 * s * Z ^ 2 - Z ^ 3)
  set D2 : ℂ := 6 * s * (s - 2 * s * Z + Z ^ 2)
  set D3 : ℂ := 4 * s ^ 2 * (1 - Z)
  set D4 : ℂ := s ^ 2
  set l0 : ℂ := -z / (c1 - z)
  set l1 : ℂ := -z / (c2 - z)
  set l2 : ℂ := -z / (c3 - z)
  have hfac_ne : ∀ a : ℂ, a ≠ 0 → a ≠ z → 1 - z / a ≠ 0 := by
    intro a ha haz h0; apply haz
    have h1' : 1 = z / a := sub_eq_zero.mp h0
    rw [eq_div_iff ha, one_mul] at h1'; exact h1'
  have hlin : ∀ (a : ℂ) (ha : a ≠ 0) (haz : a ≠ z) (t : ℂ),
      1 - z * (1 + t) / a = (1 - z / a) * (1 + (-z / (a - z)) * t) := by
    intro a ha haz t
    have hsub : a - z ≠ 0 := sub_ne_zero.mpr haz
    field_simp [ha, hsub]; ring
  set P0 : ℂ := (1 - z / c1) * (1 - z / c2) * (1 - z / c3)
  have hP0_ne : P0 ≠ 0 := mul_ne_zero (mul_ne_zero (hfac_ne c1 hc1 h1) (hfac_ne c2 hc2 h2)) (hfac_ne
    c3 hc3 h3)
  have hDz0 : delta z s = 0 := by rw [hprod z, div_self hz, sub_self, zero_mul, zero_mul, zero_mul]
  have hD_fact : ∀ t : ℂ, delta (z * (1 + t)) s = -t * P0 * ((1 + l0 * t) * (1 + l1 * t) * (1 + l2 *
    t)) := by
    intro t; rw [hprod (z * (1 + t))]
    have h0 : 1 - z * (1 + t) / z = -t := by field_simp [hz]; ring
    rw [h0, hlin c1 hc1 h1 t, hlin c2 hc2 h2 t, hlin c3 hc3 h3 t]
    dsimp only [P0, l0, l1, l2]; ring
  have hD_poly : ∀ t : ℂ, delta (z * (1 + t)) s = t * z ^ 4 * (D1 + D2 * t + D3 * t ^ 2 + D4 * t ^
    3) := by
    intro t
    have hdiff : delta (z * (1 + t)) s - delta z s = t * z ^ 4 * (D1 + D2 * t + D3 * t ^ 2 + D4 * t
      ^ 3) := by
      unfold delta; dsimp only [D1, D2, D3, D4]
      have hZ2 : z ^ 2 * Z ^ 2 = 1 := by linear_combination (z * Z + 1) * hzZ
      have hZ3 : z ^ 3 * Z ^ 3 = 1 := by linear_combination (z ^ 2 * Z ^ 2 + z * Z + 1) * hzZ
      linear_combination
        4 * t * z * hZ3 - 12 * s * t * z ^ 2 * hZ2 + 12 * s ^ 2 * t * z ^ 3 * hzZ -
        6 * s * t ^ 2 * z ^ 2 * hZ2 + 12 * s ^ 2 * t ^ 2 * z ^ 3 * hzZ +
        4 * s ^ 2 * t ^ 3 * z ^ 3 * hzZ
    rw [hDz0, sub_zero] at hdiff; exact hdiff
  have hP0_eq : -P0 = z ^ 4 * D1 := by
    refine poly3_const_eq
      (a1 := l0 + l1 + l2) (a2 := l0 * l1 + l0 * l2 + l1 * l2) (a3 := l0 * l1 * l2)
      (b1 := z ^ 4 * D2) (b2 := z ^ 4 * D3) (b3 := z ^ 4 * D4) fun t ht => ?_
    have hdiv : -P0 * ((1 + l0 * t) * (1 + l1 * t) * (1 + l2 * t)) =
        z ^ 4 * (D1 + D2 * t + D3 * t ^ 2 + D4 * t ^ 3) := by
      apply mul_left_cancel₀ ht; linear_combination (hD_fact t).symm.trans (hD_poly t)
    linear_combination hdiv
  have hD1_ne : D1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hP0_eq; exact hP0_ne (neg_eq_zero.mp hP0_eq)
  by_cases hx : x = 0
  · subst hx; simp [div_self hD1_ne]
  · have ht1 : -P0 * ((1 + l0 * x) * (1 + l1 * x) * (1 + l2 * x)) =
        z ^ 4 * (D1 + D2 * x + D3 * x ^ 2 + D4 * x ^ 3) := by
      apply mul_left_cancel₀ hx; linear_combination (hD_fact x).symm.trans (hD_poly x)
    rw [hP0_eq] at ht1
    have ht2 : D1 * ((1 + l0 * x) * (1 + l1 * x) * (1 + l2 * x)) =
        D1 + D2 * x + D3 * x ^ 2 + D4 * x ^ 3 :=
      mul_left_cancel₀ (pow_ne_zero 4 hz) (by linear_combination ht1)
    rw [eq_div_iff hD1_ne]; linear_combination ht2

private theorem Delta_taylor_eval (σ : ℝ) (x : ℂ) :
    (1 + fl0 σ * x) * (1 + fl1 σ * x) * (1 + fl2 σ * x) =
      (4 * ((fs σ : ℂ) ^ 2 - 3 * (fs σ : ℂ) ^ 2 * fzcInv σ + 3 * (fs σ : ℂ) * (fzcInv σ) ^ 2 -
        (fzcInv σ) ^ 3) +
       6 * (fs σ : ℂ) * ((fs σ : ℂ) - 2 * (fs σ : ℂ) * fzcInv σ + (fzcInv σ) ^ 2) * x +
       4 * (fs σ : ℂ) ^ 2 * (1 - fzcInv σ) * x ^ 2 + (fs σ : ℂ) ^ 2 * x ^ 3) /
      (4 * ((fs σ : ℂ) ^ 2 - 3 * (fs σ : ℂ) ^ 2 * fzcInv σ + 3 * (fs σ : ℂ) * (fzcInv σ) ^ 2 -
        (fzcInv σ) ^ 3)) := by
  have hc_ne : starRingEnd ℂ (fzc σ) ≠ fzc σ := by
    intro h; have him := congrArg Complex.im h; rw [Complex.conj_im] at him; linarith [fzc_im_pos σ]
  have hr1_ne : (fr1 σ : ℂ) ≠ fzc σ := by
    intro h; have him := congrArg Complex.im h; rw [Complex.ofReal_im] at him; linarith [fzc_im_pos
      σ]
  have hr2_ne : (fr2 σ : ℂ) ≠ fzc σ := by
    intro h; have him := congrArg Complex.im h; rw [Complex.ofReal_im] at him; linarith [fzc_im_pos
      σ]
  have hprod : ∀ w : ℂ, delta w (fs σ) =
      (1 - w / fzc σ) * (1 - w / starRingEnd ℂ (fzc σ)) *
      (1 - w / (fr1 σ : ℂ)) * (1 - w / (fr2 σ : ℂ)) := by
    intro w
    unfold delta
    rw [Delta_eq_prod_inv σ w]
    have h1 : w / fzc σ = w * fzcInv σ := by unfold fzc; rw [div_inv_eq_mul]
    have h2 : w / starRingEnd ℂ (fzc σ) = w * starRingEnd ℂ (fzcInv σ) := by
      unfold fzc; rw [map_inv₀, div_inv_eq_mul]
    have h3 : w / (fr1 σ : ℂ) = w * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ) := by
      unfold fr1; rw [Complex.ofReal_inv, div_inv_eq_mul]
    have h4 : w / (fr2 σ : ℂ) = w * ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ) := by
      unfold fr2; rw [Complex.ofReal_inv, div_inv_eq_mul]
    rw [h1, h2, h3, h4]
  have hzZ : fzc σ * fzcInv σ = 1 := by unfold fzc; exact inv_mul_cancel₀ (fzcInv_ne_zero σ)
  unfold fl0 fl1 fl2
  exact Delta_taylor_eval_alg (fzc_ne_zero σ) hzZ
    (by simp [fzc_ne_zero σ]) (Complex.ofReal_ne_zero.mpr (fr1_pos σ).ne')
    (Complex.ofReal_ne_zero.mpr (fr2_pos σ).ne') hc_ne hr1_ne hr2_ne hprod

private theorem D1_eq_Y_w (σ : ℝ) :
    let Z := fzcInv σ
    let s : ℂ := (fs σ : ℂ)
    4 * (s ^ 2 - 3 * s ^ 2 * Z + 3 * s * Z ^ 2 - Z ^ 3) =
      8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * Z * fw σ := by
  intro Z s
  have hZ : Z = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Z, fzcInv]
  have hs : s = 1 + (fsu σ : ℂ) ^ 2 := by dsimp only [s]; unfold fs fu; push_cast; rfl
  have hsu2R := fsu_sq_sub_one σ
  have hdc2R := fdc_sq σ
  have hc2R := fc_sq σ
  have htR : ftau σ = 1 + σ ^ 2 := rfl
  have hre_eq : 4 * (fsu σ) ^ 2 * (fsu σ * ((σ + fsu σ) ^ 3 - 3 * (σ + fsu σ) * (fdc σ) ^ 2) -
      (1 + (fsu σ) ^ 2) ^ 2) =
      8 * (fsu σ) ^ 3 * fdc σ * (fsu σ * fdc σ * (σ ^ 2 - fc σ) - (1 - fsu σ * σ) * (σ * fdc σ)) :=
        by
    have hmul_dc : 8 * (fsu σ) ^ 3 * fdc σ * (fsu σ * fdc σ * (σ ^ 2 - fc σ) - (1 - fsu σ * σ) * (σ
      * fdc σ)) =
        8 * (fsu σ) ^ 3 * (fdc σ) ^ 2 * (fsu σ * (σ ^ 2 - fc σ) - (1 - fsu σ * σ) * σ) := by ring
    rw [hmul_dc, hdc2R, htR]
    have hc2' : (fc σ) ^ 2 = (1 + σ ^ 2) ^ 2 + (1 + σ ^ 2) + 1 := by rw [hc2R, htR]
    linear_combination 16 * (fsu σ) ^ 4 * hc2' + 4 * (fsu σ) ^ 2 * (3 * σ * fsu σ + 1) * hsu2R
  have him_eq : 4 * (fsu σ) ^ 2 * (fsu σ * (3 * (σ + fsu σ) ^ 2 * fdc σ - (fdc σ) ^ 3)) =
      8 * (fsu σ) ^ 3 * fdc σ * ((1 - fsu σ * σ) * (σ ^ 2 - fc σ) + fsu σ * fdc σ * (σ * fdc σ)) :=
        by
    have h1 : 4 * (fsu σ) ^ 3 * (3 * (σ + fsu σ) ^ 2 - (fdc σ) ^ 2) =
        8 * (fsu σ) ^ 3 * ((1 - fsu σ * σ) * (σ ^ 2 - fc σ) + fsu σ * σ * (fdc σ) ^ 2) := by
      rw [hdc2R, htR]
      linear_combination 12 * (fsu σ) ^ 3 * hsu2R
    linear_combination fdc σ * h1
  have hLHS : 4 * (s ^ 2 - 3 * s ^ 2 * Z + 3 * s * Z ^ 2 - Z ^ 3) =
      (((4 * (fsu σ) ^ 2 * (fsu σ * ((σ + fsu σ) ^ 3 - 3 * (σ + fsu σ) * (fdc σ) ^ 2) -
        (1 + (fsu σ) ^ 2) ^ 2) : ℝ) : ℂ)) +
      (((4 * (fsu σ) ^ 2 * (fsu σ * (3 * (σ + fsu σ) ^ 2 * fdc σ - (fdc σ) ^ 3)) : ℝ) : ℂ)) *
        Complex.I := by
    rw [hZ, hs]; push_cast
    linear_combination
      (4 * (fsu σ : ℂ) ^ 3 * (3 * ((σ : ℂ) + (fsu σ : ℂ)) * (fdc σ : ℂ) ^ 2 +
        (fdc σ : ℂ) ^ 3 * Complex.I)) * (Complex.I_sq)
  have hRHS : 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * Z * fw σ =
      (((8 * (fsu σ) ^ 3 * fdc σ * (fsu σ * fdc σ * (σ ^ 2 - fc σ) - (1 - fsu σ * σ) * (σ * fdc σ))
        : ℝ) : ℂ)) +
      (((8 * (fsu σ) ^ 3 * fdc σ * ((1 - fsu σ * σ) * (σ ^ 2 - fc σ) + fsu σ * fdc σ * (σ * fdc σ))
        : ℝ) : ℂ)) * Complex.I := by
    rw [hZ]; unfold fw; push_cast
    linear_combination
      8 * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * ((1 - (fsu σ : ℂ) * (σ : ℂ)) * ((σ : ℂ) * (fdc σ : ℂ)) -
        (fsu σ : ℂ) * (fdc σ : ℂ) * ((σ : ℂ) ^ 2 - (fc σ : ℂ)) -
        (fsu σ : ℂ) * (fdc σ : ℂ) * ((σ : ℂ) * (fdc σ : ℂ)) * Complex.I) * Complex.I_sq
  rw [hLHS, hRHS, hre_eq, him_eq]

theorem elementary_sym_eq (σ : ℝ) :
    let D1 : ℂ := 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * fzcInv σ * fw σ
    let Z := fzcInv σ
    let s : ℂ := (fs σ : ℂ)
    fl0 σ + fl1 σ + fl2 σ = (6 * s * (s - 2 * s * Z + Z ^ 2)) / D1 ∧
    fl0 σ * fl1 σ + fl0 σ * fl2 σ + fl1 σ * fl2 σ = (4 * s ^ 2 * (1 - Z)) / D1 ∧
    fl0 σ * fl1 σ * fl2 σ = s ^ 2 / D1 := by
  intro D1 Z s
  have hD1_raw := D1_eq_Y_w σ
  dsimp only at hD1_raw
  have hD1_ne : D1 ≠ 0 := by
    dsimp only [D1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Complex.I_ne_zero)
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne')))
      (Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne')) (fzcInv_ne_zero σ)) (fw_ne_zero σ)
  have hpoly : ∀ x : ℂ,
      (fl0 σ + fl1 σ + fl2 σ) * x + (fl0 σ * fl1 σ + fl0 σ * fl2 σ + fl1 σ * fl2 σ) * x ^ 2 +
        (fl0 σ * fl1 σ * fl2 σ) * x ^ 3 =
      ((6 * s * (s - 2 * s * Z + Z ^ 2)) / D1) * x +
      ((4 * s ^ 2 * (1 - Z)) / D1) * x ^ 2 + (s ^ 2 / D1) * x ^ 3 := by
    intro x
    have ht := Delta_taylor_eval σ x
    rw [hD1_raw] at ht
    have hL : (1 + fl0 σ * x) * (1 + fl1 σ * x) * (1 + fl2 σ * x) =
        1 + (fl0 σ + fl1 σ + fl2 σ) * x + (fl0 σ * fl1 σ + fl0 σ * fl2 σ + fl1 σ * fl2 σ) * x ^ 2 +
          (fl0 σ * fl1 σ * fl2 σ) * x ^ 3 := by ring
    have hR : (D1 + 6 * s * (s - 2 * s * Z + Z ^ 2) * x + 4 * s ^ 2 * (1 - Z) * x ^ 2 + s ^ 2 * x ^
      3) / D1 =
        1 + ((6 * s * (s - 2 * s * Z + Z ^ 2)) / D1) * x +
        ((4 * s ^ 2 * (1 - Z)) / D1) * x ^ 2 + (s ^ 2 / D1) * x ^ 3 := by
      field_simp [hD1_ne]
    rw [hL, hR] at ht; linear_combination ht
  have h1 := hpoly 1; have hm1 := hpoly (-1); have h2 := hpoly 2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 6 : ℂ) * (6 * h1 - 2 * hm1 - h2)
  · linear_combination (1 / 2 : ℂ) * (h1 + hm1)
  · linear_combination (1 / 6 : ℂ) * (h2 - 3 * h1 - hm1)

theorem fd1_eq_T0 (σ : ℝ) :
    fd1 σ = -2 - fkap σ / 2 + (3 / 2 : ℂ) * fT0 σ := by
  rcases elementary_sym_eq σ with ⟨hE1, _, _⟩
  have hsu : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hdc : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
  have hZ : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
  have hY : fY σ ≠ 0 := fY_ne_zero σ
  have hw : fw σ ≠ 0 := fw_ne_zero σ
  set D1 : ℂ := 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * fzcInv σ * fw σ
  have hD1_ne : D1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 3 hsu)) hdc) hZ) hw
  have hs_eq : (fs σ : ℂ) = 1 + (fsu σ : ℂ) ^ 2 := by unfold fs fu; push_cast; rfl
  have hZ_eq : fzcInv σ = (fs σ : ℂ) - (fsu σ : ℂ) * fY σ := by
    have hre : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [fzcInv]
    rw [hre, hs_eq]; unfold fY; push_cast; ring
  have hD1_Y : D1 = 4 * (fsu σ : ℂ) ^ 2 * ((fsu σ : ℂ) * (fY σ) ^ 3 - (fs σ : ℂ) ^ 2) := by
    have h := D1_eq_Y_w σ; dsimp only at h
    rw [show D1 = 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * fzcInv σ * fw σ from rfl,
      ← h, hZ_eq, hs_eq]; ring
  have hT0_D1 : fT0 σ = (4 * (fsu σ : ℂ) * fzcInv σ * (fs σ : ℂ) ^ 2) / (fY σ * D1) := by
    unfold fT0; dsimp only [D1]; field_simp [hsu, hdc, hZ, hY, hw, Complex.I_ne_zero]; ring
  have hgoal : fl0 σ + fl1 σ + fl2 σ - (3 / 2 : ℂ) * fkap σ = (3 / 2 : ℂ) * fT0 σ := by
    rw [hE1, fkap_eq, hT0_D1]
    field_simp [hsu, hY, hD1_ne]
    rw [hD1_Y, hZ_eq, hs_eq]; ring
  unfold fd1; linear_combination hgoal

theorem fd2_eq_T0 (σ : ℝ) :
    fd2 σ = -1 - 4 * fkap σ + (fkap σ + 1) * fT0 σ := by
  rcases elementary_sym_eq σ with ⟨_, hE2, _⟩
  have hsu : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hdc : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
  have hZ : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
  have hY : fY σ ≠ 0 := fY_ne_zero σ
  have hw : fw σ ≠ 0 := fw_ne_zero σ
  set D1 : ℂ := 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * fzcInv σ * fw σ
  have hD1_ne : D1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 3 hsu)) hdc) hZ) hw
  have hs_eq : (fs σ : ℂ) = 1 + (fsu σ : ℂ) ^ 2 := by unfold fs fu; push_cast; rfl
  have hZ_eq : fzcInv σ = (fs σ : ℂ) - (fsu σ : ℂ) * fY σ := by
    have hre : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [fzcInv]
    rw [hre, hs_eq]; unfold fY; push_cast; ring
  have hD1_Y : D1 = 4 * (fsu σ : ℂ) ^ 2 * ((fsu σ : ℂ) * (fY σ) ^ 3 - (fs σ : ℂ) ^ 2) := by
    have h := D1_eq_Y_w σ; dsimp only at h
    rw [show D1 = 8 * Complex.I * (fsu σ : ℂ) ^ 3 * (fdc σ : ℂ) * fzcInv σ * fw σ from rfl,
      ← h, hZ_eq, hs_eq]; ring
  have hT0_D1 : fT0 σ = (4 * (fsu σ : ℂ) * fzcInv σ * (fs σ : ℂ) ^ 2) / (fY σ * D1) := by
    unfold fT0; dsimp only [D1]; field_simp [hsu, hdc, hZ, hY, hw, Complex.I_ne_zero]; ring
  have hgoal : fl0 σ * fl1 σ + fl0 σ * fl2 σ + fl1 σ * fl2 σ - (fkap σ) ^ 2 =
      (fkap σ + 1) * fT0 σ := by
    rw [hE2, fkap_eq, hT0_D1]
    field_simp [hsu, hY, hD1_ne]
    rw [hD1_Y, hZ_eq, hs_eq]; ring
  unfold fd2; linear_combination hgoal

theorem fd3_div_fkap_eq (σ : ℝ) :
    fd3 σ / fkap σ = -2 - 2 * fkap σ +
      ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw σ) := by
  rcases elementary_sym_eq σ with ⟨_, _, hE3⟩
  unfold fd3; rw [hE3, fkap_eq]
  have hsu : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hdc : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
  have hZ : fzcInv σ ≠ 0 := fzcInv_ne_zero σ
  have hY : fY σ ≠ 0 := fY_ne_zero σ
  have hw : fw σ ≠ 0 := fw_ne_zero σ
  have hfs : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
  field_simp [hsu, hdc, hZ, hY, hw, hfs]; ring

/-- Exact cancellation-free identity for `3 T_0 - κ - 1 = 2 (d_1 + 3/2)`. -/
theorem three_fT0_sub_fkap_sub_one (σ : ℝ) :
    (3 * fT0 σ - fkap σ - 1) * (2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ) =
      (((3 * (fsu σ) ^ 2 + 6 * σ * fsu σ * (ftau σ + fc σ + 2) +
          4 * (ftau σ) ^ 2 * (ftau σ - fc σ) + 2 * ftau σ * fc σ - 4 * fc σ - 7 : ℝ) : ℂ)) +
      (((fdc σ * (4 * σ * ftau σ * (fc σ - ftau σ - 1) + 2 * σ * (fc σ + 1) +
          6 * fsu σ * (fc σ - ftau σ + 1)) : ℝ) : ℂ)) * Complex.I := by
  rw [fkap_eq]; unfold fT0
  have hsu : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
  have hdc : (fdc σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fdc_pos σ).ne'
  have hY : fY σ ≠ 0 := fY_ne_zero σ
  have hw : fw σ ≠ 0 := fw_ne_zero σ
  have hLHS : (3 * ((fs σ : ℂ) ^ 2 / (2 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fY σ * fw σ))
    -
      (fs σ : ℂ) / ((fsu σ : ℂ) * fY σ) - 1) * (2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ) =
      (3 * (fs σ : ℂ) ^ 2 - 2 * Complex.I * (fsu σ : ℂ) * (fdc σ : ℂ) * fw σ *
        ((fs σ : ℂ) + (fsu σ : ℂ) * fY σ)) / (fsu σ : ℂ) ^ 2 := by
    field_simp [hsu, hdc, hY, hw, Complex.I_ne_zero]; ring
  rw [hLHS, div_eq_iff (pow_ne_zero 2 hsu)]
  have hs : (fs σ : ℂ) = 1 + (fsu σ : ℂ) ^ 2 := by unfold fs fu; push_cast; rfl
  have hsu2R := fsu_sq_sub_one σ
  have hc2R := fc_sq σ; have hdc2R := fdc_sq σ; have htR : ftau σ = 1 + σ ^ 2 := rfl
  have hc2' : (fc σ) ^ 2 = (1 + σ ^ 2) ^ 2 + (1 + σ ^ 2) + 1 := by rw [hc2R, htR]
  have hre : 3 * (1 + (fsu σ) ^ 2) ^ 2 +
      2 * fsu σ * (fdc σ) ^ 2 * (σ * (1 + (fsu σ) ^ 2 + fsu σ * (fsu σ + σ)) + (σ ^ 2 - fc σ) * fsu
        σ) =
      (3 * (fsu σ) ^ 2 + 6 * σ * fsu σ * (ftau σ + fc σ + 2) +
        4 * (ftau σ) ^ 2 * (ftau σ - fc σ) + 2 * ftau σ * fc σ - 4 * fc σ - 7) * (fsu σ) ^ 2 := by
    rw [hdc2R, htR]
    linear_combination
      (4 * (fc σ) ^ 2 * σ ^ 2 - 4 * (fc σ) ^ 2 + 2 * fc σ * σ * fsu σ - 4 * σ ^ 6 - 8 * σ ^ 4 -
        2 * σ ^ 3 * fsu σ - 6 * σ * fsu σ + 9) * hsu2R +
      (4 * (σ - 1) * (σ + 1) * (2 * fc σ * σ * fsu σ + 1)) * hc2'
  have him : -(2 * fsu σ * fdc σ * ((σ ^ 2 - fc σ) * (1 + (fsu σ) ^ 2 + fsu σ * (fsu σ + σ)) -
        σ * fsu σ * (fdc σ) ^ 2)) =
      fdc σ * (4 * σ * ftau σ * (fc σ - ftau σ - 1) + 2 * σ * (fc σ + 1) +
        6 * fsu σ * (fc σ - ftau σ + 1)) * (fsu σ) ^ 2 := by
    have hbase : -(2 * fsu σ * ((σ ^ 2 - fc σ) * (1 + (fsu σ) ^ 2 + fsu σ * (fsu σ + σ)) -
        σ * fsu σ * (fdc σ) ^ 2)) =
        (4 * σ * ftau σ * (fc σ - ftau σ - 1) + 2 * σ * (fc σ + 1) +
          6 * fsu σ * (fc σ - ftau σ + 1)) * (fsu σ) ^ 2 := by
      rw [hdc2R, htR]
      linear_combination
        (-2 * (2 * (fc σ) ^ 2 * σ + fc σ * fsu σ - 2 * σ ^ 5 - 6 * σ ^ 3 - σ ^ 2 * fsu σ - 6 * σ)) *
          hsu2R +
        (-4 * σ * (2 * fc σ * σ * fsu σ + 1)) * hc2'
    linear_combination fdc σ * hbase
  have hL : 3 * (fs σ : ℂ) ^ 2 - 2 * Complex.I * (fsu σ : ℂ) * (fdc σ : ℂ) * fw σ *
        ((fs σ : ℂ) + (fsu σ : ℂ) * fY σ) =
      (((3 * (1 + (fsu σ) ^ 2) ^ 2 + 2 * fsu σ * (fdc σ) ^ 2 *
          (σ * (1 + (fsu σ) ^ 2 + fsu σ * (fsu σ + σ)) + (σ ^ 2 - fc σ) * fsu σ) : ℝ) : ℂ)) +
      (((-(2 * fsu σ * fdc σ * ((σ ^ 2 - fc σ) * (1 + (fsu σ) ^ 2 + fsu σ * (fsu σ + σ)) -
          σ * fsu σ * (fdc σ) ^ 2)) : ℝ) : ℂ)) * Complex.I := by
    rw [hs]; unfold fY fw; push_cast
    linear_combination
      -(2 * (fsu σ : ℂ) * (fdc σ : ℂ) ^ 2 * ((σ : ℂ) * (1 + (fsu σ : ℂ) ^ 2 + (fsu σ : ℂ) * ((fsu σ
        : ℂ) + (σ : ℂ))) +
        ((σ : ℂ) ^ 2 - (fc σ : ℂ)) * (fsu σ : ℂ) +
        (σ : ℂ) * (fsu σ : ℂ) * (fdc σ : ℂ) * Complex.I)) * Complex.I_sq
  rw [hL, hre, him]; push_cast; ring

theorem fKB_sq_eq (σ : ℝ) :
    (fKB σ) ^ 2 = fR σ * ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) /
      (16 * (fdc σ) ^ 2 * (1 + fsu σ * (σ - fdr σ))) := by
  unfold fKB
  rw [div_pow, Real.sq_sqrt (fym_pos σ).le, fym_eq, mul_pow, mul_pow, fg_zc_norm_sq]
  unfold fu
  have hsu := (fsu_pos σ).ne'; have hdc := (fdc_pos σ).ne'
  have htau := (ftau_pos σ).ne'; have hR := (fR_pos σ).ne'
  have hr2 := (fr2_inv_pos σ).ne'
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hY : (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos σ))).ne'
  have hdr_eq : fdr σ = Real.sqrt 3 * ftau σ / fdc σ := by
    rw [eq_div_iff hdc]; exact fdr_mul_fdc σ
  rw [show 2 * fsu σ * fdr σ = 2 * fsu σ * (Real.sqrt 3 * ftau σ / fdc σ) by rw [hdr_eq]]
  field_simp [hsu, hdc, htau, hR, hr2, h3, hY]; ring

theorem fKA_div_sin_eq (σ : ℝ) :
    fKA σ / Real.sin (fth σ) =
      fKB σ * Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / fdc σ := by
  unfold fKA fKB
  rw [sin_fth]
  have hnorm : ‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ =
      fR σ * fsu σ * Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) := by
    have h1 : (fr1 σ : ℂ) - fzc σ = fzc σ * (fr1 σ : ℂ) * (fzcInv σ - ((1 + fsu σ * (σ + fdr σ) : ℝ)
      : ℂ)) := by
      have hz : fzc σ * fzcInv σ = 1 := inv_mul_cancel₀ (fzcInv_ne_zero σ)
      have hrR : fr1 σ * (1 + fsu σ * (σ + fdr σ)) = 1 := inv_mul_cancel₀ (fr1_inv_pos σ).ne'
      have hr : (fr1 σ : ℂ) * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ) = 1 := by exact_mod_cast hrR
      linear_combination fzc σ * hr - (fr1 σ : ℂ) * hz
    have hdiff : fzcInv σ - ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ) =
        -((fsu σ : ℂ) * (((2 * σ + fdr σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I)) := by
      apply Complex.ext
      · simp [fzcInv]; ring
      · simp [fzcInv]
    rw [h1, hdiff, norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (fr1_pos σ), abs_of_pos (fsu_pos σ)]
    have hRdef : ‖fzc σ‖ = fR σ := rfl
    have hrt : ‖((2 * σ + fdr σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I‖ =
        Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) := by
      have hsq : ‖((2 * σ + fdr σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I‖ ^ 2 =
          (Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]; simp; ring
      nlinarith [norm_nonneg (((2 * σ + fdr σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I),
        Real.sqrt_nonneg ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2)]
    rw [hRdef, hrt]; field_simp [(fr1_pos σ).ne']
  have hfu := (fu_pos σ).ne'; have hgz := (fg_zc_norm_pos σ).ne'
  have hr1 := (fr1_pos σ).ne'; have hsu := (fsu_pos σ).ne'
  have hdc := (fdc_pos σ).ne'; have hR := (fR_pos σ).ne'
  have hrew : Real.sqrt (fym σ) * ‖(fr1 σ : ℂ) - fzc σ‖ / (4 * fu σ * ‖fg σ (fzc σ)‖ * fr1 σ) =
      (Real.sqrt (fym σ) / (4 * fu σ * ‖fg σ (fzc σ)‖)) * (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) := by
    field_simp [hfu, hgz, hr1]
  rw [hrew, hnorm]; field_simp [hsu, hdc, hR]

theorem fM0_half_sq_eq (σ : ℝ) :
    (fM0 σ / 2) ^ 2 =
      (fKB σ) ^ 2 * (fs σ * fR σ) ^ 2 * ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) /
        (fsu σ - σ - fdr σ) ^ 2 := by
  have hsub : fs σ * fr1 σ - 1 = fsu σ * (fsu σ - σ - fdr σ) * fr1 σ := by
    have hmul : fr1 σ * (1 + fsu σ * (σ + fdr σ)) = 1 := inv_mul_cancel₀ (fr1_inv_pos σ).ne'
    unfold fs fu; linear_combination hmul
  have hsub_pos : 0 < fs σ * fr1 σ - 1 := by
    have h2 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
    rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2; linarith
  have hsu_sub_pos : 0 < fsu σ - σ - fdr σ := by
    have hpos : 0 < fsu σ * (fsu σ - σ - fdr σ) * fr1 σ := hsub ▸ hsub_pos
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hpos (fr1_pos σ).le) (fsu_pos σ).le
  have hKA_rel : fM0 σ / 2 = fKA σ * (fs σ / (fsu σ * (fsu σ - σ - fdr σ))) := by
    unfold fM0 fKA; rw [hsub]
    field_simp [(fu_pos σ).ne', (fg_zc_norm_pos σ).ne', (fr1_pos σ).ne', (fsu_pos σ).ne',
      hsu_sub_pos.ne']
    ring
  have hKA_val : fKA σ = fKB σ * fsu σ * fR σ * Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) := by
    have h1 := congrArg (· * Real.sin (fth σ)) (fKA_div_sin_eq σ)
    rw [div_mul_cancel₀ _ (sin_fth_pos σ).ne', sin_fth] at h1
    rw [h1]; field_simp [(fdc_pos σ).ne']
  rw [hKA_rel, hKA_val, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp [(fsu_pos σ).ne', hsu_sub_pos.ne']

theorem sin_two_pi_div_three_sub_fth (σ : ℝ) :
    Real.sin (2 * Real.pi / 3 - fth σ) =
      (Real.sqrt 3 + fsu σ * (fdc σ - Real.sqrt 3 * σ)) * fR σ / 2 := by
  rw [Real.sin_sub]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hs, hc, cos_fth, sin_fth]; ring

theorem fr2_inv_gt_of_ge_two {σ : ℝ} (hσ : 2 ≤ σ) :
    (47 / 200 : ℝ) < 1 + fsu σ * (σ - fdr σ) := by
  have ht : 5 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hc1 := fc_gt_tau_add_half σ
  have hc2 := fc_sq σ; have hdr2 := fdr_sq σ
  have hdiff_id : (fdr σ - σ) * (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) = 3 := by
    have h1 : (fdr σ - σ) * (fdr σ + σ) = 2 * fc σ - 2 * ftau σ - 1 := by
      have : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      nlinarith
    rw [h1]; nlinarith
  have hdr_gt : σ < fdr σ := by have := fdr_gt_abs σ; rwa [abs_of_pos (by linarith)] at this
  have hden_lb : 4 * σ * (2 * ftau σ + 1) < (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) := by
    nlinarith
  have hdr_sub_ub : fdr σ - σ < 3 / (4 * σ * (2 * ftau σ + 1)) := by
    have hpos1 : 0 < (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) :=
      mul_pos (by linarith [fdr_pos σ]) (by linarith [fc_pos σ])
    rw [show fdr σ - σ = 3 / ((fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1)) by
      rw [eq_div_iff hpos1.ne']; linarith]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lb
  have hprod_ub : fsu σ * (fdr σ - σ) < 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1))
    := by
    have h1 := mul_lt_mul'' (fsu_lt_two_tau_sqrt σ) hdr_sub_ub (fsu_pos σ).le (by linarith)
    calc fsu σ * (fdr σ - σ)
        < 2 * ftau σ * Real.sqrt (ftau σ) * (3 / (4 * σ * (2 * ftau σ + 1))) := h1
      _ = 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1)) := by field_simp; ring
  have hrat_ub : 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1)) < 153 / 200 := by
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (3 * ftau σ * Real.sqrt (ftau σ)) ^ 2 < ((153 / 200 : ℝ) * (2 * σ * (2 * ftau σ +
      1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]
      have hsig2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hexp : ((153 / 200 : ℝ) * (2 * σ * (2 * ftau σ + 1))) ^ 2 =
          (23409 / 10000 : ℝ) * (ftau σ - 1) * (2 * ftau σ + 1) ^ 2 := by rw [← hsig2]; ring
      rw [hexp]; nlinarith [sq_nonneg (ftau σ - 5)]
    have hposL : 0 < 3 * ftau σ * Real.sqrt (ftau σ) := by positivity
    have hposR : 0 < (153 / 200 : ℝ) * (2 * σ * (2 * ftau σ + 1)) := by positivity
    nlinarith
  linarith

theorem fr2_inv_gt_of_ge_four {σ : ℝ} (hσ : 4 ≤ σ) :
    (62 / 250 : ℝ) < 1 + fsu σ * (σ - fdr σ) := by
  have ht : 17 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hc1 := fc_gt_tau_add_half σ
  have hc2 := fc_sq σ; have hdr2 := fdr_sq σ
  have hdiff_id : (fdr σ - σ) * (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) = 3 := by
    have h1 : (fdr σ - σ) * (fdr σ + σ) = 2 * fc σ - 2 * ftau σ - 1 := by
      have : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      nlinarith
    rw [h1]; nlinarith
  have hdr_gt : σ < fdr σ := by have := fdr_gt_abs σ; rwa [abs_of_pos (by linarith)] at this
  have hden_lb : 4 * σ * (2 * ftau σ + 1) < (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) := by
    nlinarith
  have hdr_sub_ub : fdr σ - σ < 3 / (4 * σ * (2 * ftau σ + 1)) := by
    have hpos1 : 0 < (fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1) :=
      mul_pos (by linarith [fdr_pos σ]) (by linarith [fc_pos σ])
    rw [show fdr σ - σ = 3 / ((fdr σ + σ) * (2 * fc σ + 2 * ftau σ + 1)) by
      rw [eq_div_iff hpos1.ne']; linarith]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lb
  have hprod_ub : fsu σ * (fdr σ - σ) < 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1))
    := by
    have h1 := mul_lt_mul'' (fsu_lt_two_tau_sqrt σ) hdr_sub_ub (fsu_pos σ).le (by linarith)
    calc fsu σ * (fdr σ - σ)
        < 2 * ftau σ * Real.sqrt (ftau σ) * (3 / (4 * σ * (2 * ftau σ + 1))) := h1
      _ = 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1)) := by field_simp; ring
  have hrat_ub : 3 * ftau σ * Real.sqrt (ftau σ) / (2 * σ * (2 * ftau σ + 1)) < 188 / 250 := by
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (3 * ftau σ * Real.sqrt (ftau σ)) ^ 2 < ((188 / 250 : ℝ) * (2 * σ * (2 * ftau σ +
      1))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]
      have hsig2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hexp : ((188 / 250 : ℝ) * (2 * σ * (2 * ftau σ + 1))) ^ 2 =
          (35344 / 15625 : ℝ) * (ftau σ - 1) * (2 * ftau σ + 1) ^ 2 := by rw [← hsig2]; ring
      rw [hexp]; nlinarith [sq_nonneg (ftau σ - 17)]
    have hposL : 0 < 3 * ftau σ * Real.sqrt (ftau σ) := by positivity
    have hposR : 0 < (188 / 250 : ℝ) * (2 * σ * (2 * ftau σ + 1)) := by positivity
    nlinarith
  linarith

/-! ### 4. Analytic Tail Envelopes (`σ ≤ -10`, `σ ≥ 4`) & Global Monotone Trig Bounds -/

theorem fR_inv_eq_sqrt_neg {σ : ℝ} :
    let a := -σ
    let V := fsu a
    (fR σ)⁻¹ = Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) / V := by
  intro a V
  have hV_pos : 0 < V := fsu_pos a
  have hsu : fsu σ = V⁻¹ := by
    have := fsu_neg a; simp only [a, neg_neg] at this; exact this
  have hdc : fdc σ = fdc a := by have := fdc_neg a; simp only [a, neg_neg] at this; exact this
  have hsq : ((fR σ)⁻¹) ^ 2 = (Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) / V) ^ 2 := by
    rw [fR_inv_sq, div_pow, Real.sq_sqrt (by positivity), hsu, hdc]
    have hsig : σ = -a := by dsimp [a]; ring
    rw [hsig]; field_simp [hV_pos.ne']; ring
  have hposL : 0 < (fR σ)⁻¹ := inv_pos.mpr (fR_pos σ)
  have hposR : 0 < Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) / V :=
    div_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (fdc_pos a))))
      hV_pos
  nlinarith

theorem sin_fth_eq_neg (σ : ℝ) :
    let a := -σ
    let V := fsu a
    Real.sin (fth σ) = fdc a / Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) := by
  intro a V
  have hV_pos : 0 < V := fsu_pos a
  have hsu : fsu σ = V⁻¹ := by have := fsu_neg a; simp only [a, neg_neg] at this; exact this
  have hdc : fdc σ = fdc a := by have := fdc_neg a; simp only [a, neg_neg] at this; exact this
  have hR : fR σ = V / Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) := by
    have := fR_inv_eq_sqrt_neg (σ := σ)
    dsimp only at this
    rw [← inv_inv (fR σ), this, inv_div]
  rw [sin_fth, hsu, hdc, hR]; field_simp [hV_pos.ne']

/-- Global Regime L upper bound `sin θ(σ) ≤ 0.092` for ALL `σ ≤ -3`. -/
theorem sin_fth_le_of_le_neg_three {σ : ℝ} (hσ : σ ≤ -3) :
    Real.sin (fth σ) ≤ 92 / 1000 := by
  set a := -σ; set V := fsu a
  have ha : 3 ≤ a := by dsimp [a]; linarith
  have htau : 10 ≤ ftau a := by unfold ftau; nlinarith
  have htp : 0 < ftau a := by linarith
  have hst : 0 < Real.sqrt (ftau a) := Real.sqrt_pos.mpr htp
  have ht3 : 0 < ftau a * Real.sqrt (ftau a) := mul_pos htp hst
  have hV_lb : (199 / 100 : ℝ) * ftau a * Real.sqrt (ftau a) ≤ V := by
    have h1 := fsu_ge_two_tau_sqrt_sub (by linarith : 0 ≤ a)
    have hinv : (ftau a * Real.sqrt (ftau a))⁻¹ ≤ (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) :=
      by
      rw [inv_le_iff_one_le_mul₀ ht3]
      have hsq : (ftau a * Real.sqrt (ftau a)) ^ 2 = (ftau a) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt htp.le]; ring
      have ht3_ge : 1000 ≤ (ftau a) ^ 3 := by
        have h10 : (10 : ℝ) ^ 3 ≤ (ftau a) ^ 3 := pow_le_pow_left₀ (by norm_num) htau 3
        linarith
      have hmul_sq : (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) * (ftau a * Real.sqrt (ftau a)) =
          (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) ^ 2 := by ring
      rw [hmul_sq, hsq]; linarith
    dsimp only [V]; linarith
  have hdc2_ub : (fdc a) ^ 2 < 3 * ftau a + 308 / 100 := by
    have hc := fc_lt_S1 a
    have h38 : 3 / (8 * ftau a) ≤ 3 / 80 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hdc := fdc_sq a
    linarith
  have hDR_ge : V ≤ Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) := by
    have hsq : V ^ 2 ≤ (Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith [fsu_pos a]
    nlinarith [fsu_pos a, Real.sqrt_nonneg ((V + a) ^ 2 + (fdc a) ^ 2)]
  rw [sin_fth_eq_neg]
  have hstep : fdc a / Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2) ≤ fdc a / V :=
    div_le_div_of_nonneg_left (fdc_pos a).le (fsu_pos a) hDR_ge
  refine le_trans hstep ?_
  rw [div_le_iff₀ (fsu_pos a)]
  have hsq : (fdc a) ^ 2 ≤ ((92 / 1000 : ℝ) * V) ^ 2 := by
    have hV2 : ((199 / 100 : ℝ) * ftau a * Real.sqrt (ftau a)) ^ 2 ≤ V ^ 2 := by
      nlinarith [fsu_pos a]
    have hpow : ((199 / 100 : ℝ) * ftau a * Real.sqrt (ftau a)) ^ 2 =
        (39601 / 10000 : ℝ) * (ftau a) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]; ring
    rw [hpow] at hV2
    have hcmp : 3 * ftau a + 308 / 100 ≤ (92 / 1000 : ℝ) ^ 2 * ((39601 / 10000 : ℝ) * (ftau a) ^ 3)
      := by
      nlinarith [sq_nonneg (ftau a - 10)]
    nlinarith
  nlinarith [fdc_pos a, fsu_pos a]

/-- Global Regime L Vieta bridge `2.45 u(σ) ≤ sin³ θ(σ)` for ALL `σ ≤ -3`. -/
theorem sin_fth_cube_ge_of_le_neg_three {σ : ℝ} (hσ : σ ≤ -3) :
    (245 / 100 : ℝ) * fu σ ≤ Real.sin (fth σ) ^ 3 := by
  set a := -σ; set V := fsu a
  have ha : 3 ≤ a := by dsimp [a]; linarith
  have htau : 10 ≤ ftau a := by unfold ftau; nlinarith
  have htp : 0 < ftau a := by linarith
  have hst : 0 < Real.sqrt (ftau a) := Real.sqrt_pos.mpr htp
  have ht3 : 0 < ftau a * Real.sqrt (ftau a) := mul_pos htp hst
  have hV_pos : 0 < V := fsu_pos a
  have hV_ub : V < 2 * ftau a * Real.sqrt (ftau a) := fsu_lt_two_tau_sqrt a
  have hV_lb : (199 / 100 : ℝ) * ftau a * Real.sqrt (ftau a) ≤ V := by
    have h1 := fsu_ge_two_tau_sqrt_sub (by linarith : 0 ≤ a)
    have hinv : (ftau a * Real.sqrt (ftau a))⁻¹ ≤ (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) :=
      by
      rw [inv_le_iff_one_le_mul₀ ht3]
      have hsq : (ftau a * Real.sqrt (ftau a)) ^ 2 = (ftau a) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt htp.le]; ring
      have ht3_ge : 1000 ≤ (ftau a) ^ 3 := by
        have h10 : (10 : ℝ) ^ 3 ≤ (ftau a) ^ 3 := pow_le_pow_left₀ (by norm_num) htau 3
        linarith
      have hmul_sq : (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) * (ftau a * Real.sqrt (ftau a)) =
          (1 / 100 : ℝ) * (ftau a * Real.sqrt (ftau a)) ^ 2 := by ring
      rw [hmul_sq, hsq]; linarith
    dsimp only [V]; linarith
  have ha_lt_st : a < Real.sqrt (ftau a) := by
    have hsq : a ^ 2 < (Real.sqrt (ftau a)) ^ 2 := by
      rw [Real.sq_sqrt htp.le]; unfold ftau; linarith
    nlinarith
  have hV2_ub : V ^ 2 ≤ 4 * (ftau a) ^ 3 := by
    have hsq : (2 * ftau a * Real.sqrt (ftau a)) ^ 2 = 4 * (ftau a) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]; ring
    nlinarith
  have hV2_lb : (39601 / 10000 : ℝ) * (ftau a) ^ 3 ≤ V ^ 2 := by
    have hsq : ((199 / 100 : ℝ) * ftau a * Real.sqrt (ftau a)) ^ 2 = (39601 / 10000 : ℝ) * (ftau a)
      ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]; ring
    nlinarith
  have hdc2_lb : 3 * (ftau a + 1) ≤ (fdc a) ^ 2 := by
    rw [fdc_sq]; linarith [fc_gt_tau_add_half a]
  have hdc2_ub : (fdc a) ^ 2 ≤ 3 * ftau a + 4 := by
    rw [fdc_sq]; linarith [fc_lt_tau_add_one a]
  have hDR2_ub : (V + a) ^ 2 + (fdc a) ^ 2 ≤ (102 / 100 : ℝ) * V ^ 2 * (1 + (ftau a)⁻¹) := by
    have h2aV : 2 * a * V ≤ (101 / 100 : ℝ) * V ^ 2 * (ftau a)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ htp]
      have h1 : 2 * a * ftau a ≤ (101 / 100 : ℝ) * V := by
        have h2 : 2 * ftau a * Real.sqrt (ftau a) ≤ (101 / 100 : ℝ) * ((199 / 100 : ℝ) * ftau a *
          Real.sqrt (ftau a)) := by
          nlinarith
        nlinarith
      nlinarith
    have ha2_dc2 : a ^ 2 + (fdc a) ^ 2 ≤ (12 / 1000 : ℝ) * V ^ 2 := by
      have ha2 : a ^ 2 = ftau a - 1 := by unfold ftau; ring
      have ht3_ge : 100 * ftau a ≤ (ftau a) ^ 3 := by
        have : 100 ≤ (ftau a) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have h1inv : (102 / 100 : ℝ) * V ^ 2 * (1 + (ftau a)⁻¹) =
        V ^ 2 + (2 / 100 : ℝ) * V ^ 2 + (102 / 100 : ℝ) * V ^ 2 * (ftau a)⁻¹ := by ring
    rw [h1inv]; nlinarith [inv_pos.mpr htp]
  have hfu : fu σ = (V ^ 2)⁻¹ := by
    unfold fu; rw [show fsu σ = V⁻¹ by have := fsu_neg a; simp only [a, neg_neg] at this; exact
      this, inv_pow]
  rw [hfu, sin_fth_eq_neg]
  set DR := Real.sqrt ((V + a) ^ 2 + (fdc a) ^ 2)
  have hDR_pos : 0 < DR := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos
    (fdc_pos a)))
  rw [div_pow, le_div_iff₀ (pow_pos hDR_pos 3)]
  have hLHS_pos : 0 < (245 / 100 : ℝ) * (V ^ 2)⁻¹ * DR ^ 3 := by positivity
  have hRHS_pos : 0 < (fdc a) ^ 3 := pow_pos (fdc_pos a) 3
  have hsq : ((245 / 100 : ℝ) * (V ^ 2)⁻¹ * DR ^ 3) ^ 2 ≤ ((fdc a) ^ 3) ^ 2 := by
    have hDR_sq : DR ^ 2 = (V + a) ^ 2 + (fdc a) ^ 2 := Real.sq_sqrt (by positivity)
    have hDR6 : (DR ^ 3) ^ 2 = ((V + a) ^ 2 + (fdc a) ^ 2) ^ 3 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, hDR_sq]
    rw [mul_pow, mul_pow, hDR6, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul]
    have hcube : ((V + a) ^ 2 + (fdc a) ^ 2) ^ 3 ≤ ((102 / 100 : ℝ) * V ^ 2 * (1 + (ftau a)⁻¹)) ^ 3
      :=
      pow_le_pow_left₀ (by positivity) hDR2_ub 3
    have hV6 : ((102 / 100 : ℝ) * V ^ 2 * (1 + (ftau a)⁻¹)) ^ 3 =
        (102 / 100 : ℝ) ^ 3 * (V ^ 2) ^ 2 * (V ^ 2 * (1 + (ftau a)⁻¹) ^ 3) := by ring
    have hV2_tau : V ^ 2 * (1 + (ftau a)⁻¹) ^ 3 ≤ 4 * (ftau a + 1) ^ 3 := by
      have hrew : (1 + (ftau a)⁻¹) ^ 3 = (ftau a + 1) ^ 3 / (ftau a) ^ 3 := by
        rw [← div_pow]; congr 1; field_simp [htp.ne']
      rw [hrew, mul_div_assoc', div_le_iff₀ (pow_pos htp 3)]
      have h1 : V ^ 2 * (ftau a + 1) ^ 3 ≤ 4 * (ftau a) ^ 3 * (ftau a + 1) ^ 3 :=
        mul_le_mul_of_nonneg_right hV2_ub (by positivity)
      linarith
    have htau_dc : 27 * (ftau a + 1) ^ 3 ≤ ((fdc a) ^ 2) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hdc2_lb 3
      calc 27 * (ftau a + 1) ^ 3 = (3 * (ftau a + 1)) ^ 3 := by ring
        _ ≤ ((fdc a) ^ 2) ^ 3 := this
    have hinv_cancel : ((V ^ 2)⁻¹) ^ 2 * (V ^ 2) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (pow_pos hV_pos 2).ne', one_pow]
    calc (245 / 100 : ℝ) ^ 2 * ((V ^ 2)⁻¹) ^ 2 * ((V + a) ^ 2 + (fdc a) ^ 2) ^ 3
        ≤ (245 / 100 : ℝ) ^ 2 * ((V ^ 2)⁻¹) ^ 2 * ((102 / 100 : ℝ) * V ^ 2 * (1 + (ftau a)⁻¹)) ^ 3
          :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (245 / 100 : ℝ) ^ 2 * (102 / 100 : ℝ) ^ 3 * (((V ^ 2)⁻¹) ^ 2 * (V ^ 2) ^ 2) *
            (V ^ 2 * (1 + (ftau a)⁻¹) ^ 3) := by rw [hV6]; ring
      _ = (245 / 100 : ℝ) ^ 2 * (102 / 100 : ℝ) ^ 3 * (V ^ 2 * (1 + (ftau a)⁻¹) ^ 3) := by
          rw [hinv_cancel, mul_one]
      _ ≤ (245 / 100 : ℝ) ^ 2 * (102 / 100 : ℝ) ^ 3 * (4 * (ftau a + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hV2_tau (by positivity)
      _ ≤ 27 * (ftau a + 1) ^ 3 := by
          have hc : (245 / 100 : ℝ) ^ 2 * (102 / 100 : ℝ) ^ 3 * 4 ≤ 27 := by norm_num
          have hp : 0 ≤ (ftau a + 1) ^ 3 := by positivity
          nlinarith
      _ ≤ ((fdc a) ^ 2) ^ 3 := htau_dc
  nlinarith

/-- Global Regime R trig bounds (`sin θ ≥ √3/2 > 0.866`, `|cos θ| ≤ 1/2`, `|cot θ| ≤ 0.58`)
    for ALL `σ ≥ 2`. -/
theorem regimeR_trig_bounds {σ : ℝ} (hσ : 2 ≤ σ) :
    (866 / 1000 : ℝ) ≤ Real.sin (fth σ) ∧
    |Real.cos (fth σ)| ≤ 1 / 2 ∧
    |Real.cos (fth σ) / Real.sin (fth σ)| ≤ 58 / 100 := by
  have hm := fth_mem_Ioo σ
  have hcos_neg : Real.cos (fth σ) < 0 := by
    rw [cos_fth]
    have hsu_ge : 1 ≤ fsu σ := by
      have := fsu_strictMono.monotone (by linarith : (0 : ℝ) ≤ σ); rwa [fsu_zero] at this
    exact mul_neg_of_neg_of_pos (by nlinarith) (fR_pos σ)
  have hpi2_lt : Real.pi / 2 < fth σ := by
    by_contra hle; push Not at hle
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, Real.pi_pos], hle⟩
    linarith
  have hsin_gt : Real.sqrt 3 / 2 < Real.sin (fth σ) := by
    have h1 : Real.sin (2 * Real.pi / 3) < Real.sin (fth σ) := by
      have hsub1 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi - 2 * Real.pi / 3) := by
        rw [Real.sin_pi_sub]
      have hsub2 : Real.sin (fth σ) = Real.sin (Real.pi - fth σ) := by rw [Real.sin_pi_sub]
      rw [hsub1, hsub2]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith
        [Real.pi_pos])
        (by linarith [hm.2])
    have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    linarith
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos (fth σ) := by
    have h1 : Real.cos (2 * Real.pi / 3) < Real.cos (fth σ) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hm.1.le (by linarith [Real.pi_pos]) hm.2
    have h2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    linarith
  have hsqrt3_lb : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    have hsq : (1732 / 1000 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  refine ⟨by linarith, by rw [abs_of_neg hcos_neg]; linarith, ?_⟩
  rw [abs_div, abs_of_neg hcos_neg, abs_of_pos (sin_fth_pos σ), div_le_iff₀ (sin_fth_pos σ)]
  linarith

/-- Global `σ ≥ 1` pure-triangle bounds `fA σ ≤ 3` and `fQ σ ≤ 8.75` (covering `M4` and ALL `Regime
R`!). -/
theorem regimeR_AQ_bounds {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖fkap σ‖ < 1 ∧ ‖fT0 σ‖ < 1 / 3 ∧ fA σ ≤ 315 / 100 ∧ fQ σ ≤ 920 / 100 := by
  have hσ0 : 0 ≤ σ := by linarith
  have htau : 2 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hsu_pos := fsu_pos σ
  have hsu_ge1 : 1 ≤ fsu σ := by
    have := fsu_strictMono.monotone hσ0; rwa [fsu_zero] at this
  have hsu_inv_le1 : (fsu σ)⁻¹ ≤ 1 := by rw [inv_le_one₀ hsu_pos]; exact hsu_ge1
  have hkap_lt1 : ‖fkap σ‖ < 1 := by
    rw [fkap_norm, div_lt_one (mul_pos hsu_pos (fY_norm_pos σ))]
    have hsq : (fs σ) ^ 2 < (fsu σ * ‖fY σ‖) ^ 2 := by
      rw [mul_pow, fY_norm_sq]
      have hfs : fs σ = 1 + (fsu σ) ^ 2 := rfl
      have hdc : 5 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
      have hsu2_ge1 : 1 ≤ (fsu σ) ^ 2 := by nlinarith
      have hgt : (fsu σ) ^ 2 + 5 < (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hgt (sq_pos_of_pos hsu_pos)
      rw [hfs]; nlinarith
    nlinarith [fs_pos σ, mul_pos hsu_pos (fY_norm_pos σ)]
  have hY_gt : 2 * ftau σ * Real.sqrt (ftau σ) < ‖fY σ‖ := by
    have hsu_add : 2 * ftau σ * Real.sqrt (ftau σ) < fsu σ + σ := by
      have h1 := fsu_add_inv σ
      have h2 : (fsu σ)⁻¹ < σ := by
        have hlt : 1 < fsu σ := by
          have := fsu_strictMono (by linarith : (0 : ℝ) < σ); rwa [fsu_zero] at this
        have : (fsu σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlt
        linarith
      linarith
    have hsq : (fsu σ + σ) ^ 2 < ‖fY σ‖ ^ 2 := by rw [fY_norm_sq]; nlinarith [fdc_pos σ]
    nlinarith [fY_norm_pos σ]
  have hdc_gt : Real.sqrt 3 * Real.sqrt (ftau σ) < fdc σ := by
    have hsq : (Real.sqrt 3 * Real.sqrt (ftau σ)) ^ 2 < (fdc σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt htp.le, fdc_sq]
      linarith [fc_gt_tau_add_half σ]
    nlinarith [fdc_pos σ, Real.sqrt_nonneg 3]
  have hT0_lt : ‖fT0 σ‖ < 1 / 3 := by
    rw [fT0_norm, div_lt_iff₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (fdc_pos σ))
      (fY_norm_pos σ))]
    have h1 : 3 * (ftau σ) ^ 2 < Real.sqrt 3 * fdc σ * (ftau σ * Real.sqrt (ftau σ)) := by
      have h3 : Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt (ftau σ)) = 3 * Real.sqrt (ftau σ) := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hmul := mul_lt_mul_of_pos_left hdc_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))
      rw [h3] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul (mul_pos htp hst)
      have hst2 : Real.sqrt (ftau σ) * (ftau σ * Real.sqrt (ftau σ)) = (ftau σ) ^ 2 := by
        nlinarith [Real.sq_sqrt htp.le]
      nlinarith
    have hmulY := mul_lt_mul_of_pos_left hY_gt (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) <
      3)) (fdc_pos σ))
    linarith
  -- Bound d3_term ≤ 1/2
  have hd3t_ub : ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ *
    fw σ)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fs_pos σ),
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsu_pos,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm]
    have hZ_norm : ‖fzcInv σ‖ = (fR σ)⁻¹ := by unfold fR fzc; rw [norm_inv, inv_inv]
    rw [hZ_norm]
    have hZ_lb : fsu σ * fdc σ ≤ (fR σ)⁻¹ := by
      have hsq : (fsu σ * fdc σ) ^ 2 ≤ ((fR σ)⁻¹) ^ 2 := by
        rw [fR_inv_sq]; nlinarith [sq_nonneg (1 - fsu σ * σ)]
      nlinarith [inv_pos.mpr (fR_pos σ), mul_pos hsu_pos (fdc_pos σ)]
    have hY_ub : ‖fY σ‖ ≤ 3 * fsu σ := by
      have hsu_ge_t : ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := fsu_ge_tau_sqrt hσ0
      have hsig_le : σ ≤ fsu σ := by
        have : σ ≤ ftau σ := by unfold ftau; nlinarith [sq_nonneg (σ - 1)]
        have : 1 ≤ Real.sqrt (ftau σ) := by
          have : 1 ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
          nlinarith
        nlinarith
      have hdc_le : (fdc σ) ^ 2 ≤ 5 * (fsu σ) ^ 2 := by
        have h1 : (fdc σ) ^ 2 ≤ 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
        have h2 : (ftau σ) ^ 3 ≤ (fsu σ) ^ 2 := by
          have hsq : (ftau σ * Real.sqrt (ftau σ)) ^ 2 = (ftau σ) ^ 3 := by
            rw [mul_pow, Real.sq_sqrt htp.le]; ring
          have hle := mul_self_le_mul_self (by positivity) hsu_ge_t
          have hsq2 : (ftau σ * Real.sqrt (ftau σ)) * (ftau σ * Real.sqrt (ftau σ)) = (ftau σ) ^ 3
            := by
            linarith [sq (ftau σ * Real.sqrt (ftau σ))]
          nlinarith
        have h3 : 4 * ftau σ ≤ (ftau σ) ^ 3 := by
          have : 4 ≤ (ftau σ) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have hsq : ‖fY σ‖ ^ 2 ≤ (3 * fsu σ) ^ 2 := by rw [fY_norm_sq]; nlinarith
      nlinarith [fY_norm_pos σ]
    have hden_pos : 0 < 8 * 1 * (fsu σ) ^ 2 * fdc σ * (fR σ)⁻¹ * (Real.sqrt 3 * ftau σ) := by
      have := inv_pos.mpr (fR_pos σ)
      have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
      have := fdc_pos σ
      positivity
    rw [div_le_iff₀ hden_pos]
    have hfs : fs σ = 2 * ftau σ * Real.sqrt (ftau σ) * fsu σ := by
      have := fs_div_fsu σ; field_simp [hsu_pos.ne'] at this ⊢; linarith
    have hdc2 : 3 * ftau σ < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
    have h3st : Real.sqrt (ftau σ) ≤ fsu σ := by
      have : ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := fsu_ge_tau_sqrt hσ0
      nlinarith
    have hstep1 : 8 * 1 * (fsu σ) ^ 2 * fdc σ * (fR σ)⁻¹ * (Real.sqrt 3 * ftau σ) ≥
        8 * (fsu σ) ^ 3 * (3 * ftau σ) * (Real.sqrt 3 * ftau σ) := by
      have h1 : (fsu σ) ^ 3 * (fdc σ) ^ 2 ≤ (fsu σ) ^ 2 * fdc σ * (fR σ)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hZ_lb (mul_nonneg (sq_nonneg (fsu σ)) (fdc_pos σ).le)
        linarith
      have h2 : (fsu σ) ^ 3 * (3 * ftau σ) ≤ (fsu σ) ^ 3 * (fdc σ) ^ 2 :=
        mul_le_mul_of_nonneg_left hdc2.le (pow_nonneg hsu_pos.le 3)
      have h3 : (fsu σ) ^ 3 * (3 * ftau σ) ≤ (fsu σ) ^ 2 * fdc σ * (fR σ)⁻¹ := le_trans h2 h1
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ Real.sqrt 3 * ftau σ)
      linarith
    have hstep2 : fs σ * ‖fY σ‖ ≤ 6 * ftau σ * Real.sqrt (ftau σ) * (fsu σ) ^ 2 := by
      rw [hfs]
      have := mul_le_mul_of_nonneg_left hY_ub (by positivity : (0 : ℝ) ≤ 2 * ftau σ * Real.sqrt
        (ftau σ) * fsu σ)
      linarith
    have hsq3 : 1 ≤ Real.sqrt 3 := by
      have : 1 ^ 2 ≤ (Real.sqrt 3) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    have hcore : 6 * Real.sqrt (ftau σ) ≤ 12 * fsu σ * Real.sqrt 3 * ftau σ := by
      have h1 : fsu σ ≤ fsu σ * Real.sqrt 3 := by nlinarith only [hsq3, hsu_pos]
      have h2 : fsu σ * 2 ≤ fsu σ * Real.sqrt 3 * ftau σ := by nlinarith only [h1, htau, hsu_pos]
      have h2' : 12 * (fsu σ * 2) ≤ 12 * (fsu σ * Real.sqrt 3 * ftau σ) := by linarith
      have hrew : 12 * (fsu σ * Real.sqrt 3 * ftau σ) = 12 * fsu σ * Real.sqrt 3 * ftau σ := by ring
      linarith
    have hmul_c := mul_le_mul_of_nonneg_right hcore (mul_nonneg htp.le (sq_nonneg (fsu σ)))
    have hrew_l : 6 * Real.sqrt (ftau σ) * (ftau σ * (fsu σ) ^ 2) =
        6 * ftau σ * Real.sqrt (ftau σ) * (fsu σ) ^ 2 := by ring
    have hrew_r : 12 * fsu σ * Real.sqrt 3 * ftau σ * (ftau σ * (fsu σ) ^ 2) =
        (1 / 2 : ℝ) * (8 * (fsu σ) ^ 3 * (3 * ftau σ) * (Real.sqrt 3 * ftau σ)) := by ring
    linarith
  have hfA : fA σ ≤ 315 / 100 := by
    unfold fA; simp only [not_lt.mpr hσ0, ↓reduceIte]; rw [fd1_eq_T0]
    have h1 : ‖(-2 : ℂ) - fkap σ / 2 + (3 / 2 : ℂ) * fT0 σ‖ ≤
        ‖(-2 : ℂ)‖ + ‖fkap σ / 2‖ + ‖(3 / 2 : ℂ) * fT0 σ‖ := by
      calc ‖(-2 : ℂ) - fkap σ / 2 + (3 / 2 : ℂ) * fT0 σ‖
          ≤ ‖(-2 : ℂ) - fkap σ / 2‖ + ‖(3 / 2 : ℂ) * fT0 σ‖ := norm_add_le _ _
        _ ≤ ‖(-2 : ℂ)‖ + ‖fkap σ / 2‖ + ‖(3 / 2 : ℂ) * fT0 σ‖ := by
          linarith [norm_sub_le (-2 : ℂ) (fkap σ / 2)]
    have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    have h3 : ‖fkap σ / 2‖ = ‖fkap σ‖ / 2 := by rw [norm_div]; norm_num
    have h4 : ‖(3 / 2 : ℂ) * fT0 σ‖ = (3 / 2 : ℝ) * ‖fT0 σ‖ := by rw [norm_mul]; norm_num
    linarith
  have hfQ : fQ σ ≤ 920 / 100 := by
    unfold fQ; simp only [not_lt.mpr hσ0, ↓reduceIte]
    have hd2 : ‖fd2 σ‖ ≤ 1 + 4 * ‖fkap σ‖ + (‖fkap σ‖ + 1) * ‖fT0 σ‖ := by
      rw [fd2_eq_T0]
      calc ‖(-1 : ℂ) - 4 * fkap σ + (fkap σ + 1) * fT0 σ‖
          ≤ ‖(-1 : ℂ) - 4 * fkap σ‖ + ‖(fkap σ + 1) * fT0 σ‖ := norm_add_le _ _
        _ ≤ (‖(-1 : ℂ)‖ + ‖4 * fkap σ‖) + ‖fkap σ + 1‖ * ‖fT0 σ‖ := by
            rw [norm_mul]; linarith [norm_sub_le (-1 : ℂ) (4 * fkap σ)]
        _ ≤ (1 + 4 * ‖fkap σ‖) + (‖fkap σ‖ + 1) * ‖fT0 σ‖ := by
            have h1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
            have h4 : ‖(4 : ℂ) * fkap σ‖ = 4 * ‖fkap σ‖ := by rw [norm_mul]; norm_num
            have hadd : ‖fkap σ + 1‖ ≤ ‖fkap σ‖ + 1 := by simpa using norm_add_le (fkap σ) 1
            have := mul_le_mul_of_nonneg_right hadd (norm_nonneg (fT0 σ))
            linarith
    have hd3 : ‖fd3 σ‖ / ‖fkap σ‖ ≤ 2 + 2 * ‖fkap σ‖ + 1 / 2 := by
      rw [← norm_div, fd3_div_fkap_eq]
      calc ‖(-2 : ℂ) - 2 * fkap σ + ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ
        : ℂ) * fzcInv σ * fw σ)‖
          ≤ ‖(-2 : ℂ) - 2 * fkap σ‖ + ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc
            σ : ℂ) * fzcInv σ * fw σ)‖ :=
            norm_add_le _ _
        _ ≤ (‖(-2 : ℂ)‖ + ‖(2 : ℂ) * fkap σ‖) + 1 / 2 := by
            linarith [norm_sub_le (-2 : ℂ) (2 * fkap σ)]
        _ = 2 + 2 * ‖fkap σ‖ + 1 / 2 := by rw [norm_mul]; norm_num
    have hd3h : ‖fd3 σ‖ / (2 * ‖fkap σ‖) = (‖fd3 σ‖ / ‖fkap σ‖) / 2 := by ring
    rw [hd3h]; nlinarith [norm_nonneg (fkap σ), norm_nonneg (fT0 σ)]
  exact ⟨hkap_lt1, hT0_lt, hfA, hfQ⟩

private theorem fsu_ge_1999_of_ge_four {σ : ℝ} (hσ : 4 ≤ σ) :
    (1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := by
  have ht : 17 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have ht3 : 0 < ftau σ * Real.sqrt (ftau σ) := mul_pos htp hst
  have h1 := fsu_ge_two_tau_sqrt_sub (by linarith : 0 ≤ σ)
  have hinv : (ftau σ * Real.sqrt (ftau σ))⁻¹ ≤ (1 / 1000 : ℝ) * (ftau σ * Real.sqrt (ftau σ)) := by
    rw [inv_le_iff_one_le_mul₀ ht3]
    have hsq : (ftau σ * Real.sqrt (ftau σ)) ^ 2 = (ftau σ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; ring
    have ht3_ge : 4000 ≤ (ftau σ) ^ 3 := by
      have : (17 : ℝ) ^ 3 ≤ (ftau σ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
      linarith
    have hmul_sq : (1 / 1000 : ℝ) * (ftau σ * Real.sqrt (ftau σ)) * (ftau σ * Real.sqrt (ftau σ)) =
        (1 / 1000 : ℝ) * (ftau σ * Real.sqrt (ftau σ)) ^ 2 := by ring
    rw [hmul_sq, hsq]; linarith
  linarith

/-- Analytic Regime R tail bound `fM0 σ / 2 ≤ 0.58` for ALL `σ ≥ 4`. -/
theorem regimeR_tail_M0 {σ : ℝ} (hσ : 4 ≤ σ) : fM0 σ / 2 ≤ 58 / 100 := by
  have ht : 17 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hsu_pos := fsu_pos σ
  have hsu_ub : fsu σ < 2 * ftau σ * Real.sqrt (ftau σ) := fsu_lt_two_tau_sqrt σ
  have hsu_lb : (1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := fsu_ge_1999_of_ge_four hσ
  have hsig_lt_st : σ < Real.sqrt (ftau σ) := by
    have : σ ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; unfold ftau; linarith
    nlinarith
  have hdr_lt_st : fdr σ < Real.sqrt (ftau σ) := fdr_lt_sqrt_tau σ
  have hdc2_lb : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc2_ub : (fdc σ) ^ 2 ≤ 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
  have hr2_lb : (62 / 250 : ℝ) < 1 + fsu σ * (σ - fdr σ) := fr2_inv_gt_of_ge_four hσ
  set Rs := (fR σ)⁻¹ / fsu σ
  have hRs_pos : 0 < Rs := div_pos (inv_pos.mpr (fR_pos σ)) hsu_pos
  have hRs_sq : Rs ^ 2 = ((fsu σ)⁻¹ - σ) ^ 2 + (fdc σ) ^ 2 := by
    dsimp only [Rs]; rw [div_pow, fR_inv_sq]; field_simp [hsu_pos.ne']
  have hRs_gt : 2 * Real.sqrt (ftau σ) < Rs := by
    have hsq : (2 * Real.sqrt (ftau σ)) ^ 2 < Rs ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le, hRs_sq]
      have hsig2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have h2s : 2 * σ * (fsu σ)⁻¹ < 1 := by
        have h1 : σ / fsu σ < 1 / 2 := by
          rw [div_lt_iff₀ hsu_pos]
          have hst1 : 1 ≤ Real.sqrt (ftau σ) := by
            have : 1 ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
            nlinarith
          have : ftau σ ≤ fsu σ := by nlinarith [fsu_ge_tau_sqrt (by linarith : 0 ≤ σ)]
          have : σ ≤ ftau σ := by unfold ftau; nlinarith
          nlinarith
        rw [← div_eq_mul_inv, mul_div_assoc]; linarith
      nlinarith only [hsig2, hdc2_lb, h2s, sq_nonneg ((fsu σ)⁻¹)]
    nlinarith only [hsq, hRs_pos, hst]
  have hsub_pos : 0 < fsu σ - σ - fdr σ := by
    have : ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := fsu_ge_tau_sqrt (by linarith)
    nlinarith only [this, hsig_lt_st, hdr_lt_st, ht, hst]
  have hM0_nn : 0 ≤ fM0 σ / 2 := by
    unfold fM0
    have h1 : 0 < fs σ * fr1 σ - 1 := by
      have h2 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
      rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2; linarith
    have := fu_pos σ; have := fg_zc_norm_pos σ; have := fs_pos σ
    positivity
  have hsq_eq : (fM0 σ / 2) ^ 2 =
      ((fs σ / fsu σ) ^ 2 / ((fsu σ) * Rs ^ 3)) *
      (((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) / (fsu σ - σ - fdr σ) ^ 2) *
      (((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / (16 * (fdc σ) ^ 2 * (1 + fsu σ * (σ - fdr σ)))) := by
    rw [fM0_half_sq_eq, fKB_sq_eq]
    have hR_eq : fR σ = (fsu σ * Rs)⁻¹ := by
      dsimp only [Rs]; field_simp [hsu_pos.ne', (fR_pos σ).ne']
    rw [hR_eq]
    field_simp [hsu_pos.ne', hRs_pos.ne', hsub_pos.ne', (fdc_pos σ).ne', (fr2_inv_pos σ).ne']
  have hf1 : (fs σ / fsu σ) ^ 2 / (fsu σ * Rs ^ 3) ≤ 251 / 1000 := by
    rw [fs_div_fsu, div_le_iff₀ (mul_pos hsu_pos (pow_pos hRs_pos 3))]
    have hnum : (2 * ftau σ * Real.sqrt (ftau σ)) ^ 2 = 4 * (ftau σ) ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]; ring
    have hRs3 : 8 * ftau σ * Real.sqrt (ftau σ) ≤ Rs ^ 3 := by
      have hcube := pow_le_pow_left₀ (by positivity) hRs_gt.le 3
      have h2 : (2 * Real.sqrt (ftau σ)) ^ 3 = 8 * ftau σ * Real.sqrt (ftau σ) := by
        rw [mul_pow, show Real.sqrt (ftau σ) ^ 3 = Real.sqrt (ftau σ) ^ 2 * Real.sqrt (ftau σ) by
          ring,
          Real.sq_sqrt htp.le]; ring
      linarith
    have hprod : (1999 / 1000 : ℝ) * 8 * (ftau σ) ^ 3 ≤ fsu σ * Rs ^ 3 := by
      have hmul := mul_le_mul hsu_lb hRs3 (by positivity) hsu_pos.le
      have hst2 : (1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ) * (8 * ftau σ * Real.sqrt (ftau
        σ)) =
          (1999 / 1000 : ℝ) * 8 * (ftau σ) ^ 3 := by
        have := Real.mul_self_sqrt htp.le
        linear_combination (1999 / 1000 : ℝ) * 8 * (ftau σ) ^ 2 * this
      linarith
    rw [hnum]; nlinarith only [hprod, pow_pos htp 3]
  have hf2 : ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) / (fsu σ - σ - fdr σ) ^ 2 ≤ 125 / 100 := by
    rw [div_le_iff₀ (sq_pos_of_pos hsub_pos)]
    have hnum : (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 ≤ (2 * ftau σ + 1) ^ 2 * ftau σ + (3 * ftau σ + 4) :=
      by
      have h1 : fsu σ + σ ≤ (2 * ftau σ + 1) * Real.sqrt (ftau σ) := by linarith
      have h2 : (fsu σ + σ) ^ 2 ≤ (2 * ftau σ + 1) ^ 2 * ftau σ := by
        have hsq := mul_self_le_mul_self (by linarith) h1
        have hsq2 : ((2 * ftau σ + 1) * Real.sqrt (ftau σ)) * ((2 * ftau σ + 1) * Real.sqrt (ftau
          σ)) =
            (2 * ftau σ + 1) ^ 2 * ftau σ := by
          have := Real.mul_self_sqrt htp.le; nlinarith only [this]
        nlinarith only [hsq, hsq2]
      linarith
    have hden : (1999 / 1000 * ftau σ - 2) ^ 2 * ftau σ ≤ (fsu σ - σ - fdr σ) ^ 2 := by
      have h1 : (1999 / 1000 * ftau σ - 2) * Real.sqrt (ftau σ) ≤ fsu σ - σ - fdr σ := by linarith
      have hpos1 : 0 ≤ (1999 / 1000 * ftau σ - 2) * Real.sqrt (ftau σ) := mul_nonneg (by linarith)
        hst.le
      have hsq := mul_self_le_mul_self hpos1 h1
      have hsq2 : ((1999 / 1000 * ftau σ - 2) * Real.sqrt (ftau σ)) *
          ((1999 / 1000 * ftau σ - 2) * Real.sqrt (ftau σ)) =
          (1999 / 1000 * ftau σ - 2) ^ 2 * ftau σ := by
        have := Real.mul_self_sqrt htp.le; nlinarith only [this]
      nlinarith only [hsq, hsq2]
    have hpoly : (2 * ftau σ + 1) ^ 2 * ftau σ + (3 * ftau σ + 4) ≤
        (125 / 100 : ℝ) * ((1999 / 1000 * ftau σ - 2) ^ 2 * ftau σ) := by
      have hq : (2 * ftau σ + 1) ^ 2 + 4 ≤ (125 / 100 : ℝ) * (1999 / 1000 * ftau σ - 2) ^ 2 := by
        nlinarith only [ht, sq_nonneg (ftau σ - 17)]
      have hmul := mul_le_mul_of_nonneg_right hq htp.le
      nlinarith only [hmul, ht]
    linarith
  have hf3 : ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / (16 * (fdc σ) ^ 2 * (1 + fsu σ * (σ - fdr σ))) ≤
      102 / 100 := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (fdc_pos σ))) (fr2_inv_pos σ))]
    have h2sd : (2 * σ + fdr σ) ^ 2 ≤ 9 * ftau σ := by
      have h1 : 2 * σ + fdr σ ≤ 3 * Real.sqrt (ftau σ) := by linarith
      have hsq := mul_self_le_mul_self (by linarith [fdr_pos σ]) h1
      have hsq2 : (3 * Real.sqrt (ftau σ)) * (3 * Real.sqrt (ftau σ)) = 9 * ftau σ := by
        have := Real.mul_self_sqrt htp.le; nlinarith only [this]
      nlinarith only [hsq, hsq2]
    have hnum : (2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2 ≤ 4 * (fdc σ) ^ 2 := by linarith
    nlinarith only [hnum, hr2_lb, sq_pos_of_pos (fdc_pos σ)]
  have hprod_le : (fM0 σ / 2) ^ 2 ≤ (58 / 100 : ℝ) ^ 2 := by
    rw [hsq_eq]
    have h12 : ((fs σ / fsu σ) ^ 2 / (fsu σ * Rs ^ 3)) *
        (((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) / (fsu σ - σ - fdr σ) ^ 2) ≤
        (251 / 1000 : ℝ) * (125 / 100 : ℝ) :=
      mul_le_mul hf1 hf2 (by positivity) (by norm_num)
    have h123 : ((fs σ / fsu σ) ^ 2 / (fsu σ * Rs ^ 3)) *
        (((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) / (fsu σ - σ - fdr σ) ^ 2) *
        (((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / (16 * (fdc σ) ^ 2 * (1 + fsu σ * (σ - fdr σ)))) ≤
        (251 / 1000 : ℝ) * (125 / 100 : ℝ) * (102 / 100 : ℝ) :=
      mul_le_mul h12 hf3 (by positivity) (by norm_num)
    linarith [show (251 / 1000 : ℝ) * (125 / 100 : ℝ) * (102 / 100 : ℝ) ≤ (58 / 100 : ℝ) ^ 2 by
      norm_num]
  nlinarith only [hprod_le, hM0_nn]

/-- Analytic Regime R tail bound `1.32 sin(2π/3 - θ) ≤ 1 - R/r1` for ALL `σ ≥ 4`. -/
theorem regimeR_tail_gap {σ : ℝ} (hσ : 4 ≤ σ) :
    (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) ≤ 1 - fR σ / fr1 σ := by
  have ht : 17 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hsu_pos := fsu_pos σ
  have hsu_lb : (1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ) ≤ fsu σ := fsu_ge_1999_of_ge_four hσ
  have hsig_lt_st : σ < Real.sqrt (ftau σ) := by
    have : σ ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; unfold ftau; linarith
    nlinarith
  have hdr_lt_st : fdr σ < Real.sqrt (ftau σ) := fdr_lt_sqrt_tau σ
  have hdc2_lb : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc2_ub : (fdc σ) ^ 2 ≤ 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
  have hsu_inv_le : (fsu σ)⁻¹ ≤ 1 / 139 := by
    rw [inv_le_iff_one_le_mul₀ hsu_pos]
    have hst4 : 4 ≤ Real.sqrt (ftau σ) := by
      have : 4 ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
      nlinarith
    have h1 : (1999 / 1000 : ℝ) * 17 * 4 ≤ (1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ) := by
      have := mul_le_mul ht hst4 (by norm_num) htp.le
      nlinarith only [this]
    have h2 : (139 : ℝ) ≤ fsu σ := by
      have hsq : 139 ^ 2 ≤ ((1999 / 1000 : ℝ) * ftau σ * Real.sqrt (ftau σ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]
        have : (17 : ℝ) ^ 3 ≤ (ftau σ) ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
        linarith
      nlinarith only [hsq, hsu_lb, hsu_pos, h1]
    linarith
  rw [sin_two_pi_div_three_sub_fth]
  have hgap_eq : 1 - fR σ / fr1 σ = ((fR σ)⁻¹ - (fr1 σ)⁻¹) * fR σ := by
    rw [sub_mul, inv_mul_cancel₀ (fR_pos σ).ne', div_eq_mul_inv, mul_comm]
  rw [hgap_eq]
  have hrew : (132 / 100 : ℝ) * ((Real.sqrt 3 + fsu σ * (fdc σ - Real.sqrt 3 * σ)) * fR σ / 2) =
      ((66 / 100 : ℝ) * (Real.sqrt 3 + fsu σ * (fdc σ - Real.sqrt 3 * σ))) * fR σ := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_right ?_ (fR_pos σ).le
  set Rs := (fR σ)⁻¹ / fsu σ
  set r1s := (fr1 σ)⁻¹ / fsu σ
  have hRs_pos : 0 < Rs := div_pos (inv_pos.mpr (fR_pos σ)) hsu_pos
  have hr1s_pos : 0 < r1s := div_pos (inv_pos.mpr (fr1_pos σ)) hsu_pos
  have hRs_sq : Rs ^ 2 = ((fsu σ)⁻¹ - σ) ^ 2 + (fdc σ) ^ 2 := by
    dsimp only [Rs]; rw [div_pow, fR_inv_sq]; field_simp [hsu_pos.ne']
  have hr1s_eq : r1s = (fsu σ)⁻¹ + σ + fdr σ := by
    dsimp only [r1s]; unfold fr1; rw [inv_inv]; field_simp [hsu_pos.ne']; ring
  have hdiff_sq : (Rs - r1s) * (Rs + r1s) =
      6 - 2 * σ * (fdr σ - σ) - (4 * σ + 2 * fdr σ) * (fsu σ)⁻¹ := by
    have h1 : (Rs - r1s) * (Rs + r1s) = Rs ^ 2 - r1s ^ 2 := by ring
    rw [h1, hRs_sq, hr1s_eq]
    have hdr2 := fdr_sq σ; have hdc2 := fdc_sq σ; have htau : ftau σ = 1 + σ ^ 2 := rfl
    linear_combination hdc2 - hdr2 + 2 * htau
  have hdr_sub_ub : 2 * σ * (fdr σ - σ) ≤ 1 / 10 := by
    have h1 := fdr_lt_S2 (by linarith : σ ≠ 0)
    rw [abs_of_pos (by linarith)] at h1
    have h2 : 2 * σ * (3 / (8 * ftau σ * σ)) = 3 / (4 * ftau σ) := by
      field_simp [(by linarith : σ ≠ 0)]; ring
    have h3 : 3 / (4 * ftau σ) ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith only [h1, h2, h3, hσ]
  have hinv_term : (4 * σ + 2 * fdr σ) * (fsu σ)⁻¹ ≤ 3 / 10 := by
    have h1 : 4 * σ + 2 * fdr σ ≤ 6 * Real.sqrt (ftau σ) := by linarith
    have h2 : 6 * Real.sqrt (ftau σ) / fsu σ ≤ 3 / 10 := by
      rw [div_le_iff₀ hsu_pos]
      nlinarith only [hsu_lb, ht, hst]
    have : (4 * σ + 2 * fdr σ) * (fsu σ)⁻¹ ≤ 6 * Real.sqrt (ftau σ) / fsu σ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hsu_pos.le)
    linarith
  have hRs_ub : Rs ≤ (205 / 100 : ℝ) * Real.sqrt (ftau σ) := by
    have hsq : Rs ^ 2 ≤ ((205 / 100 : ℝ) * Real.sqrt (ftau σ)) ^ 2 := by
      rw [hRs_sq, mul_pow, Real.sq_sqrt htp.le]
      have hsig2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hinv2 : ((fsu σ)⁻¹) ^ 2 ≤ 1 := by nlinarith only [hsu_inv_le, inv_pos.mpr hsu_pos]
      have hinv_pos : 0 < (fsu σ)⁻¹ := inv_pos.mpr hsu_pos
      nlinarith only [hsig2, hdc2_ub, hinv2, hinv_pos, hσ, ht]
    nlinarith only [hsq, hRs_pos, hst]
  have hr1s_ub : r1s ≤ (205 / 100 : ℝ) * Real.sqrt (ftau σ) := by
    rw [hr1s_eq]
    have hst1 : 1 ≤ Real.sqrt (ftau σ) := by
      have : 1 ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
      nlinarith only [this, hst]
    linarith
  have hRs_sub_lb : (56 / 10 : ℝ) / ((41 / 10 : ℝ) * Real.sqrt (ftau σ)) ≤ Rs - r1s := by
    have hnum : (56 / 10 : ℝ) ≤ (Rs - r1s) * (Rs + r1s) := by linarith
    have hden : Rs + r1s ≤ (41 / 10 : ℝ) * Real.sqrt (ftau σ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    have hpos_diff : 0 < Rs - r1s := pos_of_mul_pos_left (a := Rs - r1s) (b := Rs + r1s) (by
      linarith) (by linarith)
    nlinarith only [hnum, hden, hpos_diff]
  have hdc_sub_ub : fdc σ - Real.sqrt 3 * σ ≤ (61 / 10 : ℝ) / ((335 / 100 : ℝ) * Real.sqrt (ftau σ))
    := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hprod : (fdc σ - Real.sqrt 3 * σ) * (fdc σ + Real.sqrt 3 * σ) = 2 * fc σ - 2 * ftau σ + 5
      := by
      have h1 : (fdc σ - Real.sqrt 3 * σ) * (fdc σ + Real.sqrt 3 * σ) = (fdc σ) ^ 2 - 3 * σ ^ 2 :=
        by
        linear_combination -σ ^ 2 * hsq3
      have hdc2 := fdc_sq σ; have htau : ftau σ = 1 + σ ^ 2 := rfl
      linarith
    have hnum : 2 * fc σ - 2 * ftau σ + 5 ≤ 61 / 10 := by
      have hc := fc_lt_S1 σ
      have h38 : 3 / (8 * ftau σ) ≤ 5 / 100 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hsig_lb : (97 / 100 : ℝ) * Real.sqrt (ftau σ) ≤ σ := by
      have hsq : ((97 / 100 : ℝ) * Real.sqrt (ftau σ)) ^ 2 ≤ σ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htp.le]; unfold ftau; nlinarith only [ht, hσ]
      nlinarith only [hsq, hst, hσ]
    have hsqrt3_lb : (173 / 100 : ℝ) ≤ Real.sqrt 3 := by
      have : (173 / 100 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    have hdc_lb : (173 / 100 : ℝ) * Real.sqrt (ftau σ) ≤ fdc σ := by
      have hsq : ((173 / 100 : ℝ) * Real.sqrt (ftau σ)) ^ 2 ≤ (fdc σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htp.le]; nlinarith only [hdc2_lb, ht]
      nlinarith only [hsq, fdc_pos σ, hst]
    have hden_lb : (335 / 100 : ℝ) * Real.sqrt (ftau σ) ≤ fdc σ + Real.sqrt 3 * σ := by
      have := mul_le_mul hsqrt3_lb hsig_lb (by positivity) (Real.sqrt_nonneg 3)
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hpos_sub : 0 ≤ fdc σ - Real.sqrt 3 * σ := by
      have h0 : 0 ≤ 2 * fc σ - 2 * ftau σ + 5 := by linarith [fc_gt_tau_add_half σ]
      have hdenp : 0 < fdc σ + Real.sqrt 3 * σ := by have := fdc_pos σ; positivity
      nlinarith only [hprod, h0, hdenp]
    nlinarith only [hprod, hnum, hden_lb, hpos_sub]
  have hsqrt3_div : Real.sqrt 3 / fsu σ ≤ (1 / 10 : ℝ) / Real.sqrt (ftau σ) := by
    rw [div_le_div_iff₀ hsu_pos hst]
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      have : (Real.sqrt 3) ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 3]
    have h1 : Real.sqrt 3 * Real.sqrt (ftau σ) ≤ 2 * Real.sqrt (ftau σ) := by
      nlinarith only [hsq3, hst]
    have h2 : (33 / 10 : ℝ) * Real.sqrt (ftau σ) ≤ (1 / 10 : ℝ) * fsu σ := by
      have : (1999 / 1000 : ℝ) * 17 * Real.sqrt (ftau σ) ≤ (1999 / 1000 : ℝ) * ftau σ * Real.sqrt
        (ftau σ) := by
        nlinarith only [ht, hst]
      linarith
    linarith
  have hgoal_div : (66 / 100 : ℝ) * (Real.sqrt 3 / fsu σ + (fdc σ - Real.sqrt 3 * σ)) ≤ Rs - r1s :=
    by
    have hnum : (66 / 100 : ℝ) * ((1 / 10 : ℝ) + (61 / 10 : ℝ) / (335 / 100 : ℝ)) ≤
        (56 / 10 : ℝ) / (41 / 10 : ℝ) := by norm_num
    have hL : (66 / 100 : ℝ) * (Real.sqrt 3 / fsu σ + (fdc σ - Real.sqrt 3 * σ)) ≤
        ((66 / 100 : ℝ) * ((1 / 10 : ℝ) + (61 / 10 : ℝ) / (335 / 100 : ℝ))) / Real.sqrt (ftau σ) :=
          by
      have hsum := add_le_add hsqrt3_div hdc_sub_ub
      have hrew2 : (1 / 10 : ℝ) / Real.sqrt (ftau σ) + (61 / 10 : ℝ) / ((335 / 100 : ℝ) * Real.sqrt
        (ftau σ)) =
          ((1 / 10 : ℝ) + (61 / 10 : ℝ) / (335 / 100 : ℝ)) / Real.sqrt (ftau σ) := by
            field_simp [hst.ne']
      rw [hrew2] at hsum; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    have hR : ((56 / 10 : ℝ) / (41 / 10 : ℝ)) / Real.sqrt (ftau σ) ≤ Rs - r1s := by
      have : ((56 / 10 : ℝ) / (41 / 10 : ℝ)) / Real.sqrt (ftau σ) =
          (56 / 10 : ℝ) / ((41 / 10 : ℝ) * Real.sqrt (ftau σ)) := by field_simp [hst.ne']
      linarith
    have hmid := div_le_div_of_nonneg_right hnum hst.le
    linarith
  have hmul_su := mul_le_mul_of_nonneg_left hgoal_div hsu_pos.le
  have hLHS_su : fsu σ * ((66 / 100 : ℝ) * (Real.sqrt 3 / fsu σ + (fdc σ - Real.sqrt 3 * σ))) =
      (66 / 100 : ℝ) * (Real.sqrt 3 + fsu σ * (fdc σ - Real.sqrt 3 * σ)) := by
        field_simp [hsu_pos.ne']
  have hRHS_su : fsu σ * (Rs - r1s) = (fR σ)⁻¹ - (fr1 σ)⁻¹ := by
    dsimp only [Rs, r1s]; field_simp [hsu_pos.ne']
  linarith

theorem regimeR_tail_bounds {σ : ℝ} (hσ : 4 ≤ σ) :
    fM0 σ / 2 ≤ 58 / 100 ∧
    (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) ≤ 1 - fR σ / fr1 σ :=
  ⟨regimeR_tail_M0 hσ, regimeR_tail_gap hσ⟩

/-! ### 5. Analytic Regime L Tail Bounds (`σ ≤ -10`) -/

private theorem fsu_ge_19999_of_ge_ten {a : ℝ} (ha : 10 ≤ a) :
    (19999 / 10000 : ℝ) * ftau a * Real.sqrt (ftau a) ≤ fsu a := by
  have ht : 101 ≤ ftau a := by unfold ftau; nlinarith
  have htp : 0 < ftau a := by linarith
  have hst : 0 < Real.sqrt (ftau a) := Real.sqrt_pos.mpr htp
  have hsub := fsu_ge_two_tau_sqrt_sub (by linarith : 0 ≤ a)
  have hinv_le : (ftau a * Real.sqrt (ftau a))⁻¹ ≤ (1 / 10000 : ℝ) * ftau a * Real.sqrt (ftau a) :=
    by
    rw [inv_le_iff_one_le_mul₀ (mul_pos htp hst)]
    have hsq : (ftau a * Real.sqrt (ftau a)) * ((1 / 10000 : ℝ) * ftau a * Real.sqrt (ftau a)) =
        (1 / 10000 : ℝ) * (ftau a) ^ 3 := by
      have := Real.mul_self_sqrt htp.le
      linear_combination (1 / 10000 : ℝ) * (ftau a) ^ 2 * this
    have ht3 : (101 : ℝ) ^ 3 ≤ (ftau a) ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    linarith
  linarith

private theorem regimeL_tail_AQ {σ : ℝ} (hσ : σ ≤ -10) :
    fA σ ≤ 215 / 100 ∧
    fQ σ ≤ (62 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (360 / 100 : ℝ) / Real.sin (fth σ) := by
  set a := -σ
  have ha : 10 ≤ a := by dsimp only [a]; linarith
  have ht : 101 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have hst10 : 10 ≤ Real.sqrt (ftau σ) := by
    have : (10 : ℝ) ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
    nlinarith only [this, hst]
  have ha_lt_st : a < Real.sqrt (ftau σ) := by
    have : a ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by
      rw [Real.sq_sqrt htp.le]; unfold ftau; dsimp only [a]; nlinarith
    nlinarith only [this, hst, ha]
  set V := fsu a
  have hV_pos : 0 < V := fsu_pos a
  have hsu_eq : fsu σ = V⁻¹ := by
    have h1 : fsu (-a) = (fsu a)⁻¹ := fsu_neg a
    have h2 : -a = σ := by dsimp only [a]; ring
    rwa [h2] at h1
  have hV_lb : (19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau σ) ≤ V := by
    have h1 := fsu_ge_19999_of_ge_ten ha
    have hta : ftau a = ftau σ := by dsimp only [a]; exact ftau_neg σ
    rwa [hta] at h1
  have hV_inv_le : V⁻¹ ≤ 1 / 2000 := by
    rw [inv_le_iff_one_le_mul₀ hV_pos]
    have h1 : (101 : ℝ) * 10 ≤ ftau σ * Real.sqrt (ftau σ) := mul_le_mul ht hst10 (by norm_num)
      htp.le
    nlinarith only [hV_lb, h1]
  have hdc2_lb : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc2_ub : (fdc σ) ^ 2 ≤ 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
  have hdc_lb : Real.sqrt 3 * Real.sqrt (ftau σ) < fdc σ := by
    have hsq : (Real.sqrt 3 * Real.sqrt (ftau σ)) ^ 2 < (fdc σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt htp.le]; linarith
    nlinarith only [hsq, fdc_pos σ, Real.sqrt_nonneg 3, hst]
  have hdc_ub : fdc σ ≤ (1745 / 1000 : ℝ) * Real.sqrt (ftau σ) := by
    have hsq : (fdc σ) ^ 2 ≤ ((1745 / 1000 : ℝ) * Real.sqrt (ftau σ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; nlinarith only [hdc2_ub, ht]
    nlinarith only [hsq, fdc_pos σ, hst]
  have hR_le_one : fR σ ≤ 1 := by
    have hinv_ge : 1 ≤ (fR σ)⁻¹ := by
      have hsq : 1 ^ 2 ≤ ((fR σ)⁻¹) ^ 2 := by
        rw [fR_inv_sq, hsu_eq]
        have hge1 : 1 ≤ 1 - V⁻¹ * σ := by
          have : V⁻¹ * σ = -(V⁻¹ * a) := by dsimp only [a]; ring
          rw [this]; nlinarith only [inv_pos.mpr hV_pos, ha]
        nlinarith only [hge1, sq_nonneg (V⁻¹ * fdc σ)]
      nlinarith only [hsq, inv_pos.mpr (fR_pos σ)]
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1) hinv_ge
    rwa [inv_inv, inv_one] at h1
  have hY2_lb : 4 * ftau σ + 1 ≤ ‖fY σ‖ ^ 2 := by
    rw [fY_norm_sq, hsu_eq]
    have ha2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have h2aV : 2 * a * V⁻¹ ≤ 1 := by
      have h1 : 2 * a ≤ V := by
        have : 2 * Real.sqrt (ftau σ) ≤ V := by nlinarith only [hV_lb, ht, hst]
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hV_pos.le)
      rwa [mul_inv_cancel₀ hV_pos.ne'] at h2
    have hsig_eq : (V⁻¹ + σ) ^ 2 = V⁻¹ ^ 2 - 2 * a * V⁻¹ + σ ^ 2 := by dsimp only [a]; ring
    rw [hsig_eq]
    nlinarith only [ha2, h2aV, hdc2_lb, sq_nonneg (V⁻¹)]
  have hY2_ub : ‖fY σ‖ ^ 2 ≤ 4 * ftau σ + 3 := by
    rw [fY_norm_sq, hsu_eq]
    have ha2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hsq_le : (V⁻¹ + σ) ^ 2 ≤ σ ^ 2 := by
      have h1 : V⁻¹ ≤ 2 * a := by linarith
      have h2 : (V⁻¹ + σ) ^ 2 - σ ^ 2 = V⁻¹ * (V⁻¹ - 2 * a) := by dsimp only [a]; ring
      nlinarith only [h1, h2, inv_pos.mpr hV_pos]
    linarith
  have hY_lb : 2 * Real.sqrt (ftau σ) ≤ ‖fY σ‖ := by
    have hsq : (2 * Real.sqrt (ftau σ)) ^ 2 ≤ ‖fY σ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; linarith
    nlinarith only [hsq, fY_norm_pos σ, hst]
  have hsin_pos : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have hsin_ub : Real.sin (fth σ) ≤ 87 / 10000 := by
    rw [sin_fth, hsu_eq]
    have h1 : V⁻¹ * fdc σ * fR σ ≤ fdc σ / V := by
      rw [div_eq_mul_inv, mul_comm (fdc σ) (V⁻¹)]
      exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hV_pos.le) (fdc_pos σ).le) hR_le_one
    have h2 : fdc σ / V ≤ 87 / 10000 := by
      rw [div_le_iff₀ hV_pos]
      have h3 : (1745 / 1000 : ℝ) ≤ (87 / 10000 : ℝ) * (19999 / 10000 : ℝ) * ftau σ := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hst.le
      have h5 : (87 / 10000 : ℝ) * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau σ)) ≤ (87 / 10000
        : ℝ) * V :=
        mul_le_mul_of_nonneg_left hV_lb (by norm_num)
      linarith
    linarith
  -- (i) fA ≤ 2.15 via three_fT0_sub_fkap_sub_one
  have hfA : fA σ ≤ 215 / 100 := by
    unfold fA; simp only [show σ < 0 by linarith, ↓reduceIte]
    have hfd1 : fd1 σ = -(3 / 2 : ℂ) + (1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1) := by
      rw [fd1_eq_T0]; ring
    have h3T : ‖3 * fT0 σ - fkap σ - 1‖ ≤ 1 / 5 := by
      have hid := three_fT0_sub_fkap_sub_one σ
      set reN : ℝ := 3 * (fsu σ) ^ 2 + 6 * σ * fsu σ * (ftau σ + fc σ + 2) +
          4 * (ftau σ) ^ 2 * (ftau σ - fc σ) + 2 * ftau σ * fc σ - 4 * fc σ - 7
      set imN : ℝ := fdc σ * (4 * σ * ftau σ * (fc σ - ftau σ - 1) + 2 * σ * (fc σ + 1) +
          6 * fsu σ * (fc σ - ftau σ + 1))
      have hden_pos : 0 < ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm]
        have := fdc_pos σ; have := fY_norm_pos σ; have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) <
          3)
        positivity
      have hnorm_eq : ‖3 * fT0 σ - fkap σ - 1‖ * ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ =
          ‖(reN : ℂ) + (imN : ℂ) * Complex.I‖ := by
        rw [← norm_mul, hid]
      have hden_lb : 12 * (ftau σ) ^ 2 ≤ ‖2 * Complex.I * (fdc σ : ℂ) * fY σ * fw σ‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm]
        have hmul1 : (Real.sqrt 3 * Real.sqrt (ftau σ)) * (2 * Real.sqrt (ftau σ)) ≤ fdc σ * ‖fY σ‖
          :=
          mul_le_mul hdc_lb.le hY_lb (by positivity) (fdc_pos σ).le
        have hst2 : (Real.sqrt 3 * Real.sqrt (ftau σ)) * (2 * Real.sqrt (ftau σ)) = 2 * Real.sqrt 3
          * ftau σ := by
          have := Real.mul_self_sqrt htp.le
          linear_combination 2 * Real.sqrt 3 * this
        rw [hst2] at hmul1
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ Real.sqrt 3 * ftau
          σ)
        have hsq3 : 2 * Real.sqrt 3 * ftau σ * (Real.sqrt 3 * ftau σ) = 6 * (ftau σ) ^ 2 := by
          have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
          linear_combination 2 * (ftau σ) ^ 2 * this
        linarith
      set δ := fc σ - ftau σ - 1 / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [fc_gt_tau_add_half σ]
      have hδ_ub : δ < 3 / (8 * ftau σ) := by dsimp only [δ]; linarith [fc_lt_S1 σ]
      have htδ_ub : ftau σ * δ < 3 / 8 := by
        have h := mul_lt_mul_of_pos_left hδ_ub htp
        have hrew : ftau σ * (3 / (8 * ftau σ)) = 3 / 8 := by field_simp [htp.ne']
        linarith
      have hre_abs : |reN| ≤ 10 * ftau σ := by
        have hrew : reN = 3 * (V⁻¹) ^ 2 - 6 * a * V⁻¹ * (2 * ftau σ + 5 / 2 + δ) +
            ftau σ - (4 * ftau σ - 2) * (ftau σ * δ) - 4 * ftau σ - 4 * δ - 9 := by
          dsimp only [reN, δ, a]; rw [hsu_eq]; ring
        have h1 : 0 ≤ 3 * (V⁻¹) ^ 2 := by positivity
        have h2 : 3 * (V⁻¹) ^ 2 ≤ 1 := by nlinarith only [hV_inv_le, inv_pos.mpr hV_pos]
        have h3 : 0 ≤ 6 * a * V⁻¹ * (2 * ftau σ + 5 / 2 + δ) := by
          have := inv_pos.mpr hV_pos; positivity
        have h4 : 6 * a * V⁻¹ * (2 * ftau σ + 5 / 2 + δ) ≤ ftau σ := by
          have h1' : 6 * a * V⁻¹ ≤ 1 / 10 := by
            have haV : a * V⁻¹ ≤ 1 / 60 := by
              rw [← div_eq_mul_inv, div_le_iff₀ hV_pos]
              have : 60 * Real.sqrt (ftau σ) ≤ V := by nlinarith only [hV_lb, ht, hst]
              linarith
            linarith
          have h2' : 2 * ftau σ + 5 / 2 + δ ≤ 3 * ftau σ := by
            have : δ ≤ 1 := by nlinarith only [htδ_ub, ht]
            linarith
          have hmul := mul_le_mul h1' h2' (by linarith) (by norm_num)
          linarith
        have h5 : 0 ≤ (4 * ftau σ - 2) * (ftau σ * δ) := mul_nonneg (by linarith) (mul_nonneg htp.le
          hδ_pos.le)
        have h6 : (4 * ftau σ - 2) * (ftau σ * δ) ≤ (3 / 2 : ℝ) * ftau σ := by
          nlinarith only [ht, htδ_ub, hδ_pos, htp]
        have h7 : δ ≤ 1 := by nlinarith only [htδ_ub, ht]
        rw [hrew, abs_le]; constructor <;> linarith
      have him_abs : |imN| ≤ 20 * ftau σ := by
        have hrew : imN = fdc σ * (-a * (4 * (ftau σ * δ) + 3 + 2 * δ) + 6 * V⁻¹ * (3 / 2 + δ)) :=
          by
          dsimp only [imN, δ, a]; rw [hsu_eq]; ring
        have hδ1 : δ ≤ 1 := by nlinarith only [htδ_ub, ht]
        have hbr : |-a * (4 * (ftau σ * δ) + 3 + 2 * δ) + 6 * V⁻¹ * (3 / 2 + δ)| ≤ 10 * Real.sqrt
          (ftau σ) := by
          have h1 : 0 ≤ a * (4 * (ftau σ * δ) + 3 + 2 * δ) :=
            mul_nonneg (by linarith) (by linarith [mul_nonneg htp.le hδ_pos.le])
          have h2 : a * (4 * (ftau σ * δ) + 3 + 2 * δ) ≤ 7 * Real.sqrt (ftau σ) := by
            have h3 : 4 * (ftau σ * δ) + 3 + 2 * δ ≤ 7 := by linarith
            nlinarith only [h3, ha_lt_st, ha]
          have h4 : 0 ≤ 6 * V⁻¹ * (3 / 2 + δ) := by have := inv_pos.mpr hV_pos; positivity
          have h5 : 6 * V⁻¹ * (3 / 2 + δ) ≤ Real.sqrt (ftau σ) := by
            nlinarith only [hV_inv_le, hδ1, hst10, inv_pos.mpr hV_pos]
          rw [abs_le]; constructor <;> linarith
        rw [hrew, abs_mul, abs_of_pos (fdc_pos σ)]
        have hmul := mul_le_mul hdc_ub hbr (abs_nonneg _) (by positivity)
        have hst2 : (1745 / 1000 : ℝ) * Real.sqrt (ftau σ) * (10 * Real.sqrt (ftau σ)) = (1745 / 100
          : ℝ) * ftau σ := by
          have := Real.mul_self_sqrt htp.le
          linear_combination (1745 / 100 : ℝ) * this
        linarith
      have hnum_ub : ‖(reN : ℂ) + (imN : ℂ) * Complex.I‖ ≤ 30 * ftau σ := by
        calc ‖(reN : ℂ) + (imN : ℂ) * Complex.I‖
            ≤ ‖(reN : ℂ)‖ + ‖(imN : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |reN| + |imN| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 30 * ftau σ := by linarith
      have hmul_le : ‖3 * fT0 σ - fkap σ - 1‖ * (12 * (ftau σ) ^ 2) ≤ 30 * ftau σ := by
        have := mul_le_mul_of_nonneg_left hden_lb (norm_nonneg (3 * fT0 σ - fkap σ - 1))
        linarith
      nlinarith only [hmul_le, ht]
    rw [hfd1]
    have htri : ‖-(3 / 2 : ℂ) + (1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1)‖ ≤
        3 / 2 + (1 / 2 : ℝ) * ‖3 * fT0 σ - fkap σ - 1‖ := by
      calc ‖-(3 / 2 : ℂ) + (1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1)‖
          ≤ ‖-(3 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ) * (3 * fT0 σ - fkap σ - 1)‖ := norm_add_le _ _
        _ = 3 / 2 + (1 / 2 : ℝ) * ‖3 * fT0 σ - fkap σ - 1‖ := by rw [norm_neg, norm_mul]; norm_num
    linarith
  -- (ii) fQ ≤ 0.62/sin² + 3.60/sin
  have hfQ : fQ σ ≤ (62 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (360 / 100 : ℝ) / Real.sin (fth σ) :=
    by
    have hkap_s : ‖fkap σ‖ * Real.sin (fth σ) ≤ 871 / 1000 := by
      rw [fkap_norm_eq_tau, sin_fth, hsu_eq]
      have h1 : 2 * ftau σ * Real.sqrt (ftau σ) / ‖fY σ‖ * (V⁻¹ * fdc σ * fR σ) ≤
          (2 * ftau σ * Real.sqrt (ftau σ) / V) * (fdc σ / ‖fY σ‖) := by
        have hrew : 2 * ftau σ * Real.sqrt (ftau σ) / ‖fY σ‖ * (V⁻¹ * fdc σ * fR σ) =
            ((2 * ftau σ * Real.sqrt (ftau σ) / V) * (fdc σ / ‖fY σ‖)) * fR σ := by
          field_simp [(fY_norm_pos σ).ne', hV_pos.ne']
        rw [hrew]
        exact mul_le_of_le_one_right (by have := fdc_pos σ; have := fY_norm_pos σ; positivity)
          hR_le_one
      have h2 : 2 * ftau σ * Real.sqrt (ftau σ) / V ≤ 20000 / 19999 := by
        rw [div_le_iff₀ hV_pos]; linarith
      have h3 : fdc σ / ‖fY σ‖ ≤ (871 / 1000 : ℝ) * (19999 / 20000 : ℝ) := by
        rw [div_le_iff₀ (fY_norm_pos σ)]
        have hsq : (fdc σ) ^ 2 ≤ (((871 / 1000 : ℝ) * (19999 / 20000 : ℝ)) * ‖fY σ‖) ^ 2 := by
          rw [mul_pow]; nlinarith only [hdc2_ub, hY2_lb, ht]
        nlinarith only [hsq, fdc_pos σ, fY_norm_pos σ]
      have h4 := mul_le_mul h2 h3 (div_nonneg (fdc_pos σ).le (fY_norm_pos σ).le) (by norm_num)
      linarith
    have hT0_s : ‖fT0 σ‖ * Real.sin (fth σ) ≤ 289 / 1000 := by
      rw [fT0_norm, sin_fth, hsu_eq]
      have hrew : 2 * (ftau σ) ^ 2 / (Real.sqrt 3 * fdc σ * ‖fY σ‖) * (V⁻¹ * fdc σ * fR σ) =
          (2 * (ftau σ) ^ 2 / (Real.sqrt 3 * ‖fY σ‖ * V)) * fR σ := by
        field_simp [(fdc_pos σ).ne', (fY_norm_pos σ).ne', hV_pos.ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      rw [hrew]
      have h1 : (2 * (ftau σ) ^ 2 / (Real.sqrt 3 * ‖fY σ‖ * V)) * fR σ ≤
          2 * (ftau σ) ^ 2 / (Real.sqrt 3 * ‖fY σ‖ * V) :=
        mul_le_of_le_one_right (by positivity) hR_le_one
      have h2 : 2 * (ftau σ) ^ 2 / (Real.sqrt 3 * ‖fY σ‖ * V) ≤ 289 / 1000 := by
        rw [div_le_iff₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (fY_norm_pos σ))
          hV_pos)]
        have hprod : (2 * Real.sqrt (ftau σ)) * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau σ))
          ≤ ‖fY σ‖ * V :=
          mul_le_mul hY_lb hV_lb (by positivity) (fY_norm_pos σ).le
        have hst2 : (2 * Real.sqrt (ftau σ)) * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau σ)) =
            (39998 / 10000 : ℝ) * (ftau σ) ^ 2 := by
          have := Real.mul_self_sqrt htp.le
          linear_combination (39998 / 10000 : ℝ) * ftau σ * this
        rw [hst2] at hprod
        have hsq3 : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
          have : (1732 / 1000 : ℝ) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          nlinarith only [this, Real.sqrt_nonneg 3]
        have hmul := mul_le_mul hsq3 hprod (by positivity) (Real.sqrt_nonneg 3)
        have hrew2 : Real.sqrt 3 * (‖fY σ‖ * V) = Real.sqrt 3 * ‖fY σ‖ * V := by ring
        rw [hrew2] at hmul
        nlinarith only [hmul, sq_pos_of_pos htp]
      linarith
    have hd3t_s2 : ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ
      * fw σ)‖ *
        (Real.sin (fth σ)) ^ 2 ≤ 253 / 1000 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fs_pos σ),
        norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fsu_pos σ),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fdc_pos σ), fw_norm]
      have hZ_norm : ‖fzcInv σ‖ = (fR σ)⁻¹ := by unfold fR fzc; rw [norm_inv, inv_inv]
      rw [hZ_norm]
      have hfs : fs σ = 2 * ftau σ * Real.sqrt (ftau σ) * fsu σ := by
        have := fs_div_fsu σ; field_simp [(fsu_pos σ).ne'] at this ⊢; linarith
      have hrew : fs σ * ‖fY σ‖ / (8 * 1 * (fsu σ) ^ 2 * fdc σ * (fR σ)⁻¹ * (Real.sqrt 3 * ftau σ))
        *
          (Real.sin (fth σ)) ^ 2 =
          (Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ / (4 * Real.sqrt 3 * V)) * (fR σ) ^ 3 := by
        rw [hfs, sin_fth, hsu_eq]
        field_simp [hV_pos.ne', (fdc_pos σ).ne', (fR_pos σ).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne', htp.ne']
        ring
      rw [hrew]
      have hR3 : (fR σ) ^ 3 ≤ 1 := by
        have := pow_le_pow_left₀ (fR_pos σ).le hR_le_one 3; simpa using this
      have h1 : (Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ / (4 * Real.sqrt 3 * V)) * (fR σ) ^ 3 ≤
          Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ / (4 * Real.sqrt 3 * V) :=
        mul_le_of_le_one_right (by
          have := fdc_pos σ
          positivity) hR3
      have h2 : Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ / (4 * Real.sqrt 3 * V) ≤ 253 / 1000 := by
        rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) hV_pos)]
        have hYdc_sq : (‖fY σ‖ * fdc σ) ^ 2 ≤ (1226 / 100 : ℝ) * (ftau σ) ^ 2 := by
          rw [mul_pow]
          have hmul := mul_le_mul hY2_ub hdc2_ub (sq_nonneg _) (by positivity)
          nlinarith only [hmul, ht]
        have hsq : (Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ) ^ 2 ≤
            ((253 / 1000 : ℝ) * (4 * Real.sqrt 3 * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau
              σ)))) ^ 2 := by
          have hL : (Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ) ^ 2 = ftau σ * (‖fY σ‖ * fdc σ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt htp.le]; ring
          have hR : ((253 / 1000 : ℝ) * (4 * Real.sqrt 3 * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt
            (ftau σ)))) ^ 2 =
              ((253 / 1000 : ℝ) * 4 * (19999 / 10000 : ℝ)) ^ 2 * 3 * (ftau σ) ^ 3 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤
              3),
              Real.sq_sqrt htp.le]; ring
          rw [hL, hR]
          have hconst : (1226 / 100 : ℝ) ≤ ((253 / 1000 : ℝ) * 4 * (19999 / 10000 : ℝ)) ^ 2 * 3 :=
            by
            norm_num
          have hmul1 := mul_le_mul_of_nonneg_left hYdc_sq htp.le
          have hmul2 := mul_le_mul_of_nonneg_right hconst (pow_nonneg htp.le 3)
          nlinarith only [hmul1, hmul2]
        have hstep : Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ ≤
            (253 / 1000 : ℝ) * (4 * Real.sqrt 3 * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau
              σ))) := by
          have hposL : 0 ≤ Real.sqrt (ftau σ) * ‖fY σ‖ * fdc σ := by
            have := fY_norm_pos σ; have := fdc_pos σ; positivity
          have hposR : 0 ≤ (253 / 1000 : ℝ) * (4 * Real.sqrt 3 * ((19999 / 10000 : ℝ) * ftau σ *
            Real.sqrt (ftau σ))) := by
            have := Real.sqrt_nonneg 3; positivity
          nlinarith only [hsq, hposL, hposR]
        have hVstep := mul_le_mul_of_nonneg_left hV_lb
          (by positivity : (0 : ℝ) ≤ (253 / 1000 : ℝ) * (4 * Real.sqrt 3))
        linarith
      linarith
    have hd2_s2 : ‖fd2 σ‖ * (Real.sin (fth σ)) ^ 2 ≤
        (Real.sin (fth σ)) ^ 2 + 4 * (871 / 1000 : ℝ) * Real.sin (fth σ) +
        (871 / 1000 + Real.sin (fth σ)) * (289 / 1000 : ℝ) := by
      have hd2_tri : ‖fd2 σ‖ ≤ 1 + 4 * ‖fkap σ‖ + (‖fkap σ‖ + 1) * ‖fT0 σ‖ := by
        rw [fd2_eq_T0]
        calc ‖(-1 : ℂ) - 4 * fkap σ + (fkap σ + 1) * fT0 σ‖
            ≤ ‖(-1 : ℂ) - 4 * fkap σ‖ + ‖(fkap σ + 1) * fT0 σ‖ := norm_add_le _ _
          _ ≤ (‖(-1 : ℂ)‖ + ‖(4 : ℂ) * fkap σ‖) + ‖fkap σ + 1‖ * ‖fT0 σ‖ := by
              rw [norm_mul]; linarith [norm_sub_le (-1 : ℂ) (4 * fkap σ)]
          _ ≤ (1 + 4 * ‖fkap σ‖) + (‖fkap σ‖ + 1) * ‖fT0 σ‖ := by
              have h1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
              have h4 : ‖(4 : ℂ) * fkap σ‖ = 4 * ‖fkap σ‖ := by rw [norm_mul]; norm_num
              have hadd : ‖fkap σ + 1‖ ≤ ‖fkap σ‖ + 1 := by simpa using norm_add_le (fkap σ) 1
              have := mul_le_mul_of_nonneg_right hadd (norm_nonneg (fT0 σ))
              linarith
      have hmul := mul_le_mul_of_nonneg_right hd2_tri (sq_nonneg (Real.sin (fth σ)))
      have hprod : (‖fkap σ‖ * Real.sin (fth σ) + Real.sin (fth σ)) * (‖fT0 σ‖ * Real.sin (fth σ)) ≤
          (871 / 1000 + Real.sin (fth σ)) * (289 / 1000 : ℝ) :=
        mul_le_mul (by linarith) hT0_s (mul_nonneg (norm_nonneg _) hsin_pos.le) (by linarith)
      have hrew : (1 + 4 * ‖fkap σ‖ + (‖fkap σ‖ + 1) * ‖fT0 σ‖) * (Real.sin (fth σ)) ^ 2 =
          (Real.sin (fth σ)) ^ 2 + 4 * (‖fkap σ‖ * Real.sin (fth σ)) * Real.sin (fth σ) +
          (‖fkap σ‖ * Real.sin (fth σ) + Real.sin (fth σ)) * (‖fT0 σ‖ * Real.sin (fth σ)) := by ring
      rw [hrew] at hmul
      nlinarith only [hmul, hkap_s, hprod, hsin_pos]
    have hd3_s2 : ‖fd3 σ‖ / ‖fkap σ‖ * (Real.sin (fth σ)) ^ 2 ≤
        2 * (Real.sin (fth σ)) ^ 2 + 2 * (871 / 1000 : ℝ) * Real.sin (fth σ) + 253 / 1000 := by
      have hdiv : ‖fd3 σ‖ / ‖fkap σ‖ = ‖fd3 σ / fkap σ‖ := (norm_div _ _).symm
      rw [hdiv, fd3_div_fkap_eq]
      have htri : ‖(-2 : ℂ) - 2 * fkap σ +
            ((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw σ)‖
              ≤
          2 + 2 * ‖fkap σ‖ +
            ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
              σ)‖ := by
        calc _ ≤ ‖(-2 : ℂ) - 2 * fkap σ‖ +
              ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
                σ)‖ := norm_add_le _ _
          _ ≤ (‖(-2 : ℂ)‖ + ‖(2 : ℂ) * fkap σ‖) +
              ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
                σ)‖ := by
              linarith [norm_sub_le (-2 : ℂ) (2 * fkap σ)]
          _ = 2 + 2 * ‖fkap σ‖ +
              ‖((fs σ : ℂ) * fY σ) / (8 * Complex.I * (fsu σ : ℂ) ^ 2 * (fdc σ : ℂ) * fzcInv σ * fw
                σ)‖ := by
              rw [norm_mul]; norm_num
      have hmul := mul_le_mul_of_nonneg_right htri (sq_nonneg (Real.sin (fth σ)))
      nlinarith only [hmul, hkap_s, hd3t_s2, hsin_pos]
    unfold fQ; simp only [show σ < 0 by linarith, ↓reduceIte]
    have hgoal_s2 : ((4 / 3 : ℝ) * ‖fd2 σ‖ + ‖fd3 σ‖ / ‖fkap σ‖ + 4 / 3) * (Real.sin (fth σ)) ^ 2 ≤
        62 / 100 + (360 / 100 : ℝ) * Real.sin (fth σ) := by
      have hsum : ((4 / 3 : ℝ) * ‖fd2 σ‖ + ‖fd3 σ‖ / ‖fkap σ‖ + 4 / 3) * (Real.sin (fth σ)) ^ 2 =
          (4 / 3 : ℝ) * (‖fd2 σ‖ * (Real.sin (fth σ)) ^ 2) +
          ‖fd3 σ‖ / ‖fkap σ‖ * (Real.sin (fth σ)) ^ 2 + (4 / 3 : ℝ) * (Real.sin (fth σ)) ^ 2 := by
            ring
      rw [hsum]
      nlinarith only [hd2_s2, hd3_s2, hsin_pos, hsin_ub]
    have hs2_pos : 0 < (Real.sin (fth σ)) ^ 2 := sq_pos_of_pos hsin_pos
    have hRHS : (62 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (360 / 100 : ℝ) / Real.sin (fth σ) =
        (62 / 100 + (360 / 100 : ℝ) * Real.sin (fth σ)) / (Real.sin (fth σ)) ^ 2 := by
      field_simp [hsin_pos.ne']
    rw [hRHS, le_div_iff₀ hs2_pos]
    exact hgoal_s2
  exact ⟨hfA, hfQ⟩

private theorem regimeL_tail_real_gap {σ : ℝ} (hσ : σ ≤ -10) :
    fKA σ ≤ (35 / 100 : ℝ) * Real.sin (fth σ) ∧
    fKB σ ≤ 31 / 100 ∧
    (535 / 1000 : ℝ) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ ∧
    1 - fR σ / fr1 σ ≤ (605 / 1000 : ℝ) * Real.sin (fth σ) := by
  set a := -σ
  have ha : 10 ≤ a := by dsimp only [a]; linarith
  have ht : 101 ≤ ftau σ := by unfold ftau; nlinarith
  have htp : 0 < ftau σ := by linarith
  have hst : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htp
  have ha_lt_st : a < Real.sqrt (ftau σ) := by
    have : a ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by
      rw [Real.sq_sqrt htp.le]; unfold ftau; dsimp only [a]; nlinarith
    nlinarith only [this, hst, ha]
  have ha_lb : (995 / 1000 : ℝ) * Real.sqrt (ftau σ) ≤ a := by
    have : ((995 / 1000 : ℝ) * Real.sqrt (ftau σ)) ^ 2 ≤ a ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; unfold ftau; dsimp only [a]; nlinarith only [ht, hσ]
    nlinarith only [this, hst, ha]
  have hdr_lt_st : fdr σ < Real.sqrt (ftau σ) := fdr_lt_sqrt_tau σ
  have hdr_gt_a : a < fdr σ := by
    have h := fdr_gt_abs σ; rw [abs_of_neg (by linarith)] at h; exact h
  set V := fsu a
  have hV_pos : 0 < V := fsu_pos a
  have hsu_eq : fsu σ = V⁻¹ := by
    have h1 : fsu (-a) = (fsu a)⁻¹ := fsu_neg a
    have h2 : -a = σ := by dsimp only [a]; ring
    rwa [h2] at h1
  have hV_lb : (19999 / 10000 : ℝ) * ftau σ * Real.sqrt (ftau σ) ≤ V := by
    have h1 := fsu_ge_19999_of_ge_ten ha
    have hta : ftau a = ftau σ := by dsimp only [a]; exact ftau_neg σ
    rwa [hta] at h1
  have hdc2_lb : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc2_ub : (fdc σ) ^ 2 ≤ 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
  have hdc_lb : (1732 / 1000 : ℝ) * Real.sqrt (ftau σ) ≤ fdc σ := by
    have hsq : ((1732 / 1000 : ℝ) * Real.sqrt (ftau σ)) ^ 2 ≤ (fdc σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; nlinarith only [hdc2_lb, ht]
    nlinarith only [hsq, fdc_pos σ, hst]
  have hdc_ub : fdc σ ≤ (1745 / 1000 : ℝ) * Real.sqrt (ftau σ) := by
    have hsq : (fdc σ) ^ 2 ≤ ((1745 / 1000 : ℝ) * Real.sqrt (ftau σ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htp.le]; nlinarith only [hdc2_ub, ht]
    nlinarith only [hsq, fdc_pos σ, hst]
  have hR_inv_ge : 1 ≤ (fR σ)⁻¹ := by
    have hsq : 1 ^ 2 ≤ ((fR σ)⁻¹) ^ 2 := by
      rw [fR_inv_sq, hsu_eq]
      have hge1 : 1 ≤ 1 - V⁻¹ * σ := by
        have : V⁻¹ * σ = -(V⁻¹ * a) := by dsimp only [a]; ring
        rw [this]; nlinarith only [inv_pos.mpr hV_pos, ha]
      nlinarith only [hge1, sq_nonneg (V⁻¹ * fdc σ)]
    nlinarith only [hsq, inv_pos.mpr (fR_pos σ)]
  have hR_le_one : fR σ ≤ 1 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1) hR_inv_ge
    rwa [inv_inv, inv_one] at h1
  have hY2_ub : (fsu σ + σ) ^ 2 + (fdc σ) ^ 2 ≤ 4 * ftau σ + 3 := by
    rw [hsu_eq]
    have ha2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hV_gt1 : 1 ≤ V := by
      have hst1 : 1 ≤ Real.sqrt (ftau σ) := by
        have : (1 : ℝ) ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
        nlinarith only [this, hst]
      nlinarith only [hV_lb, ht, hst1]
    have hVinv1 : V⁻¹ ≤ 1 := by rw [inv_le_one₀ hV_pos]; exact hV_gt1
    have hsq_le : (V⁻¹ + σ) ^ 2 ≤ σ ^ 2 := by
      have h2 : (V⁻¹ + σ) ^ 2 - σ ^ 2 = V⁻¹ * (V⁻¹ - 2 * a) := by dsimp only [a]; ring
      nlinarith only [h2, hVinv1, ha, inv_pos.mpr hV_pos]
    linarith
  have hr2_lb : (99 / 100 : ℝ) ≤ 1 + fsu σ * (σ - fdr σ) := by
    rw [hsu_eq]
    have h1 : (a + fdr σ) / V ≤ 1 / 100 := by
      rw [div_le_iff₀ hV_pos]
      have h2 : 2 * Real.sqrt (ftau σ) ≤ (1 / 100 : ℝ) * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt
        (ftau σ)) := by
        nlinarith only [ht, hst]
      linarith
    have hrew : 1 + V⁻¹ * (σ - fdr σ) = 1 - (a + fdr σ) / V := by
      dsimp only [a]; field_simp [hV_pos.ne']; ring
    linarith
  have hKB_nn : 0 ≤ fKB σ := by
    unfold fKB; have := fym_pos σ; have := fu_pos σ; have := fg_zc_norm_pos σ; positivity
  have hKB_sq_ub : (fKB σ) ^ 2 ≤ 9 / 100 := by
    rw [fKB_sq_eq, div_le_iff₀ (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (fdc_pos σ)))
      (fr2_inv_pos σ))]
    have hnum : fR σ * ((fsu σ + σ) ^ 2 + (fdc σ) ^ 2) ≤ 4 * ftau σ + 3 :=
      le_trans (mul_le_of_le_one_left (by positivity) hR_le_one) hY2_ub
    nlinarith only [hnum, hdc2_lb, hr2_lb, ht]
  have hKB_ub : fKB σ ≤ 31 / 100 := by
    have : (fKB σ) ^ 2 ≤ (31 / 100 : ℝ) ^ 2 := by linarith
    nlinarith only [this, hKB_nn]
  have hKA_ub : fKA σ ≤ (35 / 100 : ℝ) * Real.sin (fth σ) := by
    rw [← div_le_iff₀ (sin_fth_pos σ), fKA_div_sin_eq]
    have hnn : 0 ≤ fKB σ * Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / fdc σ := by
      have := fdc_pos σ; positivity
    have hsq : (fKB σ * Real.sqrt ((2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2) / fdc σ) ^ 2 ≤ (35 / 100 : ℝ)
      ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (sq_pos_of_pos (fdc_pos σ))]
      have h2sd : (2 * σ + fdr σ) ^ 2 ≤ ftau σ := by
        have h1 : 2 * σ + fdr σ = fdr σ - 2 * a := by dsimp only [a]; ring
        have h2 : -a < fdr σ - 2 * a := by linarith
        have h3 : fdr σ - 2 * a < 0 := by linarith
        have h4 : (fdr σ - 2 * a) ^ 2 ≤ a ^ 2 := by nlinarith only [h2, h3]
        have ha2 : a ^ 2 = ftau σ - 1 := by unfold ftau; dsimp only [a]; ring
        linarith
      have hnum : (2 * σ + fdr σ) ^ 2 + (fdc σ) ^ 2 ≤ (4 / 3 : ℝ) * (fdc σ) ^ 2 := by linarith
      have hmul := mul_le_mul hKB_sq_ub hnum (by positivity) (by norm_num)
      linarith [show (9 / 100 : ℝ) * (4 / 3 : ℝ) ≤ (35 / 100 : ℝ) ^ 2 by norm_num, sq_pos_of_pos
        (fdc_pos σ)]
    nlinarith only [hsq, hnn]
  -- Gap bounds: (1 - R/r1)/sin θ = ((R⁻¹)² - (r1⁻¹)²) * V / (dc * (R⁻¹ + r1⁻¹))
  have hgap_id : (1 - fR σ / fr1 σ) / Real.sin (fth σ) =
      (((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * V) / (fdc σ * ((fR σ)⁻¹ + (fr1 σ)⁻¹)) := by
    rw [sin_fth, hsu_eq]
    have hden : (fR σ)⁻¹ + (fr1 σ)⁻¹ ≠ 0 := (add_pos (inv_pos.mpr (fR_pos σ)) (inv_pos.mpr (fr1_pos
      σ))).ne'
    have hden2 : fr1 σ + fR σ ≠ 0 := (add_pos (fr1_pos σ) (fR_pos σ)).ne'
    have hdiff : (fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2 = ((fR σ)⁻¹ - (fr1 σ)⁻¹) * ((fR σ)⁻¹ + (fr1 σ)⁻¹) :=
      by
      ring
    rw [hdiff]
    field_simp [(fR_pos σ).ne', (fr1_pos σ).ne', (fdc_pos σ).ne', hV_pos.ne', hden, hden2]
  have hdiff_V : ((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * V =
      2 * (2 * a - fdr σ) + (2 * a * fdr σ + 2 * ftau σ + 4) / V := by
    rw [fR_inv_sq, show (fr1 σ)⁻¹ = 1 + fsu σ * (σ + fdr σ) by unfold fr1; exact inv_inv _, hsu_eq]
    have hdc2 := fdc_sq σ; have hdr2 := fdr_sq σ
    have h1 : (1 - V⁻¹ * σ) ^ 2 + (V⁻¹ * fdc σ) ^ 2 - (1 + V⁻¹ * (σ + fdr σ)) ^ 2 =
        V⁻¹ * (2 * (2 * a - fdr σ)) + (V⁻¹) ^ 2 * (2 * a * fdr σ + (fdc σ) ^ 2 - (fdr σ) ^ 2) := by
      dsimp only [a]; ring
    rw [h1, hdc2, hdr2]; field_simp [hV_pos.ne']; ring
  have hdr_sub_ub : fdr σ - a ≤ 1 / 100 := by
    have h1 := fdr_lt_S2 (by linarith : σ ≠ 0)
    rw [abs_of_neg (by linarith)] at h1
    have h2 : 3 / (8 * ftau σ * a) ≤ 1 / 100 := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) htp) (by linarith))]; nlinarith only [ht, ha]
    linarith
  have hR_inv_ub : (fR σ)⁻¹ ≤ 1015 / 1000 := by
    have hsq : ((fR σ)⁻¹) ^ 2 ≤ (1015 / 1000 : ℝ) ^ 2 := by
      rw [fR_inv_sq, hsu_eq]
      have haV : a / V ≤ 1 / 100 := by
        rw [div_le_iff₀ hV_pos]
        have : 100 * Real.sqrt (ftau σ) ≤ V := by nlinarith only [hV_lb, ht, hst]
        linarith
      have hdcV : fdc σ / V ≤ 2 / 100 := by
        rw [div_le_iff₀ hV_pos]
        have : 100 * Real.sqrt (ftau σ) ≤ V := by nlinarith only [hV_lb, ht, hst]
        linarith
      have h1 : 1 - V⁻¹ * σ = 1 + a / V := by dsimp only [a]; rw [div_eq_mul_inv]; ring
      have h2 : V⁻¹ * fdc σ = fdc σ / V := by rw [div_eq_mul_inv, mul_comm]
      rw [h1, h2]
      have hpos1 : 0 ≤ a / V := div_nonneg (by linarith) hV_pos.le
      have hpos2 : 0 ≤ fdc σ / V := div_nonneg (fdc_pos σ).le hV_pos.le
      nlinarith only [haV, hdcV, hpos1, hpos2]
    nlinarith only [hsq, inv_pos.mpr (fR_pos σ)]
  have hr1_inv_bounds : 1 ≤ (fr1 σ)⁻¹ ∧ (fr1 σ)⁻¹ ≤ 1001 / 1000 := by
    rw [show (fr1 σ)⁻¹ = 1 + fsu σ * (σ + fdr σ) by unfold fr1; exact inv_inv _, hsu_eq]
    have hpos : 0 ≤ V⁻¹ * (σ + fdr σ) := by
      refine mul_nonneg (inv_nonneg.mpr hV_pos.le) ?_
      dsimp only [a] at hdr_gt_a
      linarith
    have hub : V⁻¹ * (σ + fdr σ) ≤ 1 / 1000 := by
      have h1 : (fdr σ - a) / V ≤ 1 / 1000 := by
        rw [div_le_iff₀ hV_pos]
        have hV100 : 100 ≤ V := by
          have hst10 : 10 ≤ Real.sqrt (ftau σ) := by
            have : (10 : ℝ) ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
            nlinarith only [this, hst]
          have := mul_le_mul ht hst10 (by norm_num) htp.le
          nlinarith only [hV_lb, this]
        linarith
      have hrew : V⁻¹ * (σ + fdr σ) = (fdr σ - a) / V := by
        dsimp only [a]; rw [div_eq_mul_inv, mul_comm]; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  have hnum_lo : (198 / 100 : ℝ) * Real.sqrt (ftau σ) ≤ ((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * V := by
    rw [hdiff_V]
    have h2nd : 0 ≤ (2 * a * fdr σ + 2 * ftau σ + 4) / V := by have := fdr_pos σ; positivity
    have h1 : (99 / 100 : ℝ) * Real.sqrt (ftau σ) ≤ 2 * a - fdr σ := by
      have hst10 : 10 ≤ Real.sqrt (ftau σ) := by
        have : (10 : ℝ) ^ 2 ≤ (Real.sqrt (ftau σ)) ^ 2 := by rw [Real.sq_sqrt htp.le]; linarith
        nlinarith only [this, hst]
      linarith
    linarith
  have hnum_hi : ((fR σ)⁻¹ ^ 2 - (fr1 σ)⁻¹ ^ 2) * V ≤ (203 / 100 : ℝ) * Real.sqrt (ftau σ) := by
    rw [hdiff_V]
    have h1 : 2 * a - fdr σ ≤ Real.sqrt (ftau σ) := by linarith
    have h2 : (2 * a * fdr σ + 2 * ftau σ + 4) / V ≤ (3 / 100 : ℝ) * Real.sqrt (ftau σ) := by
      rw [div_le_iff₀ hV_pos]
      have hadr : a * fdr σ ≤ ftau σ := by
        have hmul := mul_le_mul ha_lt_st.le hdr_lt_st.le (fdr_pos σ).le hst.le
        have hst2 := Real.mul_self_sqrt htp.le; linarith
      have hnum : 2 * a * fdr σ + 2 * ftau σ + 4 ≤ 5 * ftau σ := by linarith
      have hRHS : (3 / 100 : ℝ) * Real.sqrt (ftau σ) * ((19999 / 10000 : ℝ) * ftau σ * Real.sqrt
        (ftau σ)) =
          (59997 / 1000000 : ℝ) * (ftau σ) ^ 2 := by
        have := Real.mul_self_sqrt htp.le
        linear_combination (59997 / 1000000 : ℝ) * ftau σ * this
      have hmulV := mul_le_mul_of_nonneg_left hV_lb (by positivity : (0 : ℝ) ≤ (3 / 100 : ℝ) *
        Real.sqrt (ftau σ))
      nlinarith only [hnum, hRHS, hmulV, ht]
    linarith
  have hgap_lo : (535 / 1000 : ℝ) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ := by
    rw [← le_div_iff₀ (sin_fth_pos σ), hgap_id, le_div_iff₀ (mul_pos (fdc_pos σ) (add_pos
      (inv_pos.mpr (fR_pos σ)) (inv_pos.mpr (fr1_pos σ))))]
    have hden_ub : fdc σ * ((fR σ)⁻¹ + (fr1 σ)⁻¹) ≤ (1745 / 1000 : ℝ) * Real.sqrt (ftau σ) * (2016 /
      1000 : ℝ) :=
      mul_le_mul hdc_ub (by linarith) (add_nonneg (inv_nonneg.mpr (fR_pos σ).le) (inv_nonneg.mpr
        (fr1_pos σ).le)) (by positivity)
    have hconst : (535 / 1000 : ℝ) * ((1745 / 1000 : ℝ) * (2016 / 1000 : ℝ)) ≤ 198 / 100 := by
      norm_num
    nlinarith only [hden_ub, hnum_lo, hconst, hst]
  have hgap_hi : 1 - fR σ / fr1 σ ≤ (605 / 1000 : ℝ) * Real.sin (fth σ) := by
    rw [← div_le_iff₀ (sin_fth_pos σ), hgap_id, div_le_iff₀ (mul_pos (fdc_pos σ) (add_pos
      (inv_pos.mpr (fR_pos σ)) (inv_pos.mpr (fr1_pos σ))))]
    have hden_lb : (1732 / 1000 : ℝ) * Real.sqrt (ftau σ) * 2 ≤ fdc σ * ((fR σ)⁻¹ + (fr1 σ)⁻¹) :=
      mul_le_mul hdc_lb (by linarith) (by norm_num) (fdc_pos σ).le
    have hconst : (203 / 100 : ℝ) ≤ (605 / 1000 : ℝ) * ((1732 / 1000 : ℝ) * 2) := by norm_num
    nlinarith only [hden_lb, hnum_hi, hconst, hst]
  exact ⟨hKA_ub, hKB_ub, hgap_lo, hgap_hi⟩

/-- Complete analytic Regime L tail envelope for ALL `σ ≤ -10`. -/
theorem regimeL_tail_bounds {σ : ℝ} (hσ : σ ≤ -10) :
    fA σ ≤ 215 / 100 ∧
    fQ σ ≤ (62 / 100 : ℝ) / (Real.sin (fth σ)) ^ 2 + (360 / 100 : ℝ) / Real.sin (fth σ) ∧
    fKA σ ≤ (35 / 100 : ℝ) * Real.sin (fth σ) ∧
    fKB σ ≤ 31 / 100 ∧
    (535 / 1000 : ℝ) * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ ∧
    1 - fR σ / fr1 σ ≤ (605 / 1000 : ℝ) * Real.sin (fth σ) := by
  have h1 := regimeL_tail_AQ hσ
  have h2 := regimeL_tail_real_gap hσ
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

end RealRooted.BigDescents132.Lee
