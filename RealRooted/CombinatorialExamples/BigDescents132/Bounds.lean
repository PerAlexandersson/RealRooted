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

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import RealRooted.CombinatorialExamples.BigDescents132.Cauchy
public import RealRooted.CombinatorialExamples.BigDescents132.Boxes

/-!
# Bounds for big-descents polynomials

Amplitude comparison and simple negative roots for indices at least sixty.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology MeasureTheory Set

/-! ### 1. Complex-Cut Remainder (`icpx_rem_bound`) -/

/-- Exact 3-line square-root error lemma: `Re w ≥ 0 → ‖w - 1‖ ≤ (1/2)‖w² - 1‖ + (1/2)‖w² - 1‖²`. -/
theorem sqrt_sub_one_bound {w : ℂ} (hw : 0 ≤ w.re) :
    ‖w - 1‖ ≤ (1 / 2 : ℝ) * ‖w ^ 2 - 1‖ + (1 / 2 : ℝ) * ‖w ^ 2 - 1‖ ^ 2 := by
  have h1 : 1 ≤ ‖w + 1‖ := by
    have hre : 1 ≤ (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    exact le_trans hre (Complex.re_le_norm (w + 1))
  have hw1_ne : w + 1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
  have hid : w - 1 = (w ^ 2 - 1) / 2 - (w ^ 2 - 1) ^ 2 / (2 * (w + 1) ^ 2) := by
    field_simp [hw1_ne]; ring
  rw [hid]
  calc ‖(w ^ 2 - 1) / 2 - (w ^ 2 - 1) ^ 2 / (2 * (w + 1) ^ 2)‖
      ≤ ‖(w ^ 2 - 1) / 2‖ + ‖(w ^ 2 - 1) ^ 2 / (2 * (w + 1) ^ 2)‖ := norm_sub_le _ _
    _ = ‖w ^ 2 - 1‖ / 2 + ‖w ^ 2 - 1‖ ^ 2 / (2 * ‖w + 1‖ ^ 2) := by
        rw [norm_div, norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat]
    _ ≤ (1 / 2 : ℝ) * ‖w ^ 2 - 1‖ + (1 / 2 : ℝ) * ‖w ^ 2 - 1‖ ^ 2 := by
        have hsq : 1 ≤ ‖w + 1‖ ^ 2 := by nlinarith only [h1]
        have hle : ‖w ^ 2 - 1‖ ^ 2 / (2 * ‖w + 1‖ ^ 2) ≤ ‖w ^ 2 - 1‖ ^ 2 / 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
        linarith

/-- Ray ratio `W(x) = g(z_c(1+x)) / g(z_c)` lies in the closed right half-plane for all `x ≥ 0`. -/
theorem fg_ray_ratio_re_nonneg (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (fg σ (fzc σ * (1 + (x : ℂ))) / fg σ (fzc σ)).re := by
  have hmem : ∀ {z : ℂ}, -(Real.pi / 2) < z.arg ∧ z.arg < 0 → 0 < z.re ∧ z.im < 0 := by
    intro z ha
    have hne : z ≠ 0 := by intro h0; rw [h0, Complex.arg_zero] at ha; exact lt_irrefl 0 ha.2
    have hcos : 0 < Real.cos z.arg := Real.cos_pos_of_mem_Ioo ⟨ha.1, by linarith [Real.pi_pos,
      ha.2]⟩
    have hsin : Real.sin z.arg < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha.2 (by linarith
      [Real.pi_pos, ha.1])
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
    have hre : 0 < z.re := by
      rw [Complex.cos_arg hne] at hcos
      exact (div_pos_iff_of_pos_right hn).mp hcos
    have him : z.im < 0 := by
      rw [Complex.sin_arg z] at hsin
      by_contra h; push Not at h
      exact not_lt_of_ge (div_nonneg h hn.le) hsin
    exact ⟨hre, him⟩
  set z1 : ℂ := fg σ (fzc σ * (1 + (x : ℂ)))
  set z0 : ℂ := fg σ (fzc σ)
  have h1 : 0 < z1.re ∧ z1.im < 0 := hmem (arg_fg_ray_mem σ hx)
  have h2 : 0 < z0.re ∧ z0.im < 0 := hmem (by
    have h := arg_fg_ray_mem σ le_rfl
    rwa [Complex.ofReal_zero, add_zero, mul_one] at h)
  rw [Complex.div_re, ← add_div]
  have hnsq : 0 < Complex.normSq z0 := Complex.normSq_pos.mpr (fg_zc_ne_zero σ)
  have hnum : 0 < z1.re * z0.re + z1.im * z0.im := by nlinarith only [h1.1, h1.2, h2.1, h2.2]
  exact (div_pos hnum hnsq).le

/-- Exact squared ray ratio identity `W(x)² = (1+l0 x)(1+l1 x)(1+l2 x) / ((1+x)²(1+κ x)²)`. -/
theorem fg_ray_ratio_sq (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (fg σ (fzc σ * (1 + (x : ℂ))) / fg σ (fzc σ)) ^ 2 =
      (1 + fl0 σ * (x : ℂ)) * (1 + fl1 σ * (x : ℂ)) * (1 + fl2 σ * (x : ℂ)) /
        ((1 + (x : ℂ)) ^ 2 * (1 + fkap σ * (x : ℂ)) ^ 2) := by
  have h1x_ne : (1 + (x : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hsz_ne : 1 - (fs σ : ℂ) * fzc σ ≠ 0 := by
    rw [one_sub_fs_fzc_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne')
      (fzc_ne_zero σ))
      (fY_ne_zero σ))
  have h1kx : 1 + fkap σ * (x : ℂ) = (1 - (fs σ : ℂ) * (fzc σ * (1 + (x : ℂ)))) / (1 - (fs σ : ℂ) *
    fzc σ) := by
    unfold fkap; field_simp [hsz_ne]; ring
  have hszx_ne : 1 - (fs σ : ℂ) * (fzc σ * (1 + (x : ℂ))) ≠ 0 := by
    intro h0
    have hre_im := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.zero_im,
      zero_mul, add_zero, mul_zero, zero_sub] at hre_im
    have hpos : 0 < fs σ * ((fzc σ).im * (1 + x)) :=
      mul_pos (fs_pos σ) (mul_pos (fzc_im_pos σ) (by linarith))
    linarith
  have hfac : ∀ {c : ℂ} (hc : c ≠ 0) (hcz : c ≠ fzc σ),
      (1 - fzc σ * (1 + (x : ℂ)) / c) / (1 - fzc σ / c) = 1 + (-fzc σ / (c - fzc σ)) * (x : ℂ) := by
    intro c hc hcz
    have hsub : c - fzc σ ≠ 0 := sub_ne_zero.mpr hcz
    have h1z : 1 - fzc σ / c ≠ 0 := by
      intro h0; apply hcz
      have : fzc σ / c = 1 := by linear_combination -h0
      rw [div_eq_one_iff_eq hc] at this; exact this.symm
    field_simp [hc, hsub, h1z]; ring
  have hc_ne : starRingEnd ℂ (fzc σ) ≠ fzc σ := by
    intro h; have := congrArg Complex.im h; rw [Complex.conj_im] at this; linarith [fzc_im_pos σ]
  have hr1_ne : (fr1 σ : ℂ) ≠ fzc σ := by
    intro h; have := congrArg Complex.im h; rw [Complex.ofReal_im] at this; linarith [fzc_im_pos σ]
  have hr2_ne : (fr2 σ : ℂ) ≠ fzc σ := by
    intro h; have := congrArg Complex.im h; rw [Complex.ofReal_im] at this; linarith [fzc_im_pos σ]
  have hsq_fg : ∀ z : ℂ, (fg σ z) ^ 2 =
      ((1 - z / starRingEnd ℂ (fzc σ)) * (1 - z / (fr1 σ : ℂ)) * (1 - z / (fr2 σ : ℂ))) /
        ((2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z)) ^ 2) := by
    intro z; unfold fg
    rw [div_pow, mul_pow, mul_pow, cpow_half_sq, cpow_half_sq, cpow_half_sq]
  rw [div_pow, hsq_fg (fzc σ * (1 + (x : ℂ))), hsq_fg (fzc σ)]
  have hnum_eq :
      ((1 - fzc σ * (1 + (x : ℂ)) / starRingEnd ℂ (fzc σ)) *
       (1 - fzc σ * (1 + (x : ℂ)) / (fr1 σ : ℂ)) *
       (1 - fzc σ * (1 + (x : ℂ)) / (fr2 σ : ℂ))) /
      ((1 - fzc σ / starRingEnd ℂ (fzc σ)) *
       (1 - fzc σ / (fr1 σ : ℂ)) *
       (1 - fzc σ / (fr2 σ : ℂ))) =
      (1 + fl0 σ * (x : ℂ)) * (1 + fl1 σ * (x : ℂ)) * (1 + fl2 σ * (x : ℂ)) := by
    unfold fl0 fl1 fl2
    rw [← hfac (by simp [fzc_ne_zero σ]) hc_ne,
        ← hfac (Complex.ofReal_ne_zero.mpr (fr1_pos σ).ne') hr1_ne,
        ← hfac (Complex.ofReal_ne_zero.mpr (fr2_pos σ).ne') hr2_ne,
        mul_div_mul_comm, mul_div_mul_comm]
  have hden_eq :
      ((2 * (fu σ : ℂ) * (fzc σ * (1 + (x : ℂ))) * (1 - (fs σ : ℂ) * (fzc σ * (1 + (x : ℂ))))) ^ 2)
        /
      ((2 * (fu σ : ℂ) * fzc σ * (1 - (fs σ : ℂ) * fzc σ)) ^ 2) =
      (1 + (x : ℂ)) ^ 2 * (1 + fkap σ * (x : ℂ)) ^ 2 := by
    rw [h1kx]
    have hfu_ne : (fu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'
    field_simp [hfu_ne, fzc_ne_zero σ, hsz_ne]
  have h1z0 : 1 - fzc σ / starRingEnd ℂ (fzc σ) ≠ 0 := by
    intro h0; apply hc_ne; have h1 : fzc σ / starRingEnd ℂ (fzc σ) = 1 := by linear_combination -h0
    exact ((div_eq_one_iff_eq (by simp [fzc_ne_zero σ])).mp h1).symm
  have h1z1 : 1 - fzc σ / (fr1 σ : ℂ) ≠ 0 := by
    intro h0; apply hr1_ne; have h1 : fzc σ / (fr1 σ : ℂ) = 1 := by linear_combination -h0
    exact ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (fr1_pos σ).ne')).mp h1).symm
  have h1z2 : 1 - fzc σ / (fr2 σ : ℂ) ≠ 0 := by
    intro h0; apply hr2_ne; have h1 : fzc σ / (fr2 σ : ℂ) = 1 := by linear_combination -h0
    exact ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (fr2_pos σ).ne')).mp h1).symm
  have hden0 : 2 * (fu σ : ℂ) * fzc σ * (1 - (fs σ : ℂ) * fzc σ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'))
      (fzc_ne_zero σ)) hsz_ne
  have hdenx : 2 * (fu σ : ℂ) * (fzc σ * (1 + (x : ℂ))) * (1 - (fs σ : ℂ) * (fzc σ * (1 + (x : ℂ))))
    ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne'))
      (mul_ne_zero (fzc_ne_zero σ) h1x_ne)) hszx_ne
  rw [← hnum_eq, ← hden_eq]
  have hprod_ne : (1 - fzc σ / starRingEnd ℂ (fzc σ)) * (1 - fzc σ / (fr1 σ : ℂ)) * (1 - fzc σ /
    (fr2 σ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1z0 h1z1) h1z2
  field_simp [hprod_ne, hden0, hdenx]

/-- Purely algebraic ray remainder bound `‖W(x)² - 1‖ ≤ (fA σ * x + fQ σ * x²) / (1 + x)²`. -/
theorem fg_ray_ratio_sq_sub_one_bound (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(fg σ (fzc σ * (1 + (x : ℂ))) / fg σ (fzc σ)) ^ 2 - 1‖ ≤
      (fA σ * x + fQ σ * x ^ 2) / (1 + x) ^ 2 := by
  rw [fg_ray_ratio_sq σ hx]
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_norm : ‖(1 + (x : ℂ))‖ = 1 + x := by
    rw [show (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h1x_pos]
  have hkap_pos : 0 < ‖fkap σ‖ := by
    rw [fkap_norm_eq_tau]; exact div_pos (mul_pos (mul_pos (by norm_num) (ftau_pos σ))
      (Real.sqrt_pos.mpr (ftau_pos σ))) (fY_norm_pos σ)
  set t : ℝ := ‖fkap σ‖ * x
  have ht_nn : 0 ≤ t := mul_nonneg hkap_pos.le hx
  have h1kx_sq : ‖1 + fkap σ * (x : ℂ)‖ ^ 2 = 1 + 2 * (fkap σ).re * x + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.one_im, Complex.mul_im, mul_zero, sub_zero, zero_add]
    have hkn : (fkap σ).re ^ 2 + (fkap σ).im ^ 2 = ‖fkap σ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    dsimp only [t]; linear_combination x ^ 2 * hkn
  have h1kx_ne : 1 + fkap σ * (x : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at h1kx_sq
    have hw := fkap_wedge σ
    have : 0 < 1 - t + t ^ 2 := by nlinarith only [sq_nonneg (t - 1 / 2)]
    have h2 : 1 - t + t ^ 2 ≤ 1 + 2 * (fkap σ).re * x + t ^ 2 := by
      dsimp only [t]; nlinarith only [hw, hx]
    linarith
  have h1x_ne : (1 + (x : ℂ)) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1x_norm; linarith
  have hnum : (1 + fl0 σ * (x : ℂ)) * (1 + fl1 σ * (x : ℂ)) * (1 + fl2 σ * (x : ℂ)) -
      (1 + (x : ℂ)) ^ 2 * (1 + fkap σ * (x : ℂ)) ^ 2 =
      fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2 + fd3 σ * (x : ℂ) ^ 3 - (fkap σ) ^ 2 * (x : ℂ) ^ 4 := by
    unfold fd1 fd2 fd3; ring
  have hsub : (1 + fl0 σ * (x : ℂ)) * (1 + fl1 σ * (x : ℂ)) * (1 + fl2 σ * (x : ℂ)) /
      ((1 + (x : ℂ)) ^ 2 * (1 + fkap σ * (x : ℂ)) ^ 2) - 1 =
      (fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2 + fd3 σ * (x : ℂ) ^ 3 - (fkap σ) ^ 2 * (x : ℂ) ^ 4) /
        ((1 + (x : ℂ)) ^ 2 * (1 + fkap σ * (x : ℂ)) ^ 2) := by
    rw [div_sub_one (mul_ne_zero (pow_ne_zero 2 h1x_ne) (pow_ne_zero 2 h1kx_ne)), hnum]
  rw [hsub, norm_div, norm_mul, norm_pow, norm_pow, h1x_norm]
  have htri : ‖fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2 + fd3 σ * (x : ℂ) ^ 3 - (fkap σ) ^ 2 * (x : ℂ)
    ^ 4‖ ≤
      ‖fd1 σ‖ * x + ‖fd2 σ‖ * x ^ 2 + ‖fd3 σ‖ * x ^ 3 + ‖fkap σ‖ ^ 2 * x ^ 4 := by
    have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    calc ‖fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2 + fd3 σ * (x : ℂ) ^ 3 - (fkap σ) ^ 2 * (x : ℂ) ^ 4‖
        ≤ ‖fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2 + fd3 σ * (x : ℂ) ^ 3‖ + ‖(fkap σ) ^ 2 * (x : ℂ) ^
          4‖ := norm_sub_le _ _
      _ ≤ ‖fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2‖ + ‖fd3 σ * (x : ℂ) ^ 3‖ + ‖(fkap σ) ^ 2 * (x : ℂ)
        ^ 4‖ := by
          linarith [norm_add_le (fd1 σ * (x : ℂ) + fd2 σ * (x : ℂ) ^ 2) (fd3 σ * (x : ℂ) ^ 3)]
      _ ≤ ‖fd1 σ * (x : ℂ)‖ + ‖fd2 σ * (x : ℂ) ^ 2‖ + ‖fd3 σ * (x : ℂ) ^ 3‖ + ‖(fkap σ) ^ 2 * (x :
        ℂ) ^ 4‖ := by
          linarith [norm_add_le (fd1 σ * (x : ℂ)) (fd2 σ * (x : ℂ) ^ 2)]
      _ = ‖fd1 σ‖ * x + ‖fd2 σ‖ * x ^ 2 + ‖fd3 σ‖ * x ^ 3 + ‖fkap σ‖ ^ 2 * x ^ 4 := by
          simp only [norm_mul, norm_pow, hxn]
  have hden_pos : 0 < ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1kx_ne)
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos h1x_pos) hden_pos) (sq_pos_of_pos h1x_pos)]
  suffices hcore : ‖fd1 σ‖ * x + ‖fd2 σ‖ * x ^ 2 + ‖fd3 σ‖ * x ^ 3 + ‖fkap σ‖ ^ 2 * x ^ 4 ≤
      (fA σ * x + fQ σ * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 by
    have hmul := mul_le_mul_of_nonneg_right (le_trans htri hcore) (sq_nonneg (1 + x))
    linarith
  by_cases hσ : σ < 0
  · unfold fA fQ; simp only [hσ, ↓reduceIte]
    have hlb : 1 - t + t ^ 2 ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      rw [h1kx_sq]; dsimp only [t]; nlinarith only [fkap_wedge σ, hx]
    have h34 : (3 / 4 : ℝ) ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [hlb, sq_nonneg (t - 1 / 2)]
    have ht1 : t ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by nlinarith only [hlb, sq_nonneg (t - 1)]
    have ht2 : t ^ 2 ≤ (4 / 3 : ℝ) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [hlb, sq_nonneg (t - 2)]
    have hc1 : ‖fd1 σ‖ * x ≤ ((4 / 3 : ℝ) * ‖fd1 σ‖ * x) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [h34, mul_nonneg (norm_nonneg (fd1 σ)) hx]
    have hc2 : ‖fd2 σ‖ * x ^ 2 ≤ ((4 / 3 : ℝ) * ‖fd2 σ‖ * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [h34, mul_nonneg (norm_nonneg (fd2 σ)) (sq_nonneg x)]
    have hc3 : ‖fd3 σ‖ * x ^ 3 ≤ (‖fd3 σ‖ / ‖fkap σ‖ * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      have hrew : ‖fd3 σ‖ * x ^ 3 = (‖fd3 σ‖ / ‖fkap σ‖ * x ^ 2) * t := by
        dsimp only [t]; field_simp [hkap_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ht1 (mul_nonneg (div_nonneg (norm_nonneg _) hkap_pos.le)
        (sq_nonneg x))
    have hc4 : ‖fkap σ‖ ^ 2 * x ^ 4 ≤ ((4 / 3 : ℝ) * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      have hrew : ‖fkap σ‖ ^ 2 * x ^ 4 = x ^ 2 * t ^ 2 := by dsimp only [t]; ring
      rw [hrew]; nlinarith only [ht2, sq_nonneg x]
    linarith
  · unfold fA fQ; simp only [hσ, ↓reduceIte]
    have hσ0 : 0 ≤ σ := le_of_not_gt hσ
    have hlb : 1 + t ^ 2 ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      rw [h1kx_sq]; nlinarith only [fkap_re_pos hσ0, hx]
    have h1 : 1 ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by nlinarith only [hlb, sq_nonneg t]
    have ht1 : 2 * t ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by nlinarith only [hlb, sq_nonneg (t - 1)]
    have ht2 : t ^ 2 ≤ ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by linarith
    have hc1 : ‖fd1 σ‖ * x ≤ (‖fd1 σ‖ * x) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [h1, mul_nonneg (norm_nonneg (fd1 σ)) hx]
    have hc2 : ‖fd2 σ‖ * x ^ 2 ≤ (‖fd2 σ‖ * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      nlinarith only [h1, mul_nonneg (norm_nonneg (fd2 σ)) (sq_nonneg x)]
    have hc3 : ‖fd3 σ‖ * x ^ 3 ≤ (‖fd3 σ‖ / (2 * ‖fkap σ‖) * x ^ 2) * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 :=
      by
      have hrew : ‖fd3 σ‖ * x ^ 3 = (‖fd3 σ‖ / (2 * ‖fkap σ‖) * x ^ 2) * (2 * t) := by
        dsimp only [t]; field_simp [hkap_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ht1 (mul_nonneg (div_nonneg (norm_nonneg _) (by positivity))
        (sq_nonneg x))
    have hc4 : ‖fkap σ‖ ^ 2 * x ^ 4 ≤ x ^ 2 * ‖1 + fkap σ * (x : ℂ)‖ ^ 2 := by
      have hrew : ‖fkap σ‖ ^ 2 * x ^ 4 = x ^ 2 * t ^ 2 := by dsimp only [t]; ring
      rw [hrew]; nlinarith only [ht2, sq_nonneg x]
    linarith

/-- Pointwise complex-cut perturbation bound `‖g(z_c(1+x)) - g(z_c)‖` in terms of `fA, fQ`. -/
theorem fg_ray_sub_bound (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ ≤
      ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
        (fA σ * (x / (1 + x) ^ 2) + fQ σ * (x ^ 2 / (1 + x) ^ 2) +
         (fA σ) ^ 2 * (x ^ 2 / (1 + x) ^ 4) + 2 * fA σ * fQ σ * (x ^ 3 / (1 + x) ^ 4) +
         (fQ σ) ^ 2 * (x ^ 4 / (1 + x) ^ 4))) := by
  set w := fg σ (fzc σ * (1 + (x : ℂ))) / fg σ (fzc σ)
  have hdiff : fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ) = fg σ (fzc σ) * (w - 1) := by
    dsimp only [w]; field_simp [fg_zc_ne_zero σ]
  rw [hdiff, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hw := sqrt_sub_one_bound (fg_ray_ratio_re_nonneg σ hx)
  have hsq := fg_ray_ratio_sq_sub_one_bound σ hx
  set E := (fA σ * x + fQ σ * x ^ 2) / (1 + x) ^ 2
  have hE_nn : 0 ≤ E := le_trans (norm_nonneg _) hsq
  have hsq2 : ‖w ^ 2 - 1‖ ^ 2 ≤ E ^ 2 := by nlinarith only [hsq, norm_nonneg (w ^ 2 - 1), hE_nn]
  have hrew : (1 / 2 : ℝ) * E + (1 / 2 : ℝ) * E ^ 2 =
      (1 / 2 : ℝ) * (fA σ * (x / (1 + x) ^ 2) + fQ σ * (x ^ 2 / (1 + x) ^ 2) +
        (fA σ) ^ 2 * (x ^ 2 / (1 + x) ^ 4) + 2 * fA σ * fQ σ * (x ^ 3 / (1 + x) ^ 4) +
        (fQ σ) ^ 2 * (x ^ 4 / (1 + x) ^ 4)) := by
    have h1x : (1 + x) ≠ 0 := by linarith
    dsimp only [E]; field_simp [h1x]; ring
  linarith

/-- Normalized complex-cut remainder bound `|icpx n σ - mmain n σ| ≤ Amp_n * e_cpx(n, σ)`. -/
theorem icpx_rem_bound {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |icpx n σ - mmain n σ| ≤
      (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((1 / 2 : ℝ) *
          (fA σ * jbeta n 1 2 + fQ σ * jbeta n 2 2 +
           (fA σ) ^ 2 * jbeta n 2 4 + 2 * fA σ * fQ σ * jbeta n 3 4 +
           (fQ σ) ^ 2 * jbeta n 4 4)) := by
  rw [icpx_sub_Mmain (by lia : 1 ≤ n) σ, abs_mul, abs_mul, abs_neg,
    abs_of_pos (div_pos (by norm_num) Real.pi_pos), abs_of_pos (pow_pos (inv_pos.mpr (fR_pos σ)) n)]
  set f : ℝ → ℝ := fun x => (Real.sqrt x / (1 + x) ^ (n + 1)) *
    ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re
  set g : ℝ → ℝ := fun x => ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
    (fA σ * (x ^ 1 * Real.sqrt x / (1 + x) ^ (n + 2 + 1)) +
     fQ σ * (x ^ 2 * Real.sqrt x / (1 + x) ^ (n + 2 + 1)) +
     (fA σ) ^ 2 * (x ^ 2 * Real.sqrt x / (1 + x) ^ (n + 4 + 1)) +
     2 * fA σ * fQ σ * (x ^ 3 * Real.sqrt x / (1 + x) ^ (n + 4 + 1)) +
     (fQ σ) ^ 2 * (x ^ 4 * Real.sqrt x / (1 + x) ^ (n + 4 + 1))))
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_beta_Ioi (n := n) (k := 1) (p := 2) (by lia)
    have h2 := integrableOn_beta_Ioi (n := n) (k := 2) (p := 2) (by lia)
    have h3 := integrableOn_beta_Ioi (n := n) (k := 2) (p := 4) (by lia)
    have h4 := integrableOn_beta_Ioi (n := n) (k := 3) (p := 4) (by lia)
    have h5 := integrableOn_beta_Ioi (n := n) (k := 4) (p := 4) (by lia)
    exact (((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
      (h4.const_mul _)).add (h5.const_mul _)).const_mul _ |>.const_mul _
  have hle_pt : ∀ x ∈ Ioi (0 : ℝ), ‖f x‖ ≤ g x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 0 < 1 + x := by linarith
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg x) (pow_nonneg h1x.le
      _))]
    have hre_le : |((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re| ≤
        ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ := by
      calc _ ≤ ‖(fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
              Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ := Complex.abs_re_le_norm _
        _ = ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ *
              ‖Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ := norm_mul _ _
        _ = ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ := by
            have he : ‖Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ = 1 := by
              rw [Complex.norm_exp]; simp [Complex.mul_re]
            rw [he, mul_one]
    have hfg := le_trans hre_le (fg_ray_sub_bound σ hx0.le)
    have hmul := mul_le_mul_of_nonneg_left hfg (div_nonneg (Real.sqrt_nonneg x) (pow_nonneg h1x.le
      (n + 1)))
    refine le_trans hmul ?_
    have heq : Real.sqrt x / (1 + x) ^ (n + 1) *
        (‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
          (fA σ * (x / (1 + x) ^ 2) + fQ σ * (x ^ 2 / (1 + x) ^ 2) +
           (fA σ) ^ 2 * (x ^ 2 / (1 + x) ^ 4) + 2 * fA σ * fQ σ * (x ^ 3 / (1 + x) ^ 4) +
           (fQ σ) ^ 2 * (x ^ 4 / (1 + x) ^ 4)))) = g x := by
      dsimp only [g]
      have hp2 : (1 + x) ^ (n + 2 + 1) = (1 + x) ^ (n + 1) * (1 + x) ^ 2 := by
        rw [← pow_add, show n + 2 + 1 = n + 1 + 2 by lia]
      have hp4 : (1 + x) ^ (n + 4 + 1) = (1 + x) ^ (n + 1) * (1 + x) ^ 4 := by
        rw [← pow_add, show n + 4 + 1 = n + 1 + 4 by lia]
      rw [hp2, hp4]; field_simp [h1x.ne']
    exact le_of_eq heq
  have hint_f : IntegrableOn f (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_Icpx (by lia : 1 ≤ n) σ
    have h2 : IntegrableOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (n + 1)) *
        (fg σ (fzc σ) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re) (Ioi (0 : ℝ)) := by
      have h0 := (integrableOn_beta_Ioi (n := n) (k := 0) (p := 0) (by lia)).mul_const
        (fg σ (fzc σ) * Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re
      refine MeasureTheory.IntegrableOn.congr_fun h0 (fun x _ => ?_) measurableSet_Ioi
      simp only [pow_zero, one_mul, add_zero]
    refine MeasureTheory.IntegrableOn.congr_fun (h1.sub h2) (fun x _ => ?_) measurableSet_Ioi
    change (Real.sqrt x / (1 + x) ^ (n + 1)) * _ - (Real.sqrt x / (1 + x) ^ (n + 1)) * _ = f x
    dsimp only [f]; rw [sub_mul, Complex.sub_re, mul_sub]
  have hint_le : |∫ x in Ioi (0 : ℝ), f x| ≤ ∫ x in Ioi (0 : ℝ), g x := by
    calc |∫ x in Ioi (0 : ℝ), f x| = ‖∫ x in Ioi (0 : ℝ), f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioi (0 : ℝ), ‖f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), g x := MeasureTheory.setIntegral_mono_on hint_f.norm hint_g
        measurableSet_Ioi hle_pt
  have hg_eval : ∫ x in Ioi (0 : ℝ), g x =
      ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
        (fA σ * (Real.pi * alphaCoeff n * jbeta n 1 2) +
         fQ σ * (Real.pi * alphaCoeff n * jbeta n 2 2) +
         (fA σ) ^ 2 * (Real.pi * alphaCoeff n * jbeta n 2 4) +
         2 * fA σ * fQ σ * (Real.pi * alphaCoeff n * jbeta n 3 4) +
         (fQ σ) ^ 2 * (Real.pi * alphaCoeff n * jbeta n 4 4))) := by
    let t1 : ℝ → ℝ := fun x => fA σ * (x ^ 1 * Real.sqrt x / (1 + x) ^ (n + 2 + 1))
    let t2 : ℝ → ℝ := fun x => fQ σ * (x ^ 2 * Real.sqrt x / (1 + x) ^ (n + 2 + 1))
    let t3 : ℝ → ℝ := fun x => (fA σ) ^ 2 * (x ^ 2 * Real.sqrt x / (1 + x) ^ (n + 4 + 1))
    let t4 : ℝ → ℝ := fun x => 2 * fA σ * fQ σ * (x ^ 3 * Real.sqrt x / (1 + x) ^ (n + 4 + 1))
    let t5 : ℝ → ℝ := fun x => (fQ σ) ^ 2 * (x ^ 4 * Real.sqrt x / (1 + x) ^ (n + 4 + 1))
    have ht1 : IntegrableOn t1 (Ioi (0 : ℝ)) := (integrableOn_beta_Ioi (n := n) (k := 1) (p := 2)
      (by lia)).const_mul _
    have ht2 : IntegrableOn t2 (Ioi (0 : ℝ)) := (integrableOn_beta_Ioi (n := n) (k := 2) (p := 2)
      (by lia)).const_mul _
    have ht3 : IntegrableOn t3 (Ioi (0 : ℝ)) := (integrableOn_beta_Ioi (n := n) (k := 2) (p := 4)
      (by lia)).const_mul _
    have ht4 : IntegrableOn t4 (Ioi (0 : ℝ)) := (integrableOn_beta_Ioi (n := n) (k := 3) (p := 4)
      (by lia)).const_mul _
    have ht5 : IntegrableOn t5 (Ioi (0 : ℝ)) := (integrableOn_beta_Ioi (n := n) (k := 4) (p := 4)
      (by lia)).const_mul _
    have hsplit : (∫ x in Ioi (0 : ℝ), (t1 x + t2 x + t3 x + t4 x + t5 x)) =
        (∫ x in Ioi (0 : ℝ), t1 x) + (∫ x in Ioi (0 : ℝ), t2 x) + (∫ x in Ioi (0 : ℝ), t3 x) +
        (∫ x in Ioi (0 : ℝ), t4 x) + (∫ x in Ioi (0 : ℝ), t5 x) := by
      have h12 : IntegrableOn (fun x => t1 x + t2 x) (Ioi (0 : ℝ)) := ht1.add ht2
      have h123 : IntegrableOn (fun x => t1 x + t2 x + t3 x) (Ioi (0 : ℝ)) := h12.add ht3
      have h1234 : IntegrableOn (fun x => t1 x + t2 x + t3 x + t4 x) (Ioi (0 : ℝ)) := h123.add ht4
      rw [MeasureTheory.integral_add h1234 ht5, MeasureTheory.integral_add h123 ht4,
        MeasureTheory.integral_add h12 ht3, MeasureTheory.integral_add ht1 ht2]
    change ∫ x in Ioi (0 : ℝ), ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) * (t1 x + t2 x + t3 x + t4 x + t5 x)) =
      _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsplit]
    dsimp only [t1, t2, t3, t4, t5]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    have hb : ∀ {k p : ℕ}, k + 1 ≤ n + p →
        (∫ x in Ioi (0 : ℝ), x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1)) =
          Real.pi * alphaCoeff n * jbeta n k p := fun {k p} hk => by
      have h := integral_Ioi_beta_div_alpha (n := n) (k := k) (p := p) hk
      have hpa : Real.pi * alphaCoeff n ≠ 0 := mul_ne_zero Real.pi_pos.ne' (alphaCoeff_pos n).ne'
      rw [div_eq_iff hpa] at h; linarith
    rw [hb (by lia), hb (by lia), hb (by lia), hb (by lia), hb (by lia)]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hint_le (le_of_eq hg_eval))
    (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
      (pow_nonneg (inv_nonneg.mpr (fR_pos σ).le) n))
  refine le_trans hmul ?_
  have hpi := Real.pi_pos.ne'
  apply le_of_eq; field_simp [hpi]

/-! ### 2. Real-Cut Remainders (`ireal_bound_neg` & `ireal_bound_pos`) -/

/-- Exact change of variable `r = fr1 σ * (1 + y)` on `ireal n σ`, cancelling `1 / (R √(r1 r2)) =
s`. -/
theorem ireal_eq_sub_y (n : ℕ) (σ : ℝ) :
    ireal n σ = (fs σ / (2 * Real.pi * fu σ)) * (fr1 σ)⁻¹ ^ n *
      ∫ y in (0 : ℝ)..(fym σ),
        Real.sqrt (y * (fym σ - y)) * ‖(fr1 σ * (1 + y) : ℝ) - fzc σ‖ /
          ((1 + y) ^ (n + 2) * (fs σ * (fr1 σ * (1 + y)) - 1)) := by
  unfold ireal
  set gR : ℝ → ℝ := fun r => ‖1 - (r : ℂ) / fzc σ‖ * Real.sqrt ((r / fr1 σ - 1) * (1 - r / fr2 σ)) /
    (r ^ (n + 2) * (fs σ * r - 1))
  have hch : ∫ r in (fr1 σ)..(fr2 σ), gR r =
      ∫ y in (0 : ℝ)..(fym σ), gR (fr1 σ * (1 + y)) * fr1 σ := by
    let φ : ℝ → ℝ := fun y => fr1 σ * (1 + y)
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) (fym σ), HasDerivAt φ (fr1 σ) y := fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
      simpa [φ] using h1.const_mul (fr1 σ)
    have hgR_cont : ContinuousOn gR (φ '' uIcc (0 : ℝ) (fym σ)) := by
      set S : Set ℝ := φ '' uIcc (0 : ℝ) (fym σ)
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (continuous_norm.continuousOn.comp
          (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.div_const _)) (mapsTo_univ
            _ S)).mul
          (Real.continuous_sqrt.continuousOn.comp
            (((continuousOn_id.div_const _).sub continuousOn_const).mul
              (continuousOn_const.sub (continuousOn_id.div_const _))) (mapsTo_univ _ S))
      · exact (continuous_pow (n + 2)).continuousOn.mul
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
      · intro r hr; rcases hr with ⟨y, hy, rfl⟩
        rw [Set.uIcc_of_le (fym_pos σ).le] at hy
        have hr_ge : fr1 σ ≤ φ y := by dsimp only [φ]; nlinarith only [hy.1, fr1_pos σ]
        have hsr : 0 < fs σ * φ y - 1 := by
          have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hr_ge
          have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ)
          rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2
          linarith
        exact mul_ne_zero (pow_ne_zero (n + 2) (lt_of_lt_of_le (fr1_pos σ) hr_ge).ne') hsr.ne'
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv continuousOn_const hgR_cont
    have h0 : φ 0 = fr1 σ := by dsimp only [φ]; ring
    have h1 : φ (fym σ) = fr2 σ := by dsimp only [φ]; unfold fym; field_simp [(fr1_pos σ).ne']; ring
    rw [h0, h1] at hcomp; exact hcomp.symm
  rw [hch]
  have hcongr : ∫ y in (0 : ℝ)..(fym σ), gR (fr1 σ * (1 + y)) * fr1 σ =
      (fs σ * (fr1 σ)⁻¹ ^ n) * ∫ y in (0 : ℝ)..(fym σ),
        Real.sqrt (y * (fym σ - y)) * ‖(fr1 σ * (1 + y) : ℝ) - fzc σ‖ /
          ((1 + y) ^ (n + 2) * (fs σ * (fr1 σ * (1 + y)) - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (fym_pos σ).le] at hy
    dsimp only [gR]
    have hr1 := fr1_pos σ; have hr2 := fr2_pos σ; have hR := fR_pos σ
    have hnorm : ‖1 - ((fr1 σ * (1 + y) : ℝ) : ℂ) / fzc σ‖ = ‖(fr1 σ * (1 + y) : ℝ) - fzc σ‖ / fR σ
      := by
      have h1 : 1 - ((fr1 σ * (1 + y) : ℝ) : ℂ) / fzc σ = -(((fr1 σ * (1 + y) : ℝ) : ℂ) - fzc σ) /
        fzc σ := by
        field_simp [fzc_ne_zero σ]; ring
      rw [h1, norm_div, norm_neg]; rfl
    have hrad : Real.sqrt ((fr1 σ * (1 + y) / fr1 σ - 1) * (1 - fr1 σ * (1 + y) / fr2 σ)) =
        Real.sqrt (y * (fym σ - y)) * Real.sqrt (fr1 σ / fr2 σ) := by
      have h1 : (fr1 σ * (1 + y) / fr1 σ - 1) * (1 - fr1 σ * (1 + y) / fr2 σ) =
          (y * (fym σ - y)) * (fr1 σ / fr2 σ) := by
        unfold fym; field_simp [hr1.ne', hr2.ne']; ring
      rw [h1, Real.sqrt_mul (mul_nonneg hy.1 (sub_nonneg.mpr hy.2))]
    have hinv_s : Real.sqrt (fr1 σ / fr2 σ) / (fR σ * fr1 σ) = fs σ := by
      have h1 := fR_mul_sqrt_fr1_fr2_inv σ
      have h2 : Real.sqrt (fr1 σ / fr2 σ) / fr1 σ = (Real.sqrt (fr1 σ * fr2 σ))⁻¹ := by
        rw [Real.sqrt_div hr1.le, Real.sqrt_mul hr1.le, div_div, mul_inv]
        have hsq : Real.sqrt (fr1 σ) * Real.sqrt (fr1 σ) = fr1 σ := Real.mul_self_sqrt hr1.le
        have hne1 : Real.sqrt (fr1 σ) ≠ 0 := (Real.sqrt_pos.mpr hr1).ne'
        have hne2 : Real.sqrt (fr2 σ) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
        field_simp [hne1, hne2, hr1.ne']; linarith
      have h3 : Real.sqrt (fr1 σ / fr2 σ) / (fR σ * fr1 σ) = (fR σ * Real.sqrt (fr1 σ * fr2 σ))⁻¹ :=
        by
        rw [mul_inv, ← h2]; ring
      rw [h3, h1]
    rw [hnorm, hrad, mul_pow, inv_pow, ← hinv_s]
    have h1y_ne : (1 + y) ≠ 0 := by linarith [hy.1]
    have hsr_ne : fs σ * (fr1 σ * (1 + y)) - 1 ≠ 0 := by
      have hge : fr1 σ ≤ fr1 σ * (1 + y) := by nlinarith only [hy.1, hr1]
      have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
      have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2;
        linarith
    rw [show (fr1 σ) ^ (n + 2) = (fr1 σ) ^ n * (fr1 σ) ^ 2 by rw [pow_add]]
    field_simp [hr1.ne', hR.ne', h1y_ne, hsr_ne]
  rw [hcongr]; ring

/-- Exact integration-by-parts identity `∫_0^{π/2} cos^{2m+2}(φ) dφ = (2m + 1) * W(0, m)`. -/
theorem cos_pow_integral_eq_wallisW (m : ℕ) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ (2 * m + 2)) =
      (2 * (m : ℝ) + 1) * wallisW 0 m := by
  let F : ℝ → ℝ := fun φ => Real.sin φ * Real.cos φ ^ (2 * m + 1)
  let f1 : ℝ → ℝ := fun φ => Real.cos φ ^ (2 * m + 2)
  let f2 : ℝ → ℝ := fun φ => Real.sin φ ^ 2 * Real.cos φ ^ (2 * m)
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (f1 φ - (2 * (m : ℝ) + 1) * f2 φ) φ := by
    intro φ _
    have hs := Real.hasDerivAt_sin φ
    have hc := (hasDerivAt_pow (2 * m + 1) (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
    have hmul := hs.mul hc
    have hEq : Real.cos φ * Real.cos φ ^ (2 * m + 1) +
        Real.sin φ * (((2 * m + 1 : ℕ) : ℝ) * Real.cos φ ^ (2 * m + 1 - 1) * (-Real.sin φ)) =
        f1 φ - (2 * (m : ℝ) + 1) * f2 φ := by
      dsimp only [f1, f2]; simp only [Nat.add_sub_cancel]
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by lia, pow_succ]; push_cast; ring
    exact hmul.congr_deriv hEq
  have hint1 : IntervalIntegrable f1 volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.pow _).intervalIntegrable 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable f2 volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow _)).intervalIntegrable 0 (Real.pi / 2)
  have hzero : ∫ φ in (0 : ℝ)..(Real.pi / 2), (f1 φ - (2 * (m : ℝ) + 1) * f2 φ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub (hint2.const_mul _))]
    dsimp only [F]; rw [Real.cos_pi_div_two, Real.sin_zero]; simp
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul _),
    intervalIntegral.integral_const_mul, sub_eq_zero] at hzero
  simpa [f1, f2, wallisW] using hzero

/-- Exact `y = tan² φ` representation of `ireal n σ` on `[0, arctan √(fym σ)] ⊂ [0, π/2]`. -/
theorem ireal_eq_tan_sub (n : ℕ) (σ : ℝ) :
    ireal n σ = (fs σ / (2 * Real.pi * fu σ)) * (fr1 σ)⁻¹ ^ n *
      ∫ φ in (0 : ℝ)..(Real.arctan (Real.sqrt (fym σ))),
        2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
          Real.sqrt (fym σ - Real.tan φ ^ 2) *
          ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
            (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1) := by
  rw [ireal_eq_sub_y]
  congr 1
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  have hφm_lt : φm < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  let gY : ℝ → ℝ := fun y =>
    Real.sqrt (y * (fym σ - y)) * ‖(fr1 σ * (1 + y) : ℝ) - fzc σ‖ /
      ((1 + y) ^ (n + 2) * (fs σ * (fr1 σ * (1 + y)) - 1))
  let ψ : ℝ → ℝ := fun φ => Real.tan φ ^ 2
  have hcos_pos : ∀ φ ∈ uIcc (0 : ℝ) φm, 0 < Real.cos φ := by
    intro φ hφ; rw [Set.uIcc_of_le hφm_pos.le] at hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) φm, HasDerivAt ψ (2 * Real.tan φ / Real.cos φ ^ 2) φ := by
    intro φ hφ
    have htan := Real.hasDerivAt_tan (hcos_pos φ hφ).ne'
    have hsq := (hasDerivAt_pow 2 (Real.tan φ)).comp φ htan
    refine hsq.congr_deriv ?_
    norm_num; ring
  have hderiv_cont : ContinuousOn (fun φ : ℝ => 2 * Real.tan φ / Real.cos φ ^ 2) (uIcc 0 φm) := by
    have htan_c : ContinuousOn Real.tan (uIcc 0 φm) :=
      (ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
        fun φ hφ => (hcos_pos φ hφ).ne').congr fun φ _ => Real.tan_eq_sin_div_cos φ
    exact (continuousOn_const.mul htan_c).div (Real.continuous_cos.pow 2).continuousOn
      fun φ hφ => (sq_pos_of_pos (hcos_pos φ hφ)).ne'
  have hgY_cont : ContinuousOn gY (ψ '' uIcc 0 φm) := by
    set S : Set ℝ := ψ '' uIcc 0 φm
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (Real.continuous_sqrt.continuousOn.comp
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) (mapsTo_univ _ S)).mul
        (continuous_norm.continuousOn.comp
          ((Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) (mapsTo_univ _ S)).sub
            continuousOn_const) (mapsTo_univ _ S))
    · exact ((continuousOn_const.add continuousOn_id).pow (n + 2)).mul
        ((continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add
          continuousOn_id))).sub
          continuousOn_const)
    · intro y hy; rcases hy with ⟨φ, hφ, rfl⟩
      have hy0 : 0 ≤ ψ φ := sq_nonneg _
      have h1y : 0 < 1 + ψ φ := by linarith
      have hsr : 0 < fs σ * (fr1 σ * (1 + ψ φ)) - 1 := by
        have hge : fr1 σ ≤ fr1 σ * (1 + ψ φ) := by nlinarith only [hy0, fr1_pos σ]
        have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
        have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2;
          linarith
      exact mul_ne_zero (pow_pos h1y (n + 2)).ne' hsr.ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hderiv_cont hgY_cont
  have h0 : ψ 0 = 0 := by dsimp only [ψ]; simp
  have h1 : ψ φm = fym σ := by
    dsimp only [ψ, φm]; rw [Real.tan_arctan, Real.sq_sqrt (fym_pos σ).le]
  rw [h0, h1] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun φ hφ => ?_
  rw [Set.uIcc_of_le hφm_pos.le] at hφ
  have hc := hcos_pos φ (by rw [Set.uIcc_of_le hφm_pos.le]; exact hφ)
  have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2,
    hφm_lt, Real.pi_pos])
  have htan_nn : 0 ≤ Real.tan φ := by rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin_nn hc.le
  have htan_le : Real.tan φ ≤ Real.sqrt (fym σ) := by
    have hmono := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
      ⟨by linarith [hφm_pos, Real.pi_pos], hφm_lt⟩ hφ.2
    simpa [φm] using hmono
  have hsub_nn : 0 ≤ fym σ - Real.tan φ ^ 2 := by
    have hsq : Real.tan φ ^ 2 ≤ (Real.sqrt (fym σ)) ^ 2 := by nlinarith only [htan_nn, htan_le]
    rw [Real.sq_sqrt (fym_pos σ).le] at hsq; linarith
  have hrad : Real.sqrt (Real.tan φ ^ 2 * (fym σ - Real.tan φ ^ 2)) =
      Real.tan φ * Real.sqrt (fym σ - Real.tan φ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htan_nn]
  have h1t : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (sq_pos_of_pos hc).ne',
      add_comm, Real.sin_sq_add_cos_sq, one_div]
  have hpow : (1 + Real.tan φ ^ 2) ^ (n + 2) = (Real.cos φ ^ (2 * n + 4))⁻¹ := by
    rw [h1t, inv_pow, ← pow_mul, show 2 * (n + 2) = 2 * n + 4 by lia]
  have hsr_ne : fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1 ≠ 0 := by
    have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
      nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
    have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
    have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2;
      linarith
  dsimp only [Function.comp_apply, gY, ψ]
  rw [hrad, hpow]
  have htan_eq : Real.tan φ = Real.sin φ / Real.cos φ := Real.tan_eq_sin_div_cos φ
  rw [show Real.cos φ ^ (2 * n + 4) = Real.cos φ ^ (2 * n) * Real.cos φ ^ 4 by rw [← pow_add]]
  have h1 : Real.tan φ * Real.sqrt (fym σ - Real.tan φ ^ 2) *
        ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
        ((Real.cos φ ^ (2 * n) * Real.cos φ ^ 4)⁻¹ *
          (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1)) *
        (2 * Real.tan φ / Real.cos φ ^ 2) =
      2 * (Real.tan φ * Real.cos φ) ^ 2 * Real.cos φ ^ (2 * n) *
        Real.sqrt (fym σ - Real.tan φ ^ 2) *
        ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
        (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1) := by
    field_simp [hc.ne', hsr_ne]
  rw [h1, htan_eq, div_mul_cancel₀ _ hc.ne']

/-- `ireal n σ ≥ 0` for all `n` and `σ`. -/
theorem ireal_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ ireal n σ := by
  rw [ireal_eq_tan_sub]
  refine mul_nonneg (mul_nonneg (div_nonneg (fs_pos σ).le (mul_nonneg (mul_nonneg (by norm_num)
    Real.pi_pos.le) (fu_pos σ).le))
    (pow_nonneg (inv_nonneg.mpr (fr1_pos σ).le) n)) ?_
  refine intervalIntegral.integral_nonneg (Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))).le
    fun φ hφ => ?_
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 (Real.arctan_lt_pi_div_two _)⟩
  have hsr : 0 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1 := by
    have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
      nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
    have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
    have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2;
      linarith
  have hcos_nn : 0 ≤ Real.cos φ ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    hcos_nn)
    (Real.sqrt_nonneg _)) (norm_nonneg _)) hsr.le

/-- Universal real-cut bound (`σ ≤ 0` primary; valid for all `σ : ℝ`, `n ≥ 2`):
    `|ireal n σ| ≤ Amp_n * (R / r1)^n * ((2n - 1) fKA σ + fKB σ)`. -/
theorem ireal_bound_neg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |ireal n σ| ≤
      (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)) := by
  rw [abs_of_nonneg (ireal_nonneg n σ), ireal_eq_tan_sub]
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  have hφm_lt : φm < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  let F : ℝ → ℝ := fun φ =>
    2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
      Real.sqrt (fym σ - Real.tan φ ^ 2) *
      ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
        (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1)
  let G : ℝ → ℝ := fun φ =>
    (2 * Real.sqrt (fym σ) / fs σ) *
      ((‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * Real.cos φ ^ (2 * n + 2) +
        Real.sin φ ^ 2 * Real.cos φ ^ (2 * n))
  have hF_cont : ContinuousOn F (uIcc 0 φm) := by
    have hcos_pos : ∀ φ ∈ uIcc (0 : ℝ) φm, 0 < Real.cos φ := by
      intro φ hφ; rw [Set.uIcc_of_le hφm_pos.le] at hφ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
    have htan_cont : ContinuousOn Real.tan (uIcc 0 φm) :=
      (ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
        fun φ hφ => (hcos_pos φ hφ).ne').congr fun φ _ => Real.tan_eq_sin_div_cos φ
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((((continuousOn_const.mul (Real.continuous_sin.pow 2).continuousOn).mul
        (Real.continuous_cos.pow (2 * n)).continuousOn).mul
        (Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub (htan_cont.pow 2))
          (mapsTo_univ _ _))).mul
        (continuous_norm.continuousOn.comp
          ((Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul (continuousOn_const.add (htan_cont.pow 2))) (mapsTo_univ _
              _)).sub
            continuousOn_const) (mapsTo_univ _ _)))
    · exact (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.add (htan_cont.pow 2)))).sub continuousOn_const
    · intro φ _
      have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
        nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
      have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
      have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2
      exact (by linarith : 0 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1).ne'
  have hG_cont : Continuous G := by
    dsimp only [G]
    exact continuous_const.mul
      ((continuous_const.mul (Real.continuous_cos.pow (2 * n + 2))).add
        ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow (2 * n))))
  have hFG : ∀ φ ∈ Set.Icc (0 : ℝ) φm, F φ ≤ G φ := by
    intro φ hφ
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
    by_cases hφ0 : φ = 0
    · subst hφ0; dsimp only [F, G]; simp only [Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero,
        zero_mul, zero_div, Real.cos_zero, one_pow, mul_one, add_zero]
      exact mul_nonneg (div_nonneg (by positivity) (fs_pos σ).le) (div_nonneg (norm_nonneg _)
        (fr1_pos σ).le)
    · have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ.1 (Ne.symm hφ0))
          (by linarith [hφ.2, hφm_lt, Real.pi_pos])
      have hsr_gt : fs σ * fr1 σ * Real.tan φ ^ 2 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1 := by
        have h1 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
        rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h1; linarith
      have hden_pos : 0 < fs σ * fr1 σ * Real.tan φ ^ 2 :=
        mul_pos (mul_pos (fs_pos σ) (fr1_pos σ)) (sq_pos_of_pos (by
          rw [Real.tan_eq_sin_div_cos]
          exact div_pos hsin_pos hc))
      have hrad_le : Real.sqrt (fym σ - Real.tan φ ^ 2) ≤ Real.sqrt (fym σ) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.tan φ)])
      have htri : ‖((fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) : ℂ) - fzc σ‖ ≤
          ‖(fr1 σ : ℂ) - fzc σ‖ + fr1 σ * Real.tan φ ^ 2 := by
        have hsplit : ((fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) : ℂ) - fzc σ =
            ((fr1 σ : ℂ) - fzc σ) + ((fr1 σ * Real.tan φ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fr1_pos σ).le (sq_nonneg
          _))]
      have hnum_le : 2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
          Real.sqrt (fym σ - Real.tan φ ^ 2) *
          ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ ≤
          2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) * Real.sqrt (fym σ) *
            (‖(fr1 σ : ℂ) - fzc σ‖ + fr1 σ * Real.tan φ ^ 2) := by
        have hp1 : 0 ≤ 2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hc.le _)
        have hp2 := mul_le_mul hrad_le htri (norm_nonneg _) (Real.sqrt_nonneg _)
        have := mul_le_mul_of_nonneg_left hp2 hp1
        linarith
      dsimp only [F]
      have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sq_nonneg _))
        (pow_nonneg hc.le _)) (Real.sqrt_nonneg _)) (add_nonneg (norm_nonneg _) (mul_nonneg (fr1_pos
          σ).le (sq_nonneg _))))
        hnum_le hden_pos hsr_gt.le
      refine le_trans hdiv ?_
      dsimp only [G]
      rw [Real.tan_eq_sin_div_cos, div_pow,
        show Real.cos φ ^ (2 * n + 2) = Real.cos φ ^ (2 * n) * Real.cos φ ^ 2 by rw [← pow_add]]
      apply le_of_eq
      field_simp [hc.ne', hsin_pos.ne', (fs_pos σ).ne', (fr1_pos σ).ne']
  have hint_le : (∫ φ in (0 : ℝ)..φm, F φ) ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), G φ := by
    have h1 : (∫ φ in (0 : ℝ)..φm, F φ) ≤ ∫ φ in (0 : ℝ)..φm, G φ :=
      intervalIntegral.integral_mono_on hφm_pos.le (hF_cont.intervalIntegrable (μ := volume))
        (hG_cont.intervalIntegrable 0 φm) hFG
    have h2 : (∫ φ in (0 : ℝ)..φm, G φ) ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), G φ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) 0 φm)
        (hG_cont.intervalIntegrable (μ := volume) φm (Real.pi / 2))
      have hrem : 0 ≤ ∫ φ in φm..(Real.pi / 2), G φ :=
        intervalIntegral.integral_nonneg hφm_lt.le fun φ hφ => by
          dsimp only [G]
          have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hφ.1, hφm_pos, Real.pi_pos], hφ.2⟩
          exact mul_nonneg (div_nonneg (by positivity) (fs_pos σ).le)
            (add_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (fr1_pos σ).le) (pow_nonneg hcos_nn
              _))
              (by positivity))
      linarith
    exact le_trans h1 h2
  have hG_eval : (∫ φ in (0 : ℝ)..(Real.pi / 2), G φ) =
      (2 * Real.sqrt (fym σ) / fs σ) *
        ((‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * ((2 * (n : ℝ) + 1) * wallisW 0 n) + wallisW 0 n) := by
    dsimp only [G]
    have hi1 : IntervalIntegrable (fun φ : ℝ => (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * Real.cos φ ^ (2 *
      n + 2))
        volume 0 (Real.pi / 2) := (continuous_const.mul (Real.continuous_cos.pow
          _)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ 2 * Real.cos φ ^ (2 * n))
        volume 0 (Real.pi / 2) := ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow
          _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, cos_pow_integral_eq_wallisW n]
    rfl
  have hw_rec : wallisW 0 n = ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * wallisW 0 (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by lia : 1 ≤ n)
    have hrec := wallisW_succ_right 0 m
    simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
    rw [show 1 + m = m + 1 by lia, Nat.add_sub_cancel]
    have hd : (2 * ((m + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    push_cast; linarith
  have hG_le : (∫ φ in (0 : ℝ)..(Real.pi / 2), G φ) ≤
      (2 * Real.sqrt (fym σ) / fs σ) * wallisW 0 (n - 1) *
        ((2 * (n : ℝ) - 1) * (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) + 1) := by
    rw [hG_eval, hw_rec]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (2 * (n : ℝ) + 1) * ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) ≤ 2 * (n : ℝ) - 1 := by
      have hd : 0 < 2 * (n : ℝ) + 2 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith only [hnR]
    have h2 : (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hw := (wallisW_pos 0 (n - 1)).le
    have hnorm := div_nonneg (norm_nonneg ((fr1 σ : ℂ) - fzc σ)) (fr1_pos σ).le
    have hpre : 0 ≤ 2 * Real.sqrt (fym σ) / fs σ := div_nonneg (by positivity) (fs_pos σ).le
    have hinner : (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) *
        ((2 * (n : ℝ) + 1) * (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * wallisW 0 (n - 1))) +
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * wallisW 0 (n - 1) ≤
        wallisW 0 (n - 1) * ((2 * (n : ℝ) - 1) * (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) + 1) := by
      have ha : (2 * (n : ℝ) + 1) * (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * wallisW 0 (n - 1)) ≤
          (2 * (n : ℝ) - 1) * wallisW 0 (n - 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hw
      have hb : ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * wallisW 0 (n - 1) ≤ wallisW 0 (n - 1) :=
        by
        nlinarith only [h2, hw]
      have hc := mul_le_mul_of_nonneg_left ha hnorm
      linarith
    have := mul_le_mul_of_nonneg_left hinner hpre
    linarith
  have hmul := mul_le_mul_of_nonneg_left (le_trans hint_le hG_le)
    (mul_nonneg (div_nonneg (fs_pos σ).le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      Real.pi_pos.le) (fu_pos σ).le))
      (pow_nonneg (inv_nonneg.mpr (fr1_pos σ).le) n))
  refine le_trans hmul ?_
  apply le_of_eq
  unfold fKA fKB alphaCoeff
  have hpi := Real.pi_pos.ne'; have hfs := (fs_pos σ).ne'; have hfu := (fu_pos σ).ne'
  have hfg := (norm_pos_iff.mpr (fg_zc_ne_zero σ)).ne'
  have hR := (fR_pos σ).ne'; have hr1 := (fr1_pos σ).ne'
  rw [div_pow, inv_pow, inv_pow]
  field_simp [hpi, hfs, hfu, hfg, hR, hr1]
  ring

/-- For `σ ≥ 0`, `Re(1 - s z_c) > 0`, making `‖r - z_c‖ / (s r - 1)` strictly decreasing on `r ≥
r_1`. -/
theorem one_sub_fs_fzc_re_pos {σ : ℝ} (hσ : 0 ≤ σ) :
    0 < (1 - (fs σ : ℂ) * fzc σ).re := by
  have hre_zc : (fzc σ).re = (fR σ) ^ 2 * (1 - fsu σ * σ) := by
    have hinv : fzc σ = (fzcInv σ)⁻¹ := rfl
    rw [hinv, Complex.inv_re]
    have hnsq : Complex.normSq (fzcInv σ) = ((fR σ) ^ 2)⁻¹ := by
      rw [← Complex.sq_norm]; unfold fR fzc; rw [norm_inv, inv_pow, inv_inv]
    rw [hnsq, div_inv_eq_mul]; simp only [fzcInv]; ring
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hre_zc]
  have hR2 : 0 < (fR σ) ^ 2 := sq_pos_of_pos (fR_pos σ)
  have hsu1 : 1 ≤ fsu σ := by
    have h0 : fsu 0 = 1 := by unfold fsu ftau fc; norm_num
    rw [← h0]; exact fsu_strictMono.monotone hσ
  have hfac : 1 - fs σ * ((fR σ) ^ 2 * (1 - fsu σ * σ)) =
      (fR σ) ^ 2 * ((fR σ)⁻¹ ^ 2 - fs σ * (1 - fsu σ * σ)) := by
    have hRinv : (fR σ) ^ 2 * (fR σ)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (fR_pos σ).ne', one_pow]
    linear_combination -hRinv
  rw [hfac]
  refine mul_pos hR2 ?_
  rw [fR_inv_sq]
  have hdc : (fdc σ) ^ 2 = 2 * fc σ + ftau σ + 2 := fdc_sq σ
  have htau : ftau σ = 1 + σ ^ 2 := rfl
  have hc : 1 < fc σ := by linarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
  have hrew : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 - fs σ * (1 - fsu σ * σ) =
      (fsu σ) ^ 2 * (σ ^ 2 + (fdc σ) ^ 2 - 1) + fsu σ * σ * ((fsu σ) ^ 2 - 1) := by
    unfold fs fu; ring
  rw [hrew]
  have hp1 : 0 < (fsu σ) ^ 2 * (σ ^ 2 + (fdc σ) ^ 2 - 1) :=
    mul_pos (sq_pos_of_pos (fsu_pos σ)) (by nlinarith only [hdc, htau, hc, sq_nonneg σ])
  have hp2 : 0 ≤ fsu σ * σ * ((fsu σ) ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (fsu_pos σ).le hσ) (by nlinarith only [hsu1])
  linarith

/-- For `σ ≥ 0`, `‖r - z_c‖ / (s r - 1)` is decreasing on `r ≥ r_1`. -/
theorem norm_sub_fzc_div_le {σ r : ℝ} (hσ : 0 ≤ σ) (hr : fr1 σ ≤ r) :
    ‖(r : ℂ) - fzc σ‖ / (fs σ * r - 1) ≤ ‖(fr1 σ : ℂ) - fzc σ‖ / (fs σ * fr1 σ - 1) := by
  have hsr1 : 0 < fs σ * fr1 σ - 1 := by
    have h1 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
    rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h1; linarith
  have hsr : fs σ * fr1 σ - 1 ≤ fs σ * r - 1 := by nlinarith only [hr, fs_pos σ]
  have hsr_pos : 0 < fs σ * r - 1 := lt_of_lt_of_le hsr1 hsr
  have hid : ∀ x : ℝ, fs σ * x - 1 ≠ 0 →
      ‖(x : ℂ) - fzc σ‖ / |fs σ * x - 1| =
        (fs σ)⁻¹ * ‖(1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * x - 1)⁻¹ : ℝ) : ℂ)‖ := by
    intro x hx
    have h1 : ((x : ℂ) - fzc σ) / ((fs σ * x - 1 : ℝ) : ℂ) =
        (((fs σ)⁻¹ : ℝ) : ℂ) * ((1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * x - 1)⁻¹ : ℝ) : ℂ))
          := by
      have hfs_ne : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
      have hx_ne : (fs σ : ℂ) * (x : ℂ) - 1 ≠ 0 := by
        have h := Complex.ofReal_ne_zero.mpr hx; push_cast at h; exact h
      push_cast
      rw [div_eq_iff hx_ne]
      have h1' : (fs σ : ℂ) * ((fs σ : ℂ)⁻¹ * (1 + (1 - (fs σ : ℂ) * fzc σ) * ((fs σ : ℂ) * (x : ℂ)
        - 1)⁻¹) *
          ((fs σ : ℂ) * (x : ℂ) - 1)) = (fs σ : ℂ) * ((x : ℂ) - fzc σ) := by
        calc (fs σ : ℂ) * ((fs σ : ℂ)⁻¹ * (1 + (1 - (fs σ : ℂ) * fzc σ) * ((fs σ : ℂ) * (x : ℂ) -
          1)⁻¹) *
                ((fs σ : ℂ) * (x : ℂ) - 1))
            = ((fs σ : ℂ) * (fs σ : ℂ)⁻¹) * ((1 + (1 - (fs σ : ℂ) * fzc σ) * ((fs σ : ℂ) * (x : ℂ) -
              1)⁻¹) *
                ((fs σ : ℂ) * (x : ℂ) - 1)) := by ring
          _ = 1 * (((fs σ : ℂ) * (x : ℂ) - 1) + (1 - (fs σ : ℂ) * fzc σ) *
                (((fs σ : ℂ) * (x : ℂ) - 1)⁻¹ * ((fs σ : ℂ) * (x : ℂ) - 1))) := by
                rw [mul_inv_cancel₀ hfs_ne]; ring
          _ = (fs σ : ℂ) * ((x : ℂ) - fzc σ) := by rw [inv_mul_cancel₀ hx_ne]; ring
      exact mul_left_cancel₀ hfs_ne h1'.symm
    have h2 := congrArg norm h1
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (fs_pos σ))] at h2
    exact h2
  rw [← abs_of_pos hsr_pos, ← abs_of_pos hsr1, hid r hsr_pos.ne', hid (fr1 σ) hsr1.ne']
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (fs_pos σ).le)
  have hsq_le : ‖(1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * r - 1)⁻¹ : ℝ) : ℂ)‖ ^ 2 ≤
      ‖(1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * fr1 σ - 1)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
    have hexp : ∀ t : ℝ, ‖(1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (t : ℂ)‖ ^ 2 =
        1 + 2 * (1 - (fs σ : ℂ) * fzc σ).re * t + ‖1 - (fs σ : ℂ) * fzc σ‖ ^ 2 * t ^ 2 := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im,
        Complex.add_im, Complex.one_im, Complex.mul_im, mul_zero, sub_zero, zero_add]
      have hn : (1 - (fs σ : ℂ) * fzc σ).re ^ 2 + (1 - (fs σ : ℂ) * fzc σ).im ^ 2 =
          ‖1 - (fs σ : ℂ) * fzc σ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      linear_combination t ^ 2 * hn
    rw [hexp, hexp]
    have ht1 : 0 < (fs σ * r - 1)⁻¹ := inv_pos.mpr hsr_pos
    have htle : (fs σ * r - 1)⁻¹ ≤ (fs σ * fr1 σ - 1)⁻¹ := inv_anti₀ hsr1 hsr
    have htsq : (fs σ * r - 1)⁻¹ ^ 2 ≤ (fs σ * fr1 σ - 1)⁻¹ ^ 2 := by nlinarith only [ht1, htle]
    have hre := one_sub_fs_fzc_re_pos hσ
    nlinarith only [htle, htsq, hre, sq_nonneg ‖1 - (fs σ : ℂ) * fzc σ‖]
  nlinarith only [hsq_le, norm_nonneg ((1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * r - 1)⁻¹ : ℝ)
    : ℂ)),
    norm_nonneg ((1 : ℂ) + (1 - (fs σ : ℂ) * fzc σ) * (((fs σ * fr1 σ - 1)⁻¹ : ℝ) : ℂ))]

/-- Real-cut bound for `σ ≥ 0`, `n ≥ 2`: `|ireal n σ| ≤ Amp_n * (R / r1)^n * (fM0 σ / 2)`. -/
theorem ireal_bound_pos {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) :
    |ireal n σ| ≤
      (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((fR σ / fr1 σ) ^ n * (fM0 σ / 2)) := by
  rw [abs_of_nonneg (ireal_nonneg n σ), ireal_eq_tan_sub]
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  have hφm_lt : φm < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set C : ℝ := 2 * Real.sqrt (fym σ) * (‖(fr1 σ : ℂ) - fzc σ‖ / (fs σ * fr1 σ - 1))
  have hsr1 : 0 < fs σ * fr1 σ - 1 := by
    have h1 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
    rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h1; linarith
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; exact mul_nonneg (by positivity) (div_nonneg (norm_nonneg _) hsr1.le)
  let F : ℝ → ℝ := fun φ =>
    2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
      Real.sqrt (fym σ - Real.tan φ ^ 2) *
      ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
        (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1)
  let G : ℝ → ℝ := fun φ => C * (Real.sin φ ^ 2 * Real.cos φ ^ (2 * n))
  have hF_cont : ContinuousOn F (uIcc 0 φm) := by
    have hcos_pos : ∀ φ ∈ uIcc (0 : ℝ) φm, 0 < Real.cos φ := by
      intro φ hφ; rw [Set.uIcc_of_le hφm_pos.le] at hφ
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
    have htan_cont : ContinuousOn Real.tan (uIcc 0 φm) :=
      (ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
        fun φ hφ => (hcos_pos φ hφ).ne').congr fun φ _ => Real.tan_eq_sin_div_cos φ
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((((continuousOn_const.mul (Real.continuous_sin.pow 2).continuousOn).mul
        (Real.continuous_cos.pow (2 * n)).continuousOn).mul
        (Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub (htan_cont.pow 2))
          (mapsTo_univ _ _))).mul
        (continuous_norm.continuousOn.comp
          ((Complex.continuous_ofReal.continuousOn.comp
            (continuousOn_const.mul (continuousOn_const.add (htan_cont.pow 2))) (mapsTo_univ _
              _)).sub
            continuousOn_const) (mapsTo_univ _ _)))
    · exact (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.add (htan_cont.pow 2)))).sub continuousOn_const
    · intro φ _
      have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
        nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
      have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
      have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2
      exact (by linarith : 0 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1).ne'
  have hG_cont : Continuous G := continuous_const.mul ((Real.continuous_sin.pow 2).mul
    (Real.continuous_cos.pow _))
  have hFG : ∀ φ ∈ Set.Icc (0 : ℝ) φm, F φ ≤ G φ := by
    intro φ _
    dsimp only [F, G, C]
    have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
      nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
    have hdec := norm_sub_fzc_div_le hσ hge
    have hrad : Real.sqrt (fym σ - Real.tan φ ^ 2) ≤ Real.sqrt (fym σ) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.tan φ)])
    have hsr : 0 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1 := by
      have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
      have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2;
        linarith
    have hrew : 2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) * Real.sqrt (fym σ - Real.tan φ ^ 2) *
        ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ / (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1) =
        2 * (Real.sin φ ^ 2 * Real.cos φ ^ (2 * n)) *
          (Real.sqrt (fym σ - Real.tan φ ^ 2) *
            (‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ / (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) -
              1))) := by ring
    rw [hrew]
    have hprod := mul_le_mul hrad hdec (div_nonneg (norm_nonneg _) hsr.le) (Real.sqrt_nonneg _)
    have hcos_nn : 0 ≤ Real.cos φ ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    have := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg
      (sq_nonneg (Real.sin φ)) hcos_nn))
    linarith
  have hint_le : (∫ φ in (0 : ℝ)..φm, F φ) ≤ C * wallisW 0 (n - 1) := by
    have h1 := intervalIntegral.integral_mono_on hφm_pos.le (hF_cont.intervalIntegrable (μ :=
      volume))
      (hG_cont.intervalIntegrable 0 φm) hFG
    have h2 : (∫ φ in (0 : ℝ)..φm, G φ) ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), G φ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hG_cont.intervalIntegrable (μ := volume) 0 φm)
        (hG_cont.intervalIntegrable (μ := volume) φm (Real.pi / 2))
      have hrem : 0 ≤ ∫ φ in φm..(Real.pi / 2), G φ :=
        intervalIntegral.integral_nonneg hφm_lt.le fun φ _ => by
          dsimp only [G]
          have hcos_nn : 0 ≤ Real.cos φ ^ (2 * n) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
          exact mul_nonneg hC_nn (mul_nonneg (sq_nonneg _) hcos_nn)
      linarith
    have h3 : (∫ φ in (0 : ℝ)..(Real.pi / 2), G φ) = C * wallisW 0 n := by
      dsimp only [G]; rw [intervalIntegral.integral_const_mul]; rfl
    have hw_le : wallisW 0 n ≤ wallisW 0 (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by lia : 1 ≤ n)
      rw [show 1 + m = m + 1 by lia, Nat.add_sub_cancel]
      have hrec := wallisW_succ_right 0 m
      simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
      nlinarith only [hrec, wallisW_pos 0 m]
    exact le_trans (le_trans h1 h2) (by rw [h3]; exact mul_le_mul_of_nonneg_left hw_le hC_nn)
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (mul_nonneg (div_nonneg (fs_pos σ).le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      Real.pi_pos.le) (fu_pos σ).le))
      (pow_nonneg (inv_nonneg.mpr (fr1_pos σ).le) n))
  refine le_trans hmul ?_
  apply le_of_eq
  dsimp only [C]; unfold fM0 alphaCoeff
  have hpi := Real.pi_pos.ne'; have hfu := (fu_pos σ).ne'
  have hfg := (norm_pos_iff.mpr (fg_zc_ne_zero σ)).ne'
  have hR := (fR_pos σ).ne'; have hr1 := (fr1_pos σ).ne'
  rw [div_pow, inv_pow, inv_pow]
  field_simp [hpi, hfu, hfg, hR, hr1, hsr1.ne']

/-- Combined two-cut normalized remainder bound for `b132 n (-fu σ)` around `mmain n σ`. -/
theorem b132_sub_Mmain_bound {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |(b132 n).eval (-fu σ) - mmain n σ| ≤
      (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((1 / 2 : ℝ) *
          (fA σ * jbeta n 1 2 + fQ σ * jbeta n 2 2 +
           (fA σ) ^ 2 * jbeta n 2 4 + 2 * fA σ * fQ σ * jbeta n 3 4 +
           (fQ σ) ^ 2 * jbeta n 4 4) +
          (fR σ / fr1 σ) ^ n *
            (if σ < 0 then (2 * (n : ℝ) - 1) * fKA σ + fKB σ else fM0 σ / 2)) := by
  rw [b132_eval_neg_eq_two_cut (by lia : 1 ≤ n) σ, show icpx n σ + ireal n σ - mmain n σ =
    (icpx n σ - mmain n σ) + ireal n σ by ring]
  refine le_trans (abs_add_le _ _) ?_
  have hc := icpx_rem_bound hn σ
  by_cases hσ : σ < 0
  · simp only [hσ, ↓reduceIte]
    linarith [ireal_bound_neg hn σ]
  · simp only [hσ, ↓reduceIte]
    linarith [ireal_bound_pos hn (le_of_not_gt hσ)]

/-! ### 3. `jbeta` Monotonicity, `exp` Antitone Closure & Elementary Trig Bridges -/

/-- `jbeta n k p` is antitone in `n ≥ N1` whenever `3 * p < 2 * k * (N1 + 1)`. -/
theorem jbeta_anti_n {N1 n k p : ℕ} (hN1 : 1 ≤ N1) (hn : N1 ≤ n)
    (hnp : k + 1 ≤ N1 + p) (hcond : 3 * p < 2 * k * (N1 + 1)) :
    jbeta n k p ≤ jbeta N1 k p := by
  induction hn with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : N1 ≤ m := hm
    have hlt := jbeta_succ_lt (n := m) (k := k) (p := p) (by lia) (by lia) (by nlinarith)
    exact le_trans hlt.le ih

/-- `n^k * jbeta n k p` is monotone increasing in `n` for ALL `1 ≤ n` and `1 ≤ k ≤ p`. -/
theorem pow_mul_Jbeta_succ_ge {n k p : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkp : k ≤ p) :
    (n : ℝ) ^ k * jbeta n k p ≤ ((n + 1 : ℕ) : ℝ) ^ k * jbeta (n + 1) k p := by
  rw [jbeta_succ_n hn (by lia)]
  have hpos := jbeta_pos n k p
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpR : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
  have hden : 0 < (2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  suffices hrat : (n : ℝ) ^ k * ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1)) ≤
      ((n + 1 : ℕ) : ℝ) ^ k * ((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ) + 2)) by
    have h1 : (n : ℝ) ^ k ≤ ((n + 1 : ℕ) : ℝ) ^ k *
        (((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ) + 2)) /
          ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1))) := by
      rw [← mul_div_assoc, le_div_iff₀ hden]; exact hrat
    have := mul_le_mul_of_nonneg_right h1 hpos.le
    linarith
  have hbern : (n : ℝ) ^ k + (k : ℝ) * (n : ℝ) ^ (k - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
    have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by
      push_cast; field_simp [(by linarith : (n : ℝ) ≠ 0)]
    rw [h1, mul_pow]
    have hb := one_add_mul_le_pow (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ))] : (-2
      : ℝ) ≤ (n : ℝ)⁻¹) k
    have h2 := mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) k)
    have hrew : (n : ℝ) ^ k * (1 + (k : ℝ) * (n : ℝ)⁻¹) = (n : ℝ) ^ k + (k : ℝ) * (n : ℝ) ^ (k - 1)
      := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left, show 1 + r = r + 1 by lia, pow_succ']
      field_simp [(by linarith : (n : ℝ) ≠ 0)]
    linarith
  have hnp : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, show 1 + r = r + 1 by lia, pow_succ']
  have hpow_pos : 0 < (n : ℝ) ^ (k - 1) := pow_pos (by linarith) _
  have hfac_pos : 0 < (2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ) + 2) :=
    mul_pos (by linarith) (by linarith)
  have hstep1 := mul_le_mul_of_nonneg_right hbern hfac_pos.le
  refine le_trans ?_ hstep1
  rw [hnp]
  have hdiff : 0 ≤ ((n : ℝ) + (k : ℝ)) * ((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n :
    ℝ) + 2)) -
      (n : ℝ) * ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1)) := by
    have halg : ((n : ℝ) + (k : ℝ)) * ((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ)
      + 2)) -
        (n : ℝ) * ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1)) =
        4 * (n : ℝ) * ((p : ℝ) - (k : ℝ)) * (k : ℝ) + 6 * (n : ℝ) * ((p : ℝ) - (k : ℝ)) +
        4 * (k : ℝ) * ((p : ℝ) - (k : ℝ)) + 2 * (k : ℝ) * (2 * (n : ℝ) - 1) := by ring
    rw [halg]
    have hpk : 0 ≤ (p : ℝ) - (k : ℝ) := by linarith
    have ht1 : 0 ≤ 4 * (n : ℝ) * ((p : ℝ) - (k : ℝ)) * (k : ℝ) := by positivity
    have ht2 : 0 ≤ 6 * (n : ℝ) * ((p : ℝ) - (k : ℝ)) := by positivity
    have ht3 : 0 ≤ 4 * (k : ℝ) * ((p : ℝ) - (k : ℝ)) := by positivity
    have ht4 : 0 ≤ 2 * (k : ℝ) * (2 * (n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have := mul_nonneg hpow_pos.le hdiff
  linarith

/-- Monotonicity of `n^k * jbeta n k p` on `[n, N2]`. -/
theorem pow_mul_Jbeta_mono_n {n N2 k p : ℕ} (hn : 1 ≤ n) (hN2 : n ≤ N2)
    (hk : 1 ≤ k) (hkp : k ≤ p) :
    (n : ℝ) ^ k * jbeta n k p ≤ (N2 : ℝ) ^ k * jbeta N2 k p := by
  induction hN2 with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : n ≤ m := hm
    exact le_trans ih (pow_mul_Jbeta_succ_ge (by lia) hk hkp)

/-- `jbeta n k p` is antitone in `p` (`jbeta n k (p+1) ≤ jbeta n k p`). -/
theorem jbeta_anti_p {n k p q : ℕ} (hnp : k + 1 ≤ n + p) (hpq : p ≤ q) :
    jbeta n k q ≤ jbeta n k p := by
  induction hpq with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : p ≤ m := hm
    have hstep := jbeta_step_p (n := n) (k := k) (p := m) (by lia)
    have hle : jbeta n k (m + 1) ≤ jbeta n k m := by
      have hp := jbeta_pos n k m
      have h1 : (2 * (n : ℝ) + 2 * (m : ℝ) - 2 * (k : ℝ) - 1) ≤ 2 * (n : ℝ) + 2 * (m : ℝ) + 2 := by
        linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      nlinarith only [hstep, hp, h1, show (0 : ℝ) < 2 * (n : ℝ) + 2 * (m : ℝ) + 2 by positivity]
    exact le_trans hle ih

/-- Asymptotic upper limits `C_k = (2k+1)!! / 2^k` for `n^k * jbeta n k p` (`k = 1..5`, `p ≥ k`). -/
theorem pow_mul_Jbeta_le_C1 {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) :
    (n : ℝ) ^ 1 * jbeta n 1 p ≤ 3 / 2 := by
  have h1 := jbeta_anti_p (n := n) (k := 1) (p := 1) (q := p) (by lia) hp
  have h2 := jbeta_step_k (n := n) (k := 0) (p := 0) (by lia)
  rw [jbeta_zero_zero] at h2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, pow_one] at h2 ⊢
  nlinarith only [h1, h2, hnR, jbeta_pos n 1 1]

theorem pow_mul_Jbeta_le_C2 {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    (n : ℝ) ^ 2 * jbeta n 2 p ≤ 15 / 4 := by
  have h1 := jbeta_anti_p (n := n) (k := 2) (p := 2) (q := p) (by lia) hp
  have h2 := jbeta_step_k (n := n) (k := 1) (p := 1) (by lia)
  have h3 := pow_mul_Jbeta_le_C1 (n := n) (p := 1) hn le_rfl
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [Nat.cast_one, mul_one, pow_one] at h2 h3
  have hj2 : (2 * (n : ℝ) + 4) * jbeta n 2 2 = 5 * jbeta n 1 1 := by linarith
  have hmul : (n : ℝ) * ((2 * (n : ℝ) + 4) * jbeta n 2 2) = 5 * ((n : ℝ) * jbeta n 1 1) := by
    rw [hj2]; ring
  nlinarith only [h1, hmul, h3, hnR, jbeta_pos n 2 2]

theorem pow_mul_Jbeta_le_C3 {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    (n : ℝ) ^ 3 * jbeta n 3 p ≤ 105 / 8 := by
  have h1 := jbeta_anti_p (n := n) (k := 3) (p := 3) (q := p) (by lia) hp
  have h2 := jbeta_step_k (n := n) (k := 2) (p := 2) (by lia)
  have h3 := pow_mul_Jbeta_le_C2 (n := n) (p := 2) hn le_rfl
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hj3 : (2 * (n : ℝ) + 6) * jbeta n 3 3 = 7 * jbeta n 2 2 := by
    simp only [Nat.cast_ofNat] at h2; linarith
  have hmul : (n : ℝ) ^ 2 * ((2 * (n : ℝ) + 6) * jbeta n 3 3) = 7 * ((n : ℝ) ^ 2 * jbeta n 2 2) :=
    by
    rw [hj3]; ring
  have h3' : (n : ℝ) ^ 3 * jbeta n 3 3 ≤ 105 / 8 := by
    have hp2 : 0 < (n : ℝ) ^ 2 := by positivity
    nlinarith only [hmul, h3, hnR, jbeta_pos n 3 3, hp2]
  have hp3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left h1 hp3) h3'

theorem pow_mul_Jbeta_le_C4 {n p : ℕ} (hn : 2 ≤ n) (hp : 4 ≤ p) :
    (n : ℝ) ^ 4 * jbeta n 4 p ≤ 945 / 16 := by
  have h1 := jbeta_anti_p (n := n) (k := 4) (p := 4) (q := p) (by lia) hp
  have h2 := jbeta_step_k (n := n) (k := 3) (p := 3) (by lia)
  have h3 := pow_mul_Jbeta_le_C3 (n := n) (p := 3) hn le_rfl
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hj4 : (2 * (n : ℝ) + 8) * jbeta n 4 4 = 9 * jbeta n 3 3 := by
    simp only [Nat.cast_ofNat] at h2; linarith
  have hmul : (n : ℝ) ^ 3 * ((2 * (n : ℝ) + 8) * jbeta n 4 4) = 9 * ((n : ℝ) ^ 3 * jbeta n 3 3) :=
    by
    rw [hj4]; ring
  have h4' : (n : ℝ) ^ 4 * jbeta n 4 4 ≤ 945 / 16 := by
    have hp3 : 0 < (n : ℝ) ^ 3 := by positivity
    nlinarith only [hmul, h3, hnR, jbeta_pos n 4 4, hp3]
  have hp4 : 0 ≤ (n : ℝ) ^ 4 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left h1 hp4) h4'

theorem pow_mul_Jbeta_le_C5 {n p : ℕ} (hn : 2 ≤ n) (hp : 5 ≤ p) :
    (n : ℝ) ^ 5 * jbeta n 5 p ≤ 10395 / 32 := by
  have h1 := jbeta_anti_p (n := n) (k := 5) (p := 5) (q := p) (by lia) hp
  have h2 := jbeta_step_k (n := n) (k := 4) (p := 4) (by lia)
  have h3 := pow_mul_Jbeta_le_C4 (n := n) (p := 4) hn le_rfl
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hj5 : (2 * (n : ℝ) + 10) * jbeta n 5 5 = 11 * jbeta n 4 4 := by
    simp only [Nat.cast_ofNat] at h2; linarith
  have hmul : (n : ℝ) ^ 4 * ((2 * (n : ℝ) + 10) * jbeta n 5 5) = 11 * ((n : ℝ) ^ 4 * jbeta n 4 4) :=
    by
    rw [hj5]; ring
  have h5' : (n : ℝ) ^ 5 * jbeta n 5 5 ≤ 10395 / 32 := by
    have hp4 : 0 < (n : ℝ) ^ 4 := by positivity
    nlinarith only [hmul, h3, hnR, jbeta_pos n 5 5, hp4]
  have hp5 : 0 ≤ (n : ℝ) ^ 5 := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left h1 hp5) h5'

/-- Exponential contraction `(1 - x)^n ≤ exp(-n x)` for `x ≤ 1`. -/
theorem one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpow := pow_le_pow_left₀ (by linarith) h1 n
  rw [← Real.exp_nat_mul] at hpow
  simpa [mul_neg, neg_mul] using hpow

/-- 1-line `Real.add_one_le_exp` monotonicity: `exp(-g S) * (a S + b)` is antitone on `S ≥ S0`
    whenever `g * (a S0 + b) ≥ a` and `a S0 + b ≥ 0`. -/
theorem exp_mul_lin_anti {g a b S0 S : ℝ} (hS0 : 0 ≤ a * S0 + b)
    (hS : S0 ≤ S) (hcond : a ≤ g * (a * S0 + b)) :
    Real.exp (-g * S) * (a * S + b) ≤ Real.exp (-g * S0) * (a * S0 + b) := by
  have h1 : 1 + g * (S - S0) ≤ Real.exp (g * (S - S0)) := by
    linarith [Real.add_one_le_exp (g * (S - S0))]
  have h2 : a * S + b ≤ (a * S0 + b) * (1 + g * (S - S0)) := by
    have hdiff : 0 ≤ S - S0 := by linarith
    nlinarith only [hcond, hdiff]
  have h3 : a * S + b ≤ (a * S0 + b) * Real.exp (g * (S - S0)) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 hS0)
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-g * S)).le
  have hexp : Real.exp (-g * S) * Real.exp (g * (S - S0)) = Real.exp (-g * S0) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-g * S) * (a * S + b)
      ≤ Real.exp (-g * S) * ((a * S0 + b) * Real.exp (g * (S - S0))) := h4
    _ = Real.exp (-g * S) * Real.exp (g * (S - S0)) * (a * S0 + b) := by ring
    _ = Real.exp (-g * S0) * (a * S0 + b) := by rw [hexp]

/-- Elementary cosine lower bound `1 - t²/2 ≤ cos t` for `t ≥ 0`. -/
theorem cos_ge_one_sub_half_sq {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hsin_le : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := by
    intro u hu
    let H : ℝ → ℝ := fun v => v - Real.sin v
    have hdH : ∀ v ∈ Set.Icc (0 : ℝ) u, HasDerivAt H (1 - Real.cos v) v := fun v _ =>
      (hasDerivAt_id v).sub (Real.hasDerivAt_sin v)
    have hmonoH : MonotoneOn H (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun v hv => (hdH v hv).continuousAt.continuousWithinAt)
        (fun v hv => by rw [interior_Icc] at hv; exact (hdH v (Set.Ioo_subset_Icc_self
          hv)).differentiableAt.differentiableWithinAt)
        (fun v hv => by
          rw [interior_Icc] at hv
          rw [(hdH v (Set.Ioo_subset_Icc_self hv)).deriv]
          linarith [Real.cos_le_one v])
    have := hmonoH ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp only [H] at this; rw [Real.sin_zero] at this; linarith
  let F : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt F (u - Real.sin u) u := fun u _ => by
    have h1' := Real.hasDerivAt_cos u
    have h2' : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
      have hp := (hasDerivAt_pow 2 u).div_const 2
      have hs := (hasDerivAt_const u (1 : ℝ)).sub hp
      refine hs.congr_deriv ?_; norm_num
    exact (h1'.sub h2').congr_deriv (by ring)
  have hmono : MonotoneOn F (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; exact (hd u (Set.Ioo_subset_Icc_self
        hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hd u (Set.Ioo_subset_Icc_self hu)).deriv]
        linarith [hsin_le u hu.1.le])
  have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [F] at this; rw [Real.cos_zero] at this; linarith

/-- Elementary sine lower bound `x - x³/6 ≤ sin x` for `x ≥ 0`. -/
theorem sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let G : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt G (Real.cos u - (1 - u ^ 2 / 2)) u := fun u _ => by
    have h1' := Real.hasDerivAt_sin u
    have h2' : HasDerivAt (fun v : ℝ => v - v ^ 3 / 6) (1 - u ^ 2 / 2) u := by
      have hp := (hasDerivAt_pow 3 u).div_const 6
      have hs := (hasDerivAt_id u).sub hp
      refine hs.congr_deriv ?_; norm_num; ring
    exact h1'.sub h2'
  have hmono : MonotoneOn G (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; exact (hd u (Set.Ioo_subset_Icc_self
        hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu
        rw [(hd u (Set.Ioo_subset_Icc_self hu)).deriv]
        linarith [cos_ge_one_sub_half_sq hu.1.le])
  have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [G] at this; rw [Real.sin_zero] at this; linarith

theorem sin_ge_998 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 95 / 1000) :
    (998 / 1000 : ℝ) * x ≤ Real.sin x := by
  have h := sin_ge_sub_cube hx0
  have h2 : x ^ 3 / 6 ≤ (2 / 1000 : ℝ) * x := by
    have hsq : x ^ 2 ≤ (95 / 1000 : ℝ) ^ 2 := by nlinarith only [hx0, hx1]
    nlinarith only [hx0, hsq]
  linarith

theorem sin_ge_98 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 32 / 100) :
    (98 / 100 : ℝ) * x ≤ Real.sin x := by
  have h := sin_ge_sub_cube hx0
  have h2 : x ^ 3 / 6 ≤ (2 / 100 : ℝ) * x := by
    have hsq : x ^ 2 ≤ (32 / 100 : ℝ) ^ 2 := by nlinarith only [hx0, hx1]
    nlinarith only [hx0, hsq]
  linarith

/-! ### 4. Continuity of `fpsi`, `sSup`/`sInf` Phase Fences, Exact `jbeta` & Main Theorem 1A (`n ≥
60`) -/

/-- Exact closed-form rational formulas for `jbeta n k p` (`n ≥ 2`). -/
theorem jbeta_1_1 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 1 1 = 3 / (2 * (n : ℝ) + 2) := by
  have h := jbeta_step_k (n := n) (k := 0) (p := 0) (by lia)
  rw [jbeta_zero_zero] at h; simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, mul_one] at h
  rw [eq_div_iff (by positivity : (2 * (n : ℝ) + 2) ≠ 0)]; linarith

theorem jbeta_1_2 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 1 2 = 3 * (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4)) := by
  have h := jbeta_step_p (n := n) (k := 1) (p := 1) (by lia)
  rw [jbeta_1_1 hn] at h; simp only [Nat.cast_one, mul_one] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  have h1 : (2 * (n : ℝ) + 4) * jbeta n 1 2 = (2 * (n : ℝ) - 1) * (3 / (2 * (n : ℝ) + 2)) := by
    linarith
  have := congrArg (· * (2 * (n : ℝ) + 2)) h1
  field_simp [hd1] at this; linarith

theorem jbeta_2_2 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 2 2 = 15 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4)) := by
  have h := jbeta_step_k (n := n) (k := 1) (p := 1) (by lia)
  rw [jbeta_1_1 hn] at h; simp only [Nat.cast_one, mul_one] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  have h1 : (2 * (n : ℝ) + 4) * jbeta n 2 2 = 5 * (3 / (2 * (n : ℝ) + 2)) := by linarith
  have := congrArg (· * (2 * (n : ℝ) + 2)) h1
  field_simp [hd1] at this; linarith

theorem jbeta_2_3 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 2 3 = 15 * (2 * (n : ℝ) - 1) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6)) := by
  have h := jbeta_step_p (n := n) (k := 2) (p := 2) (by lia)
  rw [jbeta_2_2 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)]
  have h1 : (2 * (n : ℝ) + 6) * jbeta n 2 3 =
      (2 * (n : ℝ) - 1) * (15 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4))) := by linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4))) h1
  field_simp [hd1, hd2] at this; linarith

theorem jbeta_2_4 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 2 4 = 15 * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) * (2 * (n : ℝ) + 8)) := by
  have h := jbeta_step_p (n := n) (k := 2) (p := 3) (by lia)
  rw [jbeta_2_3 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  have hd4 : (2 * (n : ℝ) + 8) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4)]
  have h1 : (2 * (n : ℝ) + 8) * jbeta n 2 4 =
      (2 * (n : ℝ) + 1) * (15 * (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n
        : ℝ) + 6))) := by linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6))) h1
  field_simp [hd1, hd2, hd3] at this; linarith

theorem jbeta_3_3 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 3 3 = 105 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6)) := by
  have h := jbeta_step_k (n := n) (k := 2) (p := 2) (by lia)
  rw [jbeta_2_2 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)]
  have h1 : (2 * (n : ℝ) + 6) * jbeta n 3 3 =
      7 * (15 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4))) := by linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4))) h1
  field_simp [hd1, hd2] at this; linarith

theorem jbeta_3_4 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 3 4 = 105 * (2 * (n : ℝ) - 1) /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) * (2 * (n : ℝ) + 8)) := by
  have h := jbeta_step_p (n := n) (k := 3) (p := 3) (by lia)
  rw [jbeta_3_3 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  have hd4 : (2 * (n : ℝ) + 8) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4)]
  have h1 : (2 * (n : ℝ) + 8) * jbeta n 3 4 =
      (2 * (n : ℝ) - 1) * (105 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6))) := by
        linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6))) h1
  field_simp [hd1, hd2, hd3] at this; linarith

theorem jbeta_4_4 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 4 4 = 945 /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) * (2 * (n : ℝ) + 8)) := by
  have h := jbeta_step_k (n := n) (k := 3) (p := 3) (by lia)
  rw [jbeta_3_3 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  have hd4 : (2 * (n : ℝ) + 8) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4)]
  have h1 : (2 * (n : ℝ) + 8) * jbeta n 4 4 =
      9 * (105 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6))) := by linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6))) h1
  field_simp [hd1, hd2, hd3] at this; linarith

/-- Exponential upper bound `exp(-x) ≤ (∑_{i < m} x^i / i!)⁻¹` for `x ≥ 0`. -/
theorem exp_neg_le_of_sum {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-x) ≤ (∑ i ∈ Finset.range m, x ^ i / (i.factorial : ℝ))⁻¹ := by
  rw [Real.exp_neg]
  have hsum_pos : 0 < ∑ i ∈ Finset.range m, x ^ i / (i.factorial : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by lia)
    have hle := Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) h0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
    linarith
  exact inv_anti₀ hsum_pos (Real.sum_le_exp_of_nonneg hx m)

/-- Normalized two-cut error envelope `e_B(n, σ)`. -/
noncomputable def eB (n : ℕ) (σ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (fA σ * jbeta n 1 2 + fQ σ * jbeta n 2 2 +
     (fA σ) ^ 2 * jbeta n 2 4 + 2 * fA σ * fQ σ * jbeta n 3 4 +
     (fQ σ) ^ 2 * jbeta n 4 4) +
  (fR σ / fr1 σ) ^ n *
    (if σ < 0 then (2 * (n : ℝ) - 1) * fKA σ + fKB σ else fM0 σ / 2)

theorem b132_sub_Mmain_le_eB {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |(b132 n).eval (-fu σ) - mmain n σ| ≤
      (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) * eB n σ :=
  b132_sub_Mmain_bound hn σ

theorem fA_nonneg (σ : ℝ) : 0 ≤ fA σ := by
  unfold fA; split_ifs <;> positivity

theorem fQ_nonneg (σ : ℝ) : 0 ≤ fQ σ := by
  unfold fQ; split_ifs <;> positivity

theorem fKA_nonneg (σ : ℝ) : 0 ≤ fKA σ := by
  unfold fKA; exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fu_pos σ).le) (norm_nonneg _)) (fr1_pos
      σ).le)

theorem fKB_nonneg (σ : ℝ) : 0 ≤ fKB σ := by
  unfold fKB; exact div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (fu_pos σ).le) (norm_nonneg _))

theorem fM0_nonneg (σ : ℝ) : 0 ≤ fM0 σ := by
  unfold fM0
  have hsr1 : 0 < fs σ * fr1 σ - 1 := by
    have h1 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
    rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h1; linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (fs_pos σ).le (Real.sqrt_nonneg _)) (norm_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fu_pos σ).le) (norm_nonneg _)) hsr1.le)

/-- Reusable antitone `eB` envelope on Regimes L & ML (`σ < 0`, `S = n sin θ ≥ S_lo`). -/
theorem eB_le_antitone_L {n N1 : ℕ} {σ S_lo A_c Q2_c Q1_c KA_c KB_c g_lo J12 J24 C22 C34 C44 : ℝ}
    (hN1 : 2 ≤ N1) (hn : N1 ≤ n) (hσ : σ < 0)
    (hS0 : 0 < S_lo) (hS : S_lo ≤ (n : ℝ) * Real.sin (fth σ))
    (hA : fA σ ≤ A_c) (hQ : fQ σ ≤ Q2_c / (Real.sin (fth σ)) ^ 2 + Q1_c / Real.sin (fth σ))
    (hKA : fKA σ ≤ KA_c * Real.sin (fth σ)) (hKB : fKB σ ≤ KB_c)
    (hg : g_lo * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ)
    (hAc : 0 ≤ A_c) (hQ2 : 0 ≤ Q2_c) (hQ1 : 0 ≤ Q1_c) (hKAc : 0 ≤ KA_c) (hKBc : 0 ≤ KB_c)
    (hJ12 : jbeta n 1 2 ≤ J12) (hJ24 : jbeta n 2 4 ≤ J24)
    (hC22 : (n : ℝ) ^ 2 * jbeta n 2 2 ≤ C22)
    (hC34 : (n : ℝ) ^ 3 * jbeta n 3 4 ≤ C34)
    (hC44 : (n : ℝ) ^ 4 * jbeta n 4 4 ≤ C44)
    (hexp_cond : 2 * KA_c ≤ g_lo * (2 * KA_c * S_lo + KB_c)) :
    eB n σ ≤
      (1 / 2 : ℝ) * (A_c * J12 + C22 * (Q2_c / S_lo ^ 2 + Q1_c / ((N1 : ℝ) * S_lo)) +
        A_c ^ 2 * J24 + 2 * A_c * C34 * (Q2_c / S_lo ^ 2 + Q1_c / ((N1 : ℝ) * S_lo)) / (N1 : ℝ) +
        C44 * (Q2_c / S_lo ^ 2 + Q1_c / ((N1 : ℝ) * S_lo)) ^ 2) +
      Real.exp (-g_lo * S_lo) * (2 * KA_c * S_lo + KB_c) := by
  unfold eB; simp only [hσ, ↓reduceIte]
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by lia : 0 < N1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN1_pos hnR
  set S : ℝ := (n : ℝ) * Real.sin (fth σ)
  set qh : ℝ := Q2_c / S_lo ^ 2 + Q1_c / ((N1 : ℝ) * S_lo)
  have hS_pos : 0 < S := lt_of_lt_of_le hS0 hS
  have hqh_nn : 0 ≤ qh := add_nonneg (div_nonneg hQ2 (sq_nonneg _)) (div_nonneg hQ1 (by positivity))
  have hQ_div : fQ σ / (n : ℝ) ^ 2 ≤ qh := by
    have h1 : fQ σ / (n : ℝ) ^ 2 ≤ Q2_c / S ^ 2 + Q1_c / ((n : ℝ) * S) := by
      have hdiv := div_le_div_of_nonneg_right hQ (sq_nonneg (n : ℝ))
      refine le_trans hdiv (le_of_eq ?_)
      dsimp only [S]
      field_simp [hn_pos.ne', (sin_fth_pos σ).ne']
    have h2 : Q2_c / S ^ 2 ≤ Q2_c / S_lo ^ 2 :=
      div_le_div_of_nonneg_left hQ2 (sq_pos_of_pos hS0) (by nlinarith only [hS0, hS])
    have h3 : Q1_c / ((n : ℝ) * S) ≤ Q1_c / ((N1 : ℝ) * S_lo) :=
      div_le_div_of_nonneg_left hQ1 (mul_pos hN1_pos hS0) (mul_le_mul hnR hS hS0.le hn_pos.le)
    linarith
  have ht1 : fA σ * jbeta n 1 2 ≤ A_c * J12 :=
    mul_le_mul hA hJ12 (jbeta_pos n 1 2).le hAc
  have ht2 : fQ σ * jbeta n 2 2 ≤ C22 * qh := by
    have hrew : fQ σ * jbeta n 2 2 = ((n : ℝ) ^ 2 * jbeta n 2 2) * (fQ σ / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne']
    rw [hrew]
    exact mul_le_mul hC22 hQ_div (div_nonneg (fQ_nonneg σ) (sq_nonneg _))
      (le_trans (mul_nonneg (sq_nonneg _) (jbeta_pos n 2 2).le) hC22)
  have ht3 : (fA σ) ^ 2 * jbeta n 2 4 ≤ A_c ^ 2 * J24 :=
    mul_le_mul (by nlinarith only [hA, fA_nonneg σ, hAc]) hJ24 (jbeta_pos n 2 4).le (sq_nonneg _)
  have ht4 : 2 * fA σ * fQ σ * jbeta n 3 4 ≤ 2 * A_c * C34 * qh / (N1 : ℝ) := by
    have hrew : 2 * fA σ * fQ σ * jbeta n 3 4 =
        2 * fA σ * ((n : ℝ) ^ 3 * jbeta n 3 4) * ((fQ σ / (n : ℝ) ^ 2) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hrew]
    have hC34_nn : 0 ≤ C34 := le_trans (mul_nonneg (pow_nonneg hn_pos.le 3) (jbeta_pos n 3 4).le)
      hC34
    have hA_mul : 2 * fA σ * ((n : ℝ) ^ 3 * jbeta n 3 4) ≤ 2 * A_c * C34 :=
      mul_le_mul (by linarith) hC34 (mul_nonneg (pow_nonneg hn_pos.le 3) (jbeta_pos n 3 4).le) (by
        linarith)
    have hqn : (fQ σ / (n : ℝ) ^ 2) / (n : ℝ) ≤ qh / (N1 : ℝ) :=
      div_le_div₀ hqh_nn hQ_div hN1_pos hnR
    have hprod := mul_le_mul hA_mul hqn (div_nonneg (div_nonneg (fQ_nonneg σ) (sq_nonneg _))
      hn_pos.le) (by positivity)
    linarith [mul_div_assoc (2 * A_c * C34) qh (N1 : ℝ)]
  have ht5 : (fQ σ) ^ 2 * jbeta n 4 4 ≤ C44 * qh ^ 2 := by
    have hrew : (fQ σ) ^ 2 * jbeta n 4 4 = ((n : ℝ) ^ 4 * jbeta n 4 4) * (fQ σ / (n : ℝ) ^ 2) ^ 2 :=
      by
      field_simp [hn_pos.ne']
    rw [hrew]
    have hC44_nn : 0 ≤ C44 := le_trans (mul_nonneg (pow_nonneg hn_pos.le 4) (jbeta_pos n 4 4).le)
      hC44
    have hq2 : (fQ σ / (n : ℝ) ^ 2) ^ 2 ≤ qh ^ 2 := by
      have := div_nonneg (fQ_nonneg σ) (sq_nonneg (n : ℝ))
      nlinarith only [hQ_div, this, hqh_nn]
    exact mul_le_mul hC44 hq2 (sq_nonneg _) hC44_nn
  have hreal : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤
      Real.exp (-g_lo * S_lo) * (2 * KA_c * S_lo + KB_c) := by
    have hrr : fR σ / fr1 σ ≤ 1 - g_lo * Real.sin (fth σ) := by linarith
    have hrr_nn : 0 ≤ fR σ / fr1 σ := div_nonneg (fR_pos σ).le (fr1_pos σ).le
    have hpow : (fR σ / fr1 σ) ^ n ≤ Real.exp (-g_lo * S) := by
      have h1 := pow_le_pow_left₀ hrr_nn hrr n
      have h2 := one_sub_pow_le_exp (by linarith : g_lo * Real.sin (fth σ) ≤ 1) n
      have harg : -(n : ℝ) * (g_lo * Real.sin (fth σ)) = -g_lo * S := by dsimp only [S]; ring
      rw [harg] at h2; exact le_trans h1 h2
    have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by lia : 2 ≤ n)
      linarith
    have hlin : (2 * (n : ℝ) - 1) * fKA σ + fKB σ ≤ 2 * KA_c * S + KB_c := by
      have h1 : (2 * (n : ℝ) - 1) * fKA σ ≤ (2 * (n : ℝ)) * (KA_c * Real.sin (fth σ)) := by
        have ha : (2 * (n : ℝ) - 1) * fKA σ ≤ (2 * (n : ℝ) - 1) * (KA_c * Real.sin (fth σ)) :=
          mul_le_mul_of_nonneg_left hKA h2n
        have hb : (2 * (n : ℝ) - 1) * (KA_c * Real.sin (fth σ)) ≤ 2 * (n : ℝ) * (KA_c * Real.sin
          (fth σ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKAc (sin_fth_pos σ).le)
        exact le_trans ha hb
      dsimp only [S]; linarith
    have hmul1 : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤
        Real.exp (-g_lo * S) * (2 * KA_c * S + KB_c) :=
      mul_le_mul hpow hlin (add_nonneg (mul_nonneg h2n (fKA_nonneg σ)) (fKB_nonneg σ))
        (Real.exp_pos _).le
    exact le_trans hmul1 (exp_mul_lin_anti (by positivity) hS hexp_cond)
  linarith

/-- Reusable constant-box `eB` envelope on `M1..M4`. -/
theorem eB_le_cbox {n : ℕ} (hn : 1 ≤ n) {σ A_c Q_c R_ub J12 J22 J24 J34 J44 : ℝ}
    (hA : fA σ ≤ A_c) (hQ : fQ σ ≤ Q_c) (hR : fR σ / fr1 σ ≤ R_ub)
    (hAc : 0 ≤ A_c) (hQc : 0 ≤ Q_c)
    (hJ12 : jbeta n 1 2 ≤ J12) (hJ22 : jbeta n 2 2 ≤ J22) (hJ24 : jbeta n 2 4 ≤ J24)
    (hJ34 : jbeta n 3 4 ≤ J34) (hJ44 : jbeta n 4 4 ≤ J44)
    {Rb : ℝ} (hreal : (if σ < 0 then (2 * (n : ℝ) - 1) * fKA σ + fKB σ else fM0 σ / 2) ≤ Rb) :
    eB n σ ≤
      (1 / 2 : ℝ) * (A_c * J12 + Q_c * J22 + A_c ^ 2 * J24 + 2 * A_c * Q_c * J34 + Q_c ^ 2 * J44) +
      R_ub ^ n * Rb := by
  unfold eB
  have h1 : fA σ * jbeta n 1 2 ≤ A_c * J12 := mul_le_mul hA hJ12 (jbeta_pos _ _ _).le hAc
  have h2 : fQ σ * jbeta n 2 2 ≤ Q_c * J22 := mul_le_mul hQ hJ22 (jbeta_pos _ _ _).le hQc
  have h3 : (fA σ) ^ 2 * jbeta n 2 4 ≤ A_c ^ 2 * J24 :=
    mul_le_mul (by nlinarith only [hA, fA_nonneg σ, hAc]) hJ24 (jbeta_pos _ _ _).le (sq_nonneg _)
  have h4 : 2 * fA σ * fQ σ * jbeta n 3 4 ≤ 2 * A_c * Q_c * J34 :=
    mul_le_mul (mul_le_mul (by linarith) hQ (fQ_nonneg σ) (by linarith)) hJ34 (jbeta_pos _ _ _).le
      (by positivity)
  have h5 : (fQ σ) ^ 2 * jbeta n 4 4 ≤ Q_c ^ 2 * J44 :=
    mul_le_mul (by nlinarith only [hQ, fQ_nonneg σ, hQc]) hJ44 (jbeta_pos _ _ _).le (sq_nonneg _)
  have hrr_nn : 0 ≤ fR σ / fr1 σ := div_nonneg (fR_pos σ).le (fr1_pos σ).le
  have hr_pow : (fR σ / fr1 σ) ^ n ≤ R_ub ^ n := pow_le_pow_left₀ hrr_nn hR n
  have hreal_nn : 0 ≤ (if σ < 0 then (2 * (n : ℝ) - 1) * fKA σ + fKB σ else fM0 σ / 2) := by
    split_ifs
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact add_nonneg (mul_nonneg (by linarith) (fKA_nonneg σ)) (fKB_nonneg σ)
    · exact div_nonneg (fM0_nonneg σ) (by norm_num)
  have h6 := mul_le_mul hr_pow hreal hreal_nn (pow_nonneg (le_trans hrr_nn hR) n)
  linarith

/-- Continuity of `fpsi` via `Complex.slitPlane` membership of all three factors and `fg σ (fzc σ)`.
-/
theorem fpsi_continuous : Continuous fpsi := by
  have htau : Continuous ftau := continuous_const.add (continuous_pow 2)
  have hc : Continuous fc := Real.continuous_sqrt.comp (((htau.pow 2).add htau).add
    continuous_const)
  have hsu : Continuous fsu := (htau.mul (Real.continuous_sqrt.comp htau)).add (continuous_id.mul
    hc)
  have hfu : Continuous fu := hsu.pow 2
  have hfs : Continuous fs := continuous_const.add hfu
  have hdr : Continuous fdr := Real.continuous_sqrt.comp (((continuous_const.mul hc).sub htau).sub
    continuous_const)
  have hdc : Continuous fdc := Real.continuous_sqrt.comp (((continuous_const.mul hc).add htau).add
    continuous_const)
  have hzcInv : Continuous fzcInv :=
    ((Complex.continuous_ofReal.comp ((continuous_const (y := (1 : ℝ))).sub (hsu.mul
      continuous_id))).add
      ((Complex.continuous_ofReal.comp (hsu.mul hdc).neg).mul (continuous_const (y :=
        Complex.I)))).congr
      fun σ => by apply Complex.ext <;> simp [fzcInv]
  have hzc : Continuous fzc := hzcInv.inv₀ fzcInv_ne_zero
  have hr1 : Continuous fr1 := (continuous_const.add (hsu.mul (continuous_id.add hdr))).inv₀
    (fun σ => (fr1_inv_pos σ).ne')
  have hr2 : Continuous fr2 := (continuous_const.add (hsu.mul (continuous_id.sub hdr))).inv₀
    (fun σ => (fr2_inv_pos σ).ne')
  have hfg_cont : Continuous (fun σ : ℝ => fg σ (fzc σ)) := by
    rw [continuous_iff_continuousAt]
    intro σ
    have hf1_c : Continuous (fun t : ℝ => 1 - fzc t / starRingEnd ℂ (fzc t)) :=
      continuous_const.sub (hzc.div (Complex.continuous_conj.comp hzc) (fun t => by simp
        [fzc_ne_zero t]))
    have hf2_c : Continuous (fun t : ℝ => 1 - fzc t / (fr1 t : ℂ)) :=
      continuous_const.sub (hzc.div (Complex.continuous_ofReal.comp hr1)
        (fun t => Complex.ofReal_ne_zero.mpr (fr1_pos t).ne'))
    have hf3_c : Continuous (fun t : ℝ => 1 - fzc t / (fr2 t : ℂ)) :=
      continuous_const.sub (hzc.div (Complex.continuous_ofReal.comp hr2)
        (fun t => Complex.ofReal_ne_zero.mpr (fr2_pos t).ne'))
    have hsp1 : 1 - fzc σ / starRingEnd ℂ (fzc σ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      have hre : (1 - fzc σ / starRingEnd ℂ (fzc σ)).re =
          2 * (fzc σ).im ^ 2 / Complex.normSq (fzc σ) := by
        rw [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_conj]
        have hnsq : Complex.normSq (fzc σ) = (fzc σ).re ^ 2 + (fzc σ).im ^ 2 := by
          rw [Complex.normSq_apply]; ring
        have hpos := (Complex.normSq_pos.mpr (fzc_ne_zero σ)).ne'
        field_simp [hpos]; linarith
      rw [hre]; exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (fzc_im_pos σ)))
        (Complex.normSq_pos.mpr (fzc_ne_zero σ))
    have hsp2 : 1 - fzc σ / (fr1 σ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; right
      rw [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (fzc_im_pos σ).ne' (fr1_pos σ).ne')
    have hsp3 : 1 - fzc σ / (fr2 σ : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; right
      rw [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (fzc_im_pos σ).ne' (fr2_pos σ).ne')
    have h1 : ContinuousAt (fun t : ℝ => (1 - fzc t / starRingEnd ℂ (fzc t)) ^ ((1 : ℂ) / 2)) σ :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ ((1 : ℂ) / 2))
        (f := fun t : ℝ => 1 - fzc t / starRingEnd ℂ (fzc t))
        (Complex.continuousAt_cpow_const_of_re_pos ((Complex.mem_slitPlane_iff.mp hsp1).imp le_of_lt
          id)
          (by norm_num : (0 : ℝ) < ((1 : ℂ) / 2).re)) hf1_c.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (1 - fzc t / (fr1 t : ℂ)) ^ ((1 : ℂ) / 2)) σ :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ ((1 : ℂ) / 2))
        (f := fun t : ℝ => 1 - fzc t / (fr1 t : ℂ))
        (Complex.continuousAt_cpow_const_of_re_pos ((Complex.mem_slitPlane_iff.mp hsp2).imp le_of_lt
          id)
          (by norm_num : (0 : ℝ) < ((1 : ℂ) / 2).re)) hf2_c.continuousAt
    have h3 : ContinuousAt (fun t : ℝ => (1 - fzc t / (fr2 t : ℂ)) ^ ((1 : ℂ) / 2)) σ :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ ((1 : ℂ) / 2))
        (f := fun t : ℝ => 1 - fzc t / (fr2 t : ℂ))
        (Complex.continuousAt_cpow_const_of_re_pos ((Complex.mem_slitPlane_iff.mp hsp3).imp le_of_lt
          id)
          (by norm_num : (0 : ℝ) < ((1 : ℂ) / 2).re)) hf3_c.continuousAt
    have hden_c : Continuous (fun t : ℝ => 2 * (fu t : ℂ) * fzc t * (1 - (fs t : ℂ) * fzc t)) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp hfu)).mul hzc).mul
        (continuous_const.sub ((Complex.continuous_ofReal.comp hfs).mul hzc))
    have hden_ne : 2 * (fu σ : ℂ) * fzc σ * (1 - (fs σ : ℂ) * fzc σ) ≠ 0 := by
      have hsz : 1 - (fs σ : ℂ) * fzc σ ≠ 0 := by
        rw [one_sub_fs_fzc_eq]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne')
          (fzc_ne_zero σ)) (fY_ne_zero σ))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne')) (fzc_ne_zero σ)) hsz
    have hdiv := ((h1.mul h2).mul h3).div hden_c.continuousAt hden_ne
    exact hdiv
  rw [continuous_iff_continuousAt]
  intro σ
  have hsp : fg σ (fzc σ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have ha := arg_fg_ray_mem σ le_rfl
    rw [Complex.ofReal_zero, add_zero, mul_one] at ha
    have hcos : 0 < Real.cos (fg σ (fzc σ)).arg :=
      Real.cos_pos_of_mem_Ioo ⟨ha.1, by linarith [Real.pi_pos, ha.2]⟩
    rw [Complex.cos_arg (fg_zc_ne_zero σ)] at hcos
    exact (div_pos_iff_of_pos_right (norm_pos_iff.mpr (fg_zc_ne_zero σ))).mp hcos
  have harg : ContinuousAt (fun t : ℝ => Complex.arg (fg t (fzc t))) σ :=
    ContinuousAt.comp (g := Complex.arg) (f := fun t : ℝ => fg t (fzc t))
      (Complex.continuousAt_arg hsp) (hfg_cont.continuousAt)
  exact harg.neg.sub continuousAt_const

/-- Oscillatory phase `Φ_n(σ) = n θ(σ) + ψ(σ)`. -/
noncomputable def fPhi (n : ℕ) (σ : ℝ) : ℝ := (n : ℝ) * fth σ + fpsi σ

theorem fPhi_continuous (n : ℕ) : Continuous (fPhi n) :=
  (continuous_const.mul fth_continuous).add fpsi_continuous

theorem fPhi_eventually_lt_zero (n : ℕ) : ∃ σ0 : ℝ, ∀ σ ≤ σ0, fPhi n σ < -(Real.pi / 4) := by
  have hlim : Tendsto (fun σ => (n : ℝ) * fth σ) atBot (nhds 0) := by
    simpa using fth_tendsto_atBot.const_mul (n : ℝ)
  have hev := (hlim.eventually (gt_mem_nhds (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)))
  rcases Filter.eventually_atBot.mp hev with ⟨σ0, hσ0⟩
  refine ⟨σ0, fun σ hσ => ?_⟩
  unfold fPhi
  linarith [hσ0 σ hσ, (fpsi_mem_Ioo σ).2]

theorem fPhi_eventually_gt_hi {n : ℕ} (hn : 2 ≤ n) :
    ∃ σ1 : ℝ, ∀ σ ≥ σ1, ((deg132 n : ℝ) - 1 / 5) * Real.pi < fPhi n σ := by
  have hlim : Tendsto (fun σ => (n : ℝ) * fth σ) atTop (nhds ((n : ℝ) * (2 * Real.pi / 3))) :=
    fth_tendsto_atTop.const_mul (n : ℝ)
  have hlt : (n : ℝ) * (2 * Real.pi / 3) - Real.pi / 10 < (n : ℝ) * (2 * Real.pi / 3) := by
    linarith [Real.pi_pos]
  rcases Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hlt)) with ⟨σ1, hσ1⟩
  refine ⟨max σ1 2, fun σ hσ => ?_⟩
  have h1 := hσ1 σ (le_trans (le_max_left _ _) hσ)
  have h2 := fpsi_gt_neg_two_pi_div_three (le_trans (le_max_right _ _) hσ)
  have hd : 3 * (deg132 n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
    have hnat : 3 * deg132 n ≤ 2 * n - 2 := by unfold deg132; lia
    have hcast : ((3 * deg132 n : ℕ) : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by lia)]; push_cast; rfl
    push_cast at hcast; linarith
  unfold fPhi
  nlinarith only [h1, h2, hd, Real.pi_pos]

/-- Rightmost crossing `fenceHi n y = sSup {σ | Φ_n(σ) ≤ y}`. -/
noncomputable def fenceHi (n : ℕ) (y : ℝ) : ℝ := sSup {σ : ℝ | fPhi n σ ≤ y}

/-- Leftmost crossing `fenceLo n y = sInf {σ | y ≤ Φ_n(σ)}`. -/
noncomputable def fenceLo (n : ℕ) (y : ℝ) : ℝ := sInf {σ : ℝ | y ≤ fPhi n σ}

theorem fPhi_fenceHi {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy1 : 0 ≤ y) (hy2 : y ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    fPhi n (fenceHi n y) = y ∧ ∀ {σ : ℝ}, fenceHi n y < σ → y < fPhi n σ := by
  set S : Set ℝ := {σ : ℝ | fPhi n σ ≤ y}
  have hne : S.Nonempty := by
    rcases fPhi_eventually_lt_zero n with ⟨σ0, hσ0⟩
    exact ⟨σ0, show fPhi n σ0 ≤ y by linarith [hσ0 σ0 le_rfl, Real.pi_pos]⟩
  have hbdd : BddAbove S := by
    rcases fPhi_eventually_gt_hi hn with ⟨σ1, hσ1⟩
    refine ⟨σ1, fun σ hσ => ?_⟩
    have hσ' : fPhi n σ ≤ y := hσ
    by_contra hgt; push Not at hgt
    have := hσ1 σ hgt.le
    linarith [show y < ((deg132 n : ℝ) - 1 / 5) * Real.pi by linarith [Real.pi_pos]]
  have hgt : ∀ {σ : ℝ}, fenceHi n y < σ → y < fPhi n σ := by
    intro σ hσ; by_contra hle; push Not at hle
    exact not_le_of_gt hσ (le_csSup hbdd hle)
  have hclosed : IsClosed S := isClosed_le (fPhi_continuous n) continuous_const
  have hmem : fenceHi n y ∈ S := hclosed.csSup_mem hne hbdd
  have hge : y ≤ fPhi n (fenceHi n y) := by
    by_contra hlt; push Not at hlt
    have hev : ∀ᶠ σ in nhds (fenceHi n y), fPhi n σ < y :=
      (fPhi_continuous n).continuousAt.eventually (gt_mem_nhds hlt)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    have hlt' := hball (y := fenceHi n y + ε / 2) (by
      rw [Real.dist_eq, show fenceHi n y + ε / 2 - fenceHi n y = ε / 2 by ring, abs_of_pos (by
        linarith)]
      linarith)
    have hgt' := hgt (by linarith : fenceHi n y < fenceHi n y + ε / 2)
    linarith
  exact ⟨le_antisymm hmem hge, hgt⟩

theorem fPhi_fenceLo {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy1 : 0 ≤ y) (hy2 : y ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    fPhi n (fenceLo n y) = y ∧ ∀ {σ : ℝ}, σ < fenceLo n y → fPhi n σ < y := by
  set S : Set ℝ := {σ : ℝ | y ≤ fPhi n σ}
  have hne : S.Nonempty := by
    rcases fPhi_eventually_gt_hi hn with ⟨σ1, hσ1⟩
    exact ⟨σ1, show y ≤ fPhi n σ1 by linarith [hσ1 σ1 le_rfl, Real.pi_pos]⟩
  have hbdd : BddBelow S := by
    rcases fPhi_eventually_lt_zero n with ⟨σ0, hσ0⟩
    refine ⟨σ0, fun σ hσ => ?_⟩
    have hσ' : y ≤ fPhi n σ := hσ
    by_contra hlt; push Not at hlt
    have := hσ0 σ hlt.le
    linarith [Real.pi_pos]
  have hlt : ∀ {σ : ℝ}, σ < fenceLo n y → fPhi n σ < y := by
    intro σ hσ; by_contra hge; push Not at hge
    exact not_le_of_gt hσ (csInf_le hbdd hge)
  have hclosed : IsClosed S := isClosed_le continuous_const (fPhi_continuous n)
  have hmem : fenceLo n y ∈ S := hclosed.csInf_mem hne hbdd
  have hle : fPhi n (fenceLo n y) ≤ y := by
    by_contra hgt; push Not at hgt
    have hev : ∀ᶠ σ in nhds (fenceLo n y), y < fPhi n σ :=
      (fPhi_continuous n).continuousAt.eventually (lt_mem_nhds hgt)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    have hgt' := hball (y := fenceLo n y - ε / 2) (by
      rw [Real.dist_eq, show fenceLo n y - ε / 2 - fenceLo n y = -(ε / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith)
    have hlt' := hlt (by linarith : fenceLo n y - ε / 2 < fenceLo n y)
    linarith
  exact ⟨le_antisymm hle hmem, hlt⟩

theorem fenceLo_le_fenceHi {n : ℕ} (hn : 2 ≤ n) {y : ℝ}
    (hy1 : 0 ≤ y) (hy2 : y ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    fenceLo n y ≤ fenceHi n y := by
  by_contra hlt; push Not at hlt
  have h1 := (fPhi_fenceHi hn hy1 hy2).2 hlt
  have h2 := (fPhi_fenceLo hn hy1 hy2).1
  linarith

/-- Derivative-free strict separation of consecutive fence intervals via `osc(ψ) < π/2`. -/
theorem fenceHi_lt_fenceLo {n : ℕ} (hn : 2 ≤ n) {y1 y2 : ℝ}
    (hy1a : 0 ≤ y1) (hy1b : y1 ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi)
    (hy2a : 0 ≤ y2) (hy2b : y2 ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi)
    (hgap : y1 + Real.pi / 2 ≤ y2) :
    fenceHi n y1 < fenceLo n y2 := by
  by_contra hle; push Not at hle
  have h1 := (fPhi_fenceHi hn hy1a hy1b).1
  have h2 := (fPhi_fenceLo hn hy2a hy2b).1
  have hth : fth (fenceLo n y2) ≤ fth (fenceHi n y1) := fth_strictMono.monotone hle
  have hpsi1 := fpsi_mem_Ioo (fenceHi n y1)
  have hpsi2 := fpsi_mem_Ioo (fenceLo n y2)
  unfold fPhi at h1 h2
  nlinarith only [h1, h2, hth, hpsi1.1, hpsi2.2, hgap, show (0 : ℝ) ≤ (n : ℝ) by positivity]

private theorem jbeta_ge60_caps {n : ℕ} (hn : 60 ≤ n) :
    jbeta n 1 2 ≤ 24 / 1000 ∧ jbeta n 2 2 ≤ 1 / 1000 ∧ jbeta n 2 4 ≤ 1 / 1000 ∧
    jbeta n 3 4 ≤ 6 / 100000 ∧ jbeta n 4 4 ≤ 4 / 1000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_1_2 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_2 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_4 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_3_4 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_4_4 (by lia)]; norm_num

private theorem exp_caps_ge60 :
    Real.exp (-(5 / 2 : ℝ)) ≤ 1 / 12 ∧ Real.exp (-1 : ℝ) ≤ 2 / 5 ∧ Real.exp (-7 : ℝ) ≤ 1 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (exp_neg_le_of_sum (by norm_num : (0 : ℝ) ≤ 5 / 2) (m := 10) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans (exp_neg_le_of_sum (by norm_num : (0 : ℝ) ≤ 1) (m := 6) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans (exp_neg_le_of_sum (by norm_num : (0 : ℝ) ≤ 7) (m := 6) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem eB_lt_55_cboxes {n : ℕ} (hn : 60 ≤ n) {σ : ℝ} (h1 : -(3 / 2 : ℝ) ≤ σ) (h2 : σ ≤ 2) :
    eB n σ < 55 / 100 := by
  rcases jbeta_ge60_caps hn with ⟨hJ12, hJ22, hJ24, hJ34, hJ44⟩
  have hexp7 := exp_caps_ge60.2.2
  have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_cap : ∀ (r : ℝ), r ≤ 878 / 1000 → 0 ≤ r → r ^ n ≤ Real.exp (-(1 - r) * (n : ℝ)) := fun r
    hr _ => by
    have h := one_sub_pow_le_exp (x := 1 - r) (by linarith) n
    have heq1 : (1 - (1 - r)) = r := by ring
    have heq2 : -(n : ℝ) * (1 - r) = -(1 - r) * (n : ℝ) := by ring
    rwa [heq1, heq2] at h
  by_cases hM1 : σ ≤ -(1 / 2 : ℝ)
  · rcases boxM1_bounds h1 hM1 with ⟨hA, hQ, hKA, hKB, _, hrh, _, _, _, _⟩
    have hrb : (868 / 1000 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100) ≤ 26 / 100 :=
      by
      have hp := hpow_cap (868 / 1000) (by norm_num) (by norm_num)
      have h3 := mul_le_mul hp (by linarith : (2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100 ≤ (42 /
        100 : ℝ) * (n : ℝ) + 31 / 100)
        (by linarith) (Real.exp_pos _).le
      have h4 := exp_mul_lin_anti (g := 1 - 868 / 1000) (a := 42 / 100) (b := 31 / 100) (S0 := 60)
        (by norm_num) hnR (by norm_num)
      have h5 : Real.exp (-(1 - 868 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr (by
        norm_num)) hexp7
      have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (42 / 100 : ℝ) * 60 + 31 /
        100)
      linarith
    have heb := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
      hJ34 hJ44
      (Rb := (2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100)
      (by simp only [show σ < 0 by linarith, ↓reduceIte]; nlinarith only [hKA, hKB, hnR])
    norm_num at heb hrb ⊢; linarith
  · by_cases hM2 : σ < 0
    · rcases boxM2_bounds (le_of_not_ge hM1) hM2.le with ⟨hA, hQ, hKA, hKB, _, hrh, _, _, _, _⟩
      have hrb : (702 / 1000 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100) ≤ 40 / 100
        := by
        have hp := hpow_cap (702 / 1000) (by norm_num) (by norm_num)
        have h3 := mul_le_mul hp (by linarith : (2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100 ≤ (60
          / 100 : ℝ) * (n : ℝ) + 31 / 100)
          (by linarith) (Real.exp_pos _).le
        have h4 := exp_mul_lin_anti (g := 1 - 702 / 1000) (a := 60 / 100) (b := 31 / 100) (S0 := 60)
          (by norm_num) hnR (by norm_num)
        have h5 : Real.exp (-(1 - 702 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr
          (by norm_num)) hexp7
        have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (60 / 100 : ℝ) * 60 + 31 /
          100)
        linarith
      have heb := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
        hJ34 hJ44
        (Rb := (2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100)
        (by simp only [hM2, ↓reduceIte]; nlinarith only [hKA, hKB, hnR])
      norm_num at heb hrb ⊢; linarith
    · by_cases hM3 : σ ≤ 1
      · rcases boxM3_bounds (le_of_not_gt hM2) hM3 with ⟨hA, hQ, hM0, _, hrh, _, _, _, _⟩
        have hrb : (750 / 1000 : ℝ) ^ n * (185 / 100 : ℝ) ≤ 2 / 100 := by
          have hp := hpow_cap (750 / 1000) (by norm_num) (by norm_num)
          have h5 : Real.exp (-(1 - 750 / 1000 : ℝ) * (n : ℝ)) ≤ 1 / 100 := le_trans
            (Real.exp_le_exp.mpr (by linarith)) hexp7
          nlinarith only [hp, h5]
        have heb := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
          hJ34 hJ44
          (Rb := 185 / 100) (by simp only [hM2, ↓reduceIte]; exact hM0)
        norm_num at heb hrb ⊢; linarith
      · rcases boxM4_bounds (le_of_not_ge hM3) h2 with ⟨hA, hQ, hM0, _, hrh, _, _, _, _⟩
        have hrb : (878 / 1000 : ℝ) ^ n * (70 / 100 : ℝ) ≤ 1 / 100 := by
          have hp := hpow_cap (878 / 1000) le_rfl (by norm_num)
          have h5 : Real.exp (-(1 - 878 / 1000 : ℝ) * (n : ℝ)) ≤ 1 / 100 := le_trans
            (Real.exp_le_exp.mpr (by linarith)) hexp7
          nlinarith only [hp, h5]
        have heb := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
          hJ34 hJ44
          (Rb := 70 / 100) (by simp only [hM2, ↓reduceIte]; exact hM0)
        norm_num at heb hrb ⊢; linarith

/-- Pure-envelope bound `eB n σ < 55 / 100` for ALL `n ≥ 60` and ALL `σ` with
    `π ≤ fPhi n σ ≤ (deg132 n - 3/10) * π`. -/
theorem eB_lt_55_100_on_phase {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (hlo : Real.pi ≤ fPhi n σ) (hhi : fPhi n σ ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    eB n σ < 55 / 100 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  rcases jbeta_ge60_caps hn with ⟨hJ12, hJ22, hJ24, hJ34, hJ44⟩
  rcases exp_caps_ge60 with ⟨hexp52, hexp1, _⟩
  by_cases hL : σ ≤ -3
  · rcases regimeL_bounds hL with ⟨hA, hQ, hKA, hKB, hgl, _, _, hsle⟩
    have hth_lo : (3 / 2 : ℝ) * Real.pi < (n : ℝ) * fth σ := by
      unfold fPhi at hlo; linarith [(fpsi_mem_Ioo σ).2]
    have hth_lt95 : fth σ ≤ 95 / 1000 := by
      by_contra hgt; push Not at hgt
      have hsin95 : (94 / 1000 : ℝ) ≤ Real.sin (95 / 1000) := by
        linarith [sin_ge_998 (by norm_num : (0 : ℝ) ≤ 95 / 1000) le_rfl]
      have hth_lt_pi2 : fth σ ≤ Real.pi / 2 := by
        have hc0 : 0 < Real.cos (fth (-3)) := by
          have := boxM1_bounds (σ := -(3 / 2 : ℝ)) le_rfl (by norm_num)
          have hma := fth_mem_Ioo (-3); have hmb := fth_mem_Ioo (-(3 / 2 : ℝ))
          have hanti := Real.strictAntiOn_cos.antitoneOn
            ⟨hma.1.le, by linarith [hma.2, Real.pi_pos]⟩ ⟨hmb.1.le, by linarith [hmb.2,
              Real.pi_pos]⟩
            (fth_strictMono.monotone (by norm_num : (-3 : ℝ) ≤ -(3 / 2 : ℝ)))
          linarith [this.2.2.2.2.2.2.2.2.1]
        have hma := fth_mem_Ioo σ; have hmb := fth_mem_Ioo (-3)
        have hanti := Real.strictAntiOn_cos.antitoneOn
          ⟨hma.1.le, by linarith [hma.2, Real.pi_pos]⟩ ⟨hmb.1.le, by linarith [hmb.2, Real.pi_pos]⟩
          (fth_strictMono.monotone hL)
        by_contra hpi2; push Not at hpi2
        linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hpi2 (by linarith [hma.2, Real.pi_pos])]
      have hmono := Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [(fth_mem_Ioo σ).1, Real.pi_pos], hth_lt_pi2⟩ hgt.le
      linarith
    have hS : (47 / 10 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ) := by
      have h1 := mul_le_mul_of_nonneg_left (sin_ge_998 (fth_mem_Ioo σ).1.le hth_lt95)
        (by positivity : (0 : ℝ) ≤ (n : ℝ))
      nlinarith only [h1, hth_lo, hpi_lo]
    have heb := eB_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 47 /
      10)
      hS hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hJ12 hJ24 (pow_mul_Jbeta_le_C2 (by lia) le_rfl)
      (pow_mul_Jbeta_le_C3 (by lia) (by lia)) (pow_mul_Jbeta_le_C4 (by lia) le_rfl) (by norm_num)
    have hexp_le : Real.exp (-(535 / 1000 : ℝ) * (47 / 10 : ℝ)) ≤ 1 / 12 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) hexp52
    have := mul_le_mul_of_nonneg_right hexp_le (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) * (47 /
      10 : ℝ) + 31 / 100)
    norm_num at heb this ⊢; linarith
  · by_cases hML : σ ≤ -(3 / 2 : ℝ)
    · rcases regimeML_bounds (le_of_not_ge hL) hML with ⟨hA, hQ, hKA, hKB, hgl, _, hslo, _⟩
      have hS : (519 / 100 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ) := by
        have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hnR, hslo]
      have heb := eB_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 519
        / 100)
        hS hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hJ12 hJ24 (pow_mul_Jbeta_le_C2 (by lia) le_rfl)
        (pow_mul_Jbeta_le_C3 (by lia) (by lia)) (pow_mul_Jbeta_le_C4 (by lia) le_rfl) (by norm_num)
      have hexp_le : Real.exp (-(500 / 1000 : ℝ) * (519 / 100 : ℝ)) ≤ 1 / 12 :=
        le_trans (Real.exp_le_exp.mpr (by norm_num)) hexp52
      have := mul_le_mul_of_nonneg_right hexp_le (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) * (519
        / 100 : ℝ) + 31 / 100)
      norm_num at heb this ⊢; linarith
    · by_cases hM : σ ≤ 2
      · exact eB_lt_55_cboxes hn (le_of_not_ge hML) hM
      · have hσ2 : 2 ≤ σ := le_of_not_ge hM
        rcases regimeR_bounds hσ2 with ⟨hA, hQ, hM0, hgap, _, _, _⟩
        have hd : 3 * (deg132 n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
          have hnat : 3 * deg132 n ≤ 2 * n - 2 := by unfold deg132; lia
          have hcast : ((3 * deg132 n : ℕ) : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          have hsub : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
            rw [Nat.cast_sub (by lia)]; push_cast; rfl
          push_cast at hcast; linarith
        have hdel_lo : (3 / 10 : ℝ) * Real.pi < (n : ℝ) * (2 * Real.pi / 3 - fth σ) := by
          have hpsi := fpsi_gt_neg_two_pi_div_three hσ2
          unfold fPhi at hhi; nlinarith only [hhi, hpsi, hd, Real.pi_pos]
        have hSd : (9 / 10 : ℝ) ≤ (n : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) := by
          have hdel_pos : 0 < 2 * Real.pi / 3 - fth σ := by linarith [(fth_mem_Ioo σ).2]
          by_cases hsmall : 2 * Real.pi / 3 - fth σ ≤ 32 / 100
          · have h1 := mul_le_mul_of_nonneg_left (sin_ge_98 hdel_pos.le hsmall) (by positivity : (0
            : ℝ) ≤ (n : ℝ))
            nlinarith only [h1, hdel_lo, hpi_lo]
          · have hdel_lt_pi2 : 2 * Real.pi / 3 - fth σ ≤ Real.pi / 2 := by
              have hcos_neg : Real.cos (fth σ) < 0 := by
                have h2 := boxM4_bounds (σ := 2) (by norm_num) le_rfl
                have hma := fth_mem_Ioo 2; have hmb := fth_mem_Ioo σ
                have hanti := Real.strictAntiOn_cos.antitoneOn
                  ⟨hma.1.le, by linarith [hma.2, Real.pi_pos]⟩ ⟨hmb.1.le, by linarith [hmb.2,
                    Real.pi_pos]⟩
                  (fth_strictMono.monotone hσ2)
                linarith [h2.2.2.2.2.2.2.2.2]
              have hth_gt : Real.pi / 2 < fth σ := by
                by_contra hle; push Not at hle
                linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [(fth_mem_Ioo σ).1, Real.pi_pos],
                  hle⟩]
              linarith
            have hsin32 : (3 / 10 : ℝ) ≤ Real.sin (2 * Real.pi / 3 - fth σ) := by
              have h1 := sin_ge_98 (by norm_num : (0 : ℝ) ≤ 32 / 100) le_rfl
              have hmono := Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                ⟨by linarith [hdel_pos, Real.pi_pos], hdel_lt_pi2⟩ (le_of_not_ge hsmall)
              linarith
            have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith only [hnR, hsin32]
        have hrr_pow : (fR σ / fr1 σ) ^ n ≤ 2 / 5 := by
          have hrr_pos : 0 < fR σ / fr1 σ := div_pos (fR_pos σ) (fr1_pos σ)
          have hrr : fR σ / fr1 σ ≤ 1 - (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) := by
            linarith
          have h1 := pow_le_pow_left₀ hrr_pos.le hrr n
          have h2 := one_sub_pow_le_exp (by linarith : (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 -
            fth σ) ≤ 1) n
          have h3 : -(n : ℝ) * ((132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ)) ≤ -1 := by
            nlinarith only [hSd]
          exact le_trans (le_trans h1 h2) (le_trans (Real.exp_le_exp.mpr h3) hexp1)
        have heb : eB n σ ≤
            (1 / 2 : ℝ) * ((315 / 100 : ℝ) * (24 / 1000) + (920 / 100 : ℝ) * (1 / 1000) +
              (315 / 100 : ℝ) ^ 2 * (1 / 1000) + 2 * (315 / 100 : ℝ) * (920 / 100 : ℝ) * (6 /
                100000) +
              (920 / 100 : ℝ) ^ 2 * (4 / 1000000)) + (2 / 5 : ℝ) * (58 / 100 : ℝ) := by
          unfold eB; simp only [show ¬(σ < 0) by linarith, ↓reduceIte]
          have h1 := mul_le_mul hA hJ12 (jbeta_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 315 / 100)
          have h2 := mul_le_mul hQ hJ22 (jbeta_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 920 / 100)
          have h3 := mul_le_mul (by nlinarith only [hA, fA_nonneg σ] : (fA σ) ^ 2 ≤ (315 / 100 : ℝ)
            ^ 2)
            hJ24 (jbeta_pos _ _ _).le (by norm_num)
          have h4 := mul_le_mul (mul_le_mul (by linarith : 2 * fA σ ≤ 2 * (315 / 100 : ℝ)) hQ
            (fQ_nonneg σ) (by norm_num))
            hJ34 (jbeta_pos _ _ _).le (by norm_num)
          have h5 := mul_le_mul (by nlinarith only [hQ, fQ_nonneg σ] : (fQ σ) ^ 2 ≤ (920 / 100 : ℝ)
            ^ 2)
            hJ44 (jbeta_pos _ _ _).le (by norm_num)
          have h6 := mul_le_mul hrr_pow hM0 (div_nonneg (fM0_nonneg σ) (by norm_num)) (by norm_num)
          linarith
        norm_num at heb ⊢; linarith

/-- Sign of `b132 n (-fu σ)` at any fence with `fPhi n σ = j * π` (`1 ≤ j ≤ deg132 n - 1`). -/
theorem b132_fence_sign_int {n j : ℕ} (hn : 60 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ deg132 n - 1)
    {σ : ℝ} (hΦ : fPhi n σ = (j : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ j * (b132 n).eval (-fu σ) := by
  have hd : 38 ≤ deg132 n := by unfold deg132; lia
  have hlo : Real.pi ≤ fPhi n σ := by
    rw [hΦ]; have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith only [hjR, Real.pi_pos]
  have hhi : fPhi n σ ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi := by
    rw [hΦ]
    have hjR : (j : ℝ) ≤ (deg132 n : ℝ) - 1 := by
      have : j + 1 ≤ deg132 n := by lia
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (deg132 n : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    nlinarith only [hjR, Real.pi_pos]
  have heb := eB_lt_55_100_on_phase hn hlo hhi
  have herr := b132_sub_Mmain_le_eB (by lia : 2 ≤ n) σ
  set Amp : ℝ := 2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖
  have hAmp : 0 < Amp := mul_pos (mul_pos (mul_pos (by norm_num) (alphaCoeff_pos n))
    (pow_pos (inv_pos.mpr (fR_pos σ)) n)) (norm_pos_iff.mpr (fg_zc_ne_zero σ))
  have hM : mmain n σ = Amp * (-1 : ℝ) ^ j := by
    unfold mmain; change Amp * Real.cos (fPhi n σ) = _
    rw [hΦ, Real.cos_nat_mul_pi]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have habs : |(-1 : ℝ) ^ j * (b132 n).eval (-fu σ) - Amp| ≤ Amp * eB n σ := by
    have hrew : (-1 : ℝ) ^ j * (b132 n).eval (-fu σ) - Amp =
        (-1 : ℝ) ^ j * ((b132 n).eval (-fu σ) - mmain n σ) := by
      rw [hM, mul_sub, mul_left_comm, ← sq, hsq, mul_one]
    rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact herr
  have hlb := (abs_le.mp habs).1
  nlinarith only [hlb, heb, hAmp]

/-- Sign of `b132 n (-fu σ)` at the right fence `fPhi n σ = (deg132 n - 3/10) * π`. -/
theorem b132_fence_sign_hi {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (hΦ : fPhi n σ = ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    0 < (-1 : ℝ) ^ deg132 n * (b132 n).eval (-fu σ) := by
  have hd : 38 ≤ deg132 n := by unfold deg132; lia
  have hdR : (38 : ℝ) ≤ (deg132 n : ℝ) := by exact_mod_cast hd
  have hlo : Real.pi ≤ fPhi n σ := by rw [hΦ]; nlinarith only [hdR, Real.pi_pos]
  have heb := eB_lt_55_100_on_phase hn hlo (le_of_eq hΦ)
  have herr := b132_sub_Mmain_le_eB (by lia : 2 ≤ n) σ
  set Amp : ℝ := 2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖
  have hAmp : 0 < Amp := mul_pos (mul_pos (mul_pos (by norm_num) (alphaCoeff_pos n))
    (pow_pos (inv_pos.mpr (fR_pos σ)) n)) (norm_pos_iff.mpr (fg_zc_ne_zero σ))
  have hcos_eq : Real.cos (fPhi n σ) = (-1 : ℝ) ^ deg132 n * Real.cos (3 / 10 * Real.pi) := by
    rw [hΦ, show ((deg132 n : ℝ) - 3 / 10) * Real.pi = (deg132 n : ℝ) * Real.pi - 3 / 10 * Real.pi
      by ring,
      Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero]
  have hcos_lb : (55 / 100 : ℝ) < Real.cos (3 / 10 * Real.pi) := by
    have h1 := cos_ge_one_sub_half_sq (by linarith [Real.pi_pos] : 0 ≤ 3 / 10 * Real.pi)
    have hpi := Real.pi_lt_d4
    nlinarith only [h1, hpi, Real.pi_pos]
  have hM : mmain n σ = Amp * ((-1 : ℝ) ^ deg132 n * Real.cos (3 / 10 * Real.pi)) := by
    unfold mmain; change Amp * Real.cos (fPhi n σ) = _; rw [hcos_eq]
  have hsq : ((-1 : ℝ) ^ deg132 n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have habs : |(-1 : ℝ) ^ deg132 n * (b132 n).eval (-fu σ) - Amp * Real.cos (3 / 10 * Real.pi)| ≤
      Amp * eB n σ := by
    have hrew : (-1 : ℝ) ^ deg132 n * (b132 n).eval (-fu σ) - Amp * Real.cos (3 / 10 * Real.pi) =
        (-1 : ℝ) ^ deg132 n * ((b132 n).eval (-fu σ) - mmain n σ) := by
      rw [hM, mul_sub, show (-1 : ℝ) ^ deg132 n * (Amp * ((-1 : ℝ) ^ deg132 n * Real.cos (3 / 10 *
        Real.pi))) =
        (((-1 : ℝ) ^ deg132 n) ^ 2) * (Amp * Real.cos (3 / 10 * Real.pi)) by ring, hsq, one_mul]
    rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact herr
  have hlb := (abs_le.mp habs).1
  nlinarith only [hlb, heb, hcos_lb, hAmp]

/-- Two `StrictMono` enumerations of the `natDegree` roots of a nonzero polynomial are identical. -/
theorem strictMono_roots_unique {P : Polynomial ℝ} (hP : P ≠ 0)
    {r1 r2 : Fin P.natDegree → ℝ} (hm1 : StrictMono r1) (hm2 : StrictMono r2)
    (hr1 : ∀ i, P.eval (r1 i) = 0) (hr2 : ∀ i, P.eval (r2 i) = 0) :
    r1 = r2 := by
  classical
  have hsub : ∀ r : Fin P.natDegree → ℝ, StrictMono r → (∀ i, P.eval (r i) = 0) →
      Finset.univ.image r = P.roots.toFinset := by
    intro r hm hr
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hr i))
    · have h1 : (Finset.univ.image r).card = P.natDegree := by
        rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
      have h2 : P.roots.toFinset.card ≤ P.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
      lia
  have heq : Finset.univ.image r1 = Finset.univ.image r2 := by
    rw [hsub r1 hm1 hr1, hsub r2 hm2 hr2]
  have hmem : ∀ i, ∃ j, r1 i = r2 j := fun i => by
    have : r1 i ∈ Finset.univ.image r2 := heq ▸ Finset.mem_image_of_mem r1 (Finset.mem_univ i)
    rcases Finset.mem_image.mp this with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  have hmem' : ∀ j, ∃ i, r2 j = r1 i := fun j => by
    have : r2 j ∈ Finset.univ.image r1 := heq.symm ▸ Finset.mem_image_of_mem r2 (Finset.mem_univ j)
    rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  funext i
  have hnat : ∀ k : ℕ, (hk : k < P.natDegree) → r1 ⟨k, hk⟩ = r2 ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases hmem ⟨k, hk⟩ with ⟨j, hj⟩
      rcases hmem' ⟨k, hk⟩ with ⟨i', hi'⟩
      have hj_ge : k ≤ j.val := by
        by_contra hlt; push Not at hlt
        have heq_j := ih j.val hlt j.isLt
        have hlt_r := hm1 (Fin.mk_lt_mk.mpr hlt : (⟨j.val, j.isLt⟩ : Fin P.natDegree) < ⟨k, hk⟩)
        rw [heq_j] at hlt_r; linarith
      have hi'_ge : k ≤ i'.val := by
        by_contra hlt; push Not at hlt
        have heq_i := ih i'.val hlt i'.isLt
        have hlt_r := hm2 (Fin.mk_lt_mk.mpr hlt : (⟨i'.val, i'.isLt⟩ : Fin P.natDegree) < ⟨k, hk⟩)
        rw [← heq_i] at hlt_r; linarith
      have h1 : r2 ⟨k, hk⟩ ≤ r2 j := hm2.monotone (Fin.mk_le_mk.mpr hj_ge)
      have h2 : r1 ⟨k, hk⟩ ≤ r1 i' := hm1.monotone (Fin.mk_le_mk.mpr hi'_ge)
      linarith
  exact hnat i.val i.isLt

/-- **Main Theorem 1A for `n ≥ 60` + Complete Phase Trapping (used by `BigDescentInterlacing`):**
    Every `b132 n` (`n ≥ 60`) has `d_n = deg132 n` simple strictly negative roots, and EVERY
    `StrictMono` enumeration `rf` of its roots has `rf i = -fu σ_i` trapped strictly in
    `((d_n - i - 1) π, (d_n - i) π)` (for `i < d_n - 1`) and `(-∞, π)` (for `i = d_n - 1`),
    with `fPhi n σ_i < (d_n - 3/10) π` globally. -/
theorem b132_roots_phase_trap_of_ge_60 {n : ℕ} (hn : 60 ≤ n) :
    HasSimpleNegativeRoots (b132 n) ∧
    (∀ rf : Fin (b132 n).natDegree → ℝ, StrictMono rf → (∀ i, (b132 n).eval (rf i) = 0) →
      ∀ i : Fin (b132 n).natDegree, ∃ σ : ℝ, rf i = -fu σ ∧
        (if i.val + 1 = (b132 n).natDegree then fPhi n σ < Real.pi
         else ((((b132 n).natDegree - i.val - 1 : ℕ) : ℝ) * Real.pi < fPhi n σ ∧
               fPhi n σ < (((b132 n).natDegree - i.val : ℕ) : ℝ) * Real.pi)) ∧
        fPhi n σ < (((b132 n).natDegree : ℝ) - 3 / 10) * Real.pi) := by
  have hd_eq : (b132 n).natDegree = deg132 n := b132_natDegree n
  set d : ℕ := deg132 n
  have hd_ge : 38 ≤ d := by dsimp only [d]; unfold deg132; lia
  have hdR_ge : (38 : ℝ) ≤ (deg132 n : ℝ) := by exact_mod_cast hd_ge
  have hy2_nn : 0 ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi := by nlinarith only [hdR_ge, Real.pi_pos]
  have hhi_y : ∀ j : ℕ, j ≤ d - 1 → (j : ℝ) * Real.pi ≤ ((d : ℝ) - 3 / 10) * Real.pi := by
    intro j hj
    have hjR : (j : ℝ) ≤ (d : ℝ) - 1 := by
      have : j + 1 ≤ d := by lia
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    nlinarith only [hjR, Real.pi_pos]
  have hroot_first : ∃ σ : ℝ, σ < fenceLo n Real.pi ∧ (b132 n).eval (-fu σ) = 0 := by
    have hfl := fPhi_fenceLo (by lia : 2 ≤ n) Real.pi_pos.le (by simpa using hhi_y 1 (by lia))
    have hneg : (b132 n).eval (-fu (fenceLo n Real.pi)) < 0 := by
      have hs := b132_fence_sign_int hn le_rfl (by lia) (by simpa using hfl.1)
      simp only [pow_one, neg_mul, one_mul, neg_pos] at hs; exact hs
    have hpos : 0 < (b132 n).eval 0 := by
      rw [b132_eval_zero n (by lia)]; exact_mod_cast (by lia : 0 < n)
    rcases exists_root_Ioo_of_sign_change (neg_lt_zero.mpr (fu_pos (fenceLo n Real.pi)))
      (mul_neg_of_neg_of_pos hneg hpos) with ⟨r, hr, hBr⟩
    rcases fu_surj (neg_pos.mpr hr.2) with ⟨σ, hσ⟩
    refine ⟨σ, ?_, by rw [hσ, neg_neg]; exact hBr⟩
    by_contra hge; push Not at hge
    have := fu_strictMono.monotone hge
    linarith [hr.1]
  have hroot_mid : ∀ j : ℕ, 2 ≤ j → j ≤ d - 1 →
      ∃ σ : ℝ, fenceHi n (((j - 1 : ℕ) : ℝ) * Real.pi) < σ ∧ σ < fenceLo n ((j : ℝ) * Real.pi) ∧
        (b132 n).eval (-fu σ) = 0 := by
    intro j hj2 hjd
    set y1 : ℝ := ((j - 1 : ℕ) : ℝ) * Real.pi
    set y2 : ℝ := (j : ℝ) * Real.pi
    have hy1_le : y1 ≤ ((d : ℝ) - 3 / 10) * Real.pi := hhi_y (j - 1) (by lia)
    have hy2_le : y2 ≤ ((d : ℝ) - 3 / 10) * Real.pi := hhi_y j hjd
    have hgap : y1 + Real.pi / 2 ≤ y2 := by
      dsimp only [y1, y2]
      have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by lia)]; push_cast; rfl
      rw [hsub]; linarith [Real.pi_pos]
    have hlt := fenceHi_lt_fenceLo (by lia) (by positivity) hy1_le (by positivity) hy2_le hgap
    have hs1 := b132_fence_sign_int hn (by lia : 1 ≤ j - 1) (by lia)
      (fPhi_fenceHi (by lia) (by positivity) hy1_le).1
    have hs2 := b132_fence_sign_int hn (by lia : 1 ≤ j) hjd
      (fPhi_fenceLo (by lia) (by positivity) hy2_le).1
    have hprod : (b132 n).eval (-fu (fenceHi n y1)) * (b132 n).eval (-fu (fenceLo n y2)) < 0 := by
      have hexp : j = (j - 1) + 1 := by lia
      rw [hexp, pow_succ] at hs2
      have hsq : ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hp := mul_pos hs1 hs2
      nlinarith only [hp, hsq]
    have hult : -fu (fenceLo n y2) < -fu (fenceHi n y1) := neg_lt_neg (fu_strictMono hlt)
    rcases exists_root_Ioo_of_sign_change hult (by linarith) with ⟨r, hr, hBr⟩
    have hr_neg : r < 0 := lt_trans hr.2 (neg_lt_zero.mpr (fu_pos _))
    rcases fu_surj (neg_pos.mpr hr_neg) with ⟨σ, hσ⟩
    refine ⟨σ, ?_, ?_, by rw [hσ, neg_neg]; exact hBr⟩
    · by_contra hle; push Not at hle; linarith [fu_strictMono.monotone hle, hr.2]
    · by_contra hge; push Not at hge; linarith [fu_strictMono.monotone hge, hr.1]
  have hroot_last : ∃ σ : ℝ,
      fenceHi n (((d - 1 : ℕ) : ℝ) * Real.pi) < σ ∧ σ < fenceLo n (((d : ℝ) - 3 / 10) * Real.pi) ∧
      (b132 n).eval (-fu σ) = 0 := by
    set y1 : ℝ := ((d - 1 : ℕ) : ℝ) * Real.pi
    set y2 : ℝ := ((d : ℝ) - 3 / 10) * Real.pi
    have hy1_le : y1 ≤ y2 := hhi_y (d - 1) le_rfl
    have hgap : y1 + Real.pi / 2 ≤ y2 := by
      dsimp only [y1, y2]
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by lia)]; push_cast; rfl
      rw [hsub]; linarith [Real.pi_pos]
    have hlt := fenceHi_lt_fenceLo (by lia) (by positivity) hy1_le hy2_nn le_rfl hgap
    have hs1 := b132_fence_sign_int hn (by lia : 1 ≤ d - 1) le_rfl
      (fPhi_fenceHi (by lia) (by positivity) hy1_le).1
    have hs2 := b132_fence_sign_hi hn (fPhi_fenceLo (by lia) hy2_nn le_rfl).1
    have hprod : (b132 n).eval (-fu (fenceHi n y1)) * (b132 n).eval (-fu (fenceLo n y2)) < 0 := by
      have hexp : deg132 n = (d - 1) + 1 := by dsimp only [d]; lia
      rw [hexp, pow_succ] at hs2
      have hsq : ((-1 : ℝ) ^ (d - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hp := mul_pos hs1 hs2
      nlinarith only [hp, hsq]
    have hult : -fu (fenceLo n y2) < -fu (fenceHi n y1) := neg_lt_neg (fu_strictMono hlt)
    rcases exists_root_Ioo_of_sign_change hult (by linarith) with ⟨r, hr, hBr⟩
    have hr_neg : r < 0 := lt_trans hr.2 (neg_lt_zero.mpr (fu_pos _))
    rcases fu_surj (neg_pos.mpr hr_neg) with ⟨σ, hσ⟩
    refine ⟨σ, ?_, ?_, by rw [hσ, neg_neg]; exact hBr⟩
    · by_contra hle; push Not at hle; linarith [fu_strictMono.monotone hle, hr.2]
    · by_contra hge; push Not at hge; linarith [fu_strictMono.monotone hge, hr.1]
  -- Assemble the `d` roots indexed by `j ∈ {1, ..., d}` in increasing order of `σ`
  let sigOf : (j : ℕ) → 1 ≤ j → j ≤ d → ℝ := fun j hj1 hjd =>
    if hj_eq1 : j = 1 then Classical.choose hroot_first
    else if hj_last : j = d then Classical.choose hroot_last
    else Classical.choose (hroot_mid j (by lia) (by lia))
  have hsig_eval : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d), (b132 n).eval (-fu (sigOf j hj1 hjd)) = 0
    := by
    intro j hj1 hjd; dsimp only [sigOf]; split_ifs
    · exact (Classical.choose_spec hroot_first).2
    · exact (Classical.choose_spec hroot_last).2.2
    · exact (Classical.choose_spec (hroot_mid j (by lia) (by lia))).2.2
  have hsig_lt_lo : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d - 1),
      sigOf j hj1 (by lia) < fenceLo n ((j : ℝ) * Real.pi) := by
    intro j hj1 hjd; dsimp only [sigOf]; split_ifs with h1 h2
    · subst h1; simpa using (Classical.choose_spec hroot_first).1
    · lia
    · exact (Classical.choose_spec (hroot_mid j (by lia) hjd)).2.1
  have hsig_gt_hi : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjd : j ≤ d),
      fenceHi n (((j - 1 : ℕ) : ℝ) * Real.pi) < sigOf j (by lia) hjd := by
    intro j hj2 hjd; dsimp only [sigOf]; split_ifs with h1 h2
    · lia
    · subst h2; exact (Classical.choose_spec hroot_last).1
    · exact (Classical.choose_spec (hroot_mid j hj2 (by lia))).1
  have hsig_lt_hi : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d),
      sigOf j hj1 hjd < fenceLo n (((d : ℝ) - 3 / 10) * Real.pi) := by
    intro j hj1 hjd
    by_cases hjd' : j = d
    · subst hjd'; dsimp only [sigOf]
      simp only [show ¬(d = 1) by lia]
      exact (Classical.choose_spec hroot_last).2.1
    · have h1 := hsig_lt_lo j hj1 (by lia)
      have h2 := fenceLo_le_fenceHi (by lia : 2 ≤ n) (by positivity) (hhi_y j (by lia))
      have hgap : (j : ℝ) * Real.pi + Real.pi / 2 ≤ ((d : ℝ) - 3 / 10) * Real.pi := by
        have : j + 1 ≤ d := by lia
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        push_cast at hcast; nlinarith only [hcast, Real.pi_pos]
      have h3 := fenceHi_lt_fenceLo (by lia) (by positivity) (hhi_y j (by lia)) hy2_nn le_rfl hgap
      linarith
  have hsig_mono : ∀ (j1 j2 : ℕ) (h1a : 1 ≤ j1) (h1b : j1 ≤ d) (h2a : 1 ≤ j2) (h2b : j2 ≤ d),
      j1 < j2 → sigOf j1 h1a h1b < sigOf j2 h2a h2b := by
    have hstep : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjd : j + 1 ≤ d),
        sigOf j hj1 (by lia) < sigOf (j + 1) (by lia) hjd := by
      intro j hj1 hjd
      have h1 := hsig_lt_lo j hj1 (by lia)
      have h2 := fenceLo_le_fenceHi (by lia : 2 ≤ n) (by positivity) (hhi_y j (by lia))
      have h3 := hsig_gt_hi (j + 1) (by lia) hjd
      simp only [Nat.add_sub_cancel] at h3
      linarith
    intro j1 j2 h1a h1b h2a h2b hlt
    induction j2 with
    | zero => lia
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact hstep j1 h1a h2b
      · exact lt_trans (ih (by lia) (by lia) hlt') (hstep k (by lia) h2b)
  let r0 : Fin (b132 n).natDegree → ℝ := fun i =>
    -fu (sigOf (d - i.val) (by lia) (by lia))
  have hr0_mono : StrictMono r0 := by
    intro a b hab
    dsimp only [r0]
    exact neg_lt_neg (fu_strictMono (hsig_mono (d - b.val) (d - a.val) (by lia) (by lia)
      (by lia) (by lia) (by lia)))
  have hr0_prop : ∀ i : Fin (b132 n).natDegree, r0 i < 0 ∧ (b132 n).eval (r0 i) = 0 := fun i =>
    ⟨neg_lt_zero.mpr (fu_pos _), hsig_eval (d - i.val) (by lia) (by lia)⟩
  have hlc : 0 < (b132 n).leadingCoeff := b132_leadingCoeff_pos n
  have hP0 : b132 n ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  refine ⟨⟨hlc, r0, hr0_mono, hr0_prop⟩, fun rf hrf_mono hrf_eval i => ?_⟩
  have hrf_eq : rf = r0 := strictMono_roots_unique hP0 hrf_mono hr0_mono hrf_eval (fun k =>
    (hr0_prop k).2)
  rw [hrf_eq]
  refine ⟨sigOf (d - i.val) (by lia) (by lia), rfl, ?_, ?_⟩
  · split_ifs with hlast
    · have hj1 : d - i.val = 1 := by lia
      have hlt := hsig_lt_lo (d - i.val) (by lia) (by lia)
      have hPhi_lt := (fPhi_fenceLo (by lia) (by positivity) (hhi_y (d - i.val) (by lia))).2 hlt
      have hrhs : ((d - i.val : ℕ) : ℝ) * Real.pi = Real.pi := by rw [hj1, Nat.cast_one, one_mul]
      linarith
    · have hj2 : 2 ≤ d - i.val := by lia
      have hgt := hsig_gt_hi (d - i.val) hj2 (by lia)
      have hPhi_gt := (fPhi_fenceHi (by lia) (by positivity) (hhi_y (d - i.val - 1) (by lia))).2 hgt
      refine ⟨by simpa [hd_eq] using hPhi_gt, ?_⟩
      by_cases hjd : d - i.val = d
      · have hlt := hsig_lt_hi (d - i.val) (by lia) (by lia)
        have hPhi_lt := (fPhi_fenceLo (by lia) hy2_nn le_rfl).2 hlt
        have hEq : (b132 n).natDegree - i.val = deg132 n := by lia
        rw [hEq]; linarith [Real.pi_pos]
      · have hlt := hsig_lt_lo (d - i.val) (by lia) (by lia)
        have hPhi_lt := (fPhi_fenceLo (by lia) (by positivity) (hhi_y (d - i.val) (by lia))).2 hlt
        simpa [hd_eq] using hPhi_lt
  · have hlt := hsig_lt_hi (d - i.val) (by lia) (by lia)
    have hPhi_lt := (fPhi_fenceLo (by lia) hy2_nn le_rfl).2 hlt
    simpa [hd_eq] using hPhi_lt

/-- **Main Theorem 1A for `n ≥ 60`:** `b132 n` has simple strictly negative roots for all `n ≥ 60`.
-/
theorem b132_hasSimpleNegativeRoots_of_ge_60 {n : ℕ} (hn : 60 ≤ n) :
    HasSimpleNegativeRoots (b132 n) :=
  (b132_roots_phase_trap_of_ge_60 hn).1

end RealRooted.BigDescents132.Lee
