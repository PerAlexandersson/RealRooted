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

public import RealRooted.CombinatorialExamples.BigDescents132.Ferrari
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Phase for big-descents polynomials

Continuous principal branches, phase ranges, and endpoint limits.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology

/-! ### 1. Pure-`Int` Case-1 Discriminant Certificates -/

/-- Computable Case-1 discriminant predicate checking `G_{7/2}(r_1) > 0` and `G_{1/3}(r_2) > 0`. -/
def case1DiscCheckZ (S : ℕ) (B : FerrariZBox) : Bool :=
  let one := ZIv.const S 1
  let sig := B.sigIv; let su := B.suIv; let dr := B.drIv; let dc := B.dcIv
  let A := one.sub (su.mul S sig)
  let wa := one.add (su.sq S)
  let w1 := one.add (su.mul S (sig.add dr))
  let w2 := one.add (su.mul S (sig.sub dr))
  let B2 := (su.mul S dc).sq S
  let d1 := (su.sub sig).sub dr
  let d2 := (su.sub sig).add dr
  let evalG := fun (wr diff : ZIv) (knum kden : ℤ) =>
    let t1 := ZIv.scaleQ 4 1 ((wa.mul S wr).mul S (dc.sq S))
    let t2 := (diff.sq S).mul S (A.sq S |>.add (ZIv.scaleQ (knum * knum) (kden * kden) B2))
    let t3 := ZIv.scaleQ (2 * knum) kden ((((wa.add wr).mul S diff).mul S A).mul S dc)
    ((t1.sub t2).sub t3).lo
  decide (0 < evalG w1 d1 7 2) && decide (0 < evalG w2 d2 1 3)

theorem case1_boxes_neg : checkZRange 256 (-512) 8 64 (case1DiscCheckZ 256) = true := by decide
theorem case1_boxes_pos : checkZRange 256 0 6 20 (case1DiscCheckZ 256) = true := by decide

/-! ### 2. Ray Angle Decomposition along `z = z_c(σ)(1 + x)` -/

/-- Positive angle `α(w) = -arg(1 - w z_c (1 + x)) ∈ (0, π)` for `w > 0, x ≥ 0`. -/
noncomputable def alphaRay (σ x w : ℝ) : ℝ :=
  -Complex.arg (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ))

/-- Auxiliary upper-half-plane ray factor `u_0 = x cos θ + i (2 + x) sin θ`. -/
noncomputable def u0Ray (σ x : ℝ) : ℂ :=
  ((x * Real.cos (fth σ) : ℝ) : ℂ) + (((2 + x) * Real.sin (fth σ) : ℝ) : ℂ) * Complex.I

theorem ray_factor_im_neg {σ x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ)).im < 0 := by
  have him : (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ)).im = -((1 + x) * w * (fzc σ).im) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.one_re, mul_zero, add_zero, zero_sub]
    ring
  rw [him]
  have hpos : 0 < (1 + x) * w * (fzc σ).im :=
    mul_pos (mul_pos (by linarith) hw) (fzc_im_pos σ)
  linarith

theorem alphaRay_mem_Ioo {σ x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    0 < alphaRay σ x w ∧ alphaRay σ x w < Real.pi := by
  have him := ray_factor_im_neg (σ := σ) hx hw
  have hneg : Complex.arg (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ)) < 0 :=
    Complex.arg_neg_iff.mpr him
  have hgt : -Real.pi < Complex.arg (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ)) :=
    Complex.neg_pi_lt_arg _
  unfold alphaRay; constructor <;> linarith

theorem alphaRay_eq_arg_conj {σ x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    alphaRay σ x w = Complex.arg (starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ))) := by
  have him := ray_factor_im_neg (σ := σ) hx hw
  have hne : Complex.arg (1 - (fzc σ * (1 + (x : ℂ))) * (w : ℂ)) ≠ Real.pi := by
    have := Complex.arg_neg_iff.mpr him; linarith [Real.pi_pos]
  simp only [Complex.arg_conj, hne, ↓reduceIte]; rfl

theorem alphaRay_strictMono {σ x w₁ w₂ : ℝ} (hx : 0 ≤ x) (hw₁ : 0 < w₁) (h12 : w₁ < w₂) :
    alphaRay σ x w₁ < alphaRay σ x w₂ := by
  have hw₂ : 0 < w₂ := lt_trans hw₁ h12
  set ζ₁ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * (w₁ : ℂ))
  set ζ₂ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * (w₂ : ℂ))
  have h1 : alphaRay σ x w₁ = ζ₁.arg := alphaRay_eq_arg_conj hx hw₁
  have h2 : alphaRay σ x w₂ = ζ₂.arg := alphaRay_eq_arg_conj hx hw₂
  have him1 : ζ₁.im = (1 + x) * w₁ * (fzc σ).im := by
    simp [ζ₁, Complex.conj_im, Complex.mul_im]; ring
  have him2 : ζ₂.im = (1 + x) * w₂ * (fzc σ).im := by
    simp [ζ₂, Complex.conj_im, Complex.mul_im]; ring
  have hre1 : ζ₁.re = 1 - (1 + x) * w₁ * (fzc σ).re := by
    simp [ζ₁, Complex.conj_re, Complex.mul_re]; ring
  have hre2 : ζ₂.re = 1 - (1 + x) * w₂ * (fzc σ).re := by
    simp [ζ₂, Complex.conj_re, Complex.mul_re]; ring
  have hne1 : ζ₁ ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [him1, Complex.zero_im] at this
    exact (mul_pos (mul_pos (by linarith) hw₁) (fzc_im_pos σ)).ne' this
  have hne2 : ζ₂ ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [him2, Complex.zero_im] at this
    exact (mul_pos (mul_pos (by linarith) hw₂) (fzc_im_pos σ)).ne' this
  have hsin_pos : 0 < Real.sin (ζ₂.arg - ζ₁.arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hne1, Complex.sin_arg, Complex.cos_arg hne2]
    have hnorm : 0 < ‖ζ₂‖ * ‖ζ₁‖ := mul_pos (norm_pos_iff.mpr hne2) (norm_pos_iff.mpr hne1)
    have hnum : ζ₂.im * ζ₁.re - ζ₂.re * ζ₁.im = (w₂ - w₁) * (1 + x) * (fzc σ).im := by
      rw [him1, him2, hre1, hre2]; ring
    have hdiv : ζ₂.im / ‖ζ₂‖ * (ζ₁.re / ‖ζ₁‖) - ζ₂.re / ‖ζ₂‖ * (ζ₁.im / ‖ζ₁‖) =
        (ζ₂.im * ζ₁.re - ζ₂.re * ζ₁.im) / (‖ζ₂‖ * ‖ζ₁‖) := by ring
    rw [hdiv, hnum]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (fzc_im_pos σ)) hnorm
  have hm1 := alphaRay_mem_Ioo (σ := σ) hx hw₁
  have hm2 := alphaRay_mem_Ioo (σ := σ) hx hw₂
  rw [h1] at hm1; rw [h2] at hm2; rw [h1, h2]
  by_contra hle; push Not at hle
  have hnonpos : Real.sin (ζ₂.arg - ζ₁.arg) ≤ 0 := by
    rw [← neg_neg (ζ₂.arg - ζ₁.arg), Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

theorem alphaRay_diff_lt_arctan {σ x w₁ w₂ k : ℝ} (hx : 0 ≤ x) (hw₁ : 0 < w₁) (h12 : w₁ < w₂)
    (hk : 0 < k)
    (hdisc : 0 < 4 * w₂ * w₁ * (fdc σ) ^ 2 -
      ((w₂ - w₁) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + k ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * k * (w₂ + w₁) * ((w₂ - w₁) / fsu σ) * (1 - fsu σ * σ) * fdc σ) :
    alphaRay σ x w₂ - alphaRay σ x w₁ < Real.arctan (1 / k) := by
  have hw₂ : 0 < w₂ := lt_trans hw₁ h12
  set ζ₁ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * (w₁ : ℂ))
  set ζ₂ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * (w₂ : ℂ))
  have h1 : alphaRay σ x w₁ = ζ₁.arg := alphaRay_eq_arg_conj hx hw₁
  have h2 : alphaRay σ x w₂ = ζ₂.arg := alphaRay_eq_arg_conj hx hw₂
  have him1 : ζ₁.im = (1 + x) * w₁ * (fzc σ).im := by
    simp [ζ₁, Complex.conj_im, Complex.mul_im]; ring
  have him2 : ζ₂.im = (1 + x) * w₂ * (fzc σ).im := by
    simp [ζ₂, Complex.conj_im, Complex.mul_im]; ring
  have hre1 : ζ₁.re = 1 - (1 + x) * w₁ * (fzc σ).re := by
    simp [ζ₁, Complex.conj_re, Complex.mul_re]; ring
  have hre2 : ζ₂.re = 1 - (1 + x) * w₂ * (fzc σ).re := by
    simp [ζ₂, Complex.conj_re, Complex.mul_re]; ring
  have hne1 : ζ₁ ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [him1, Complex.zero_im] at this
    exact (mul_pos (mul_pos (by linarith) hw₁) (fzc_im_pos σ)).ne' this
  have hne2 : ζ₂ ≠ 0 := by
    intro h; have := congrArg Complex.im h; rw [him2, Complex.zero_im] at this
    exact (mul_pos (mul_pos (by linarith) hw₂) (fzc_im_pos σ)).ne' this
  set P := ζ₂ * starRingEnd ℂ ζ₁
  have hPim : P.im = (w₂ - w₁) * (1 + x) * (fzc σ).im := by
    simp only [P, Complex.mul_im, Complex.conj_re, Complex.conj_im]; rw [him1, him2, hre1, hre2];
      ring
  have hPim_pos : 0 < P.im := by
    rw [hPim]; exact mul_pos (mul_pos (by linarith) (by linarith)) (fzc_im_pos σ)
  have hPre : P.re = 1 - (w₂ + w₁) * (1 + x) * (fzc σ).re + w₁ * w₂ * (1 + x) ^ 2 * (fR σ) ^ 2 := by
    have hnorm : (fzc σ).re ^ 2 + (fzc σ).im ^ 2 = (fR σ) ^ 2 := by
      unfold fR; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [P, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [him1, him2, hre1, hre2]; linear_combination (1 + x) ^ 2 * w₁ * w₂ * hnorm
  have hPre_gt : k * P.im < P.re := by
    set A := 1 - fsu σ * σ; set B := fsu σ * fdc σ; set y := 1 + x
    have hRinv : (fR σ)⁻¹ ^ 2 = A ^ 2 + B ^ 2 := fR_inv_sq σ
    have hR2 : (fR σ) ^ 2 * (A ^ 2 + B ^ 2) = 1 := by
      rw [← hRinv, ← mul_pow, mul_inv_cancel₀ (fR_pos σ).ne', one_pow]
    have hscale : (P.re - k * P.im) * (A ^ 2 + B ^ 2) =
        w₁ * w₂ * y ^ 2 - ((w₂ + w₁) * A + k * (w₂ - w₁) * B) * y + (A ^ 2 + B ^ 2) := by
      rw [hPre, hPim, fzc_re_eq, fzc_im_eq]
      linear_combination -(w₂ + w₁) * y * A * hR2 + w₁ * w₂ * y ^ 2 * hR2 - k * (w₂ - w₁) * y * B *
        hR2
    have hquad : 4 * w₁ * w₂ * ((P.re - k * P.im) * (A ^ 2 + B ^ 2)) =
        (2 * w₁ * w₂ * y - ((w₂ + w₁) * A + k * (w₂ - w₁) * B)) ^ 2 +
        (fsu σ) ^ 2 * (4 * w₂ * w₁ * (fdc σ) ^ 2 -
          ((w₂ - w₁) / fsu σ) ^ 2 * (A ^ 2 + k ^ 2 * B ^ 2) -
          2 * k * (w₂ + w₁) * ((w₂ - w₁) / fsu σ) * A * fdc σ) := by
      rw [hscale]; dsimp only [B]; have hsu := (fsu_pos σ).ne'; field_simp; ring
    have hpos_lhs : 0 < 4 * w₁ * w₂ * ((P.re - k * P.im) * (A ^ 2 + B ^ 2)) := by
      rw [hquad]; nlinarith only [sq_nonneg (2 * w₁ * w₂ * y - ((w₂ + w₁) * A + k * (w₂ - w₁) * B)),
        sq_pos_of_pos (fsu_pos σ), hdisc]
    have hAB : 0 < A ^ 2 + B ^ 2 := by rw [← hRinv]; exact sq_pos_of_pos (inv_pos.mpr (fR_pos σ))
    have h4w : 0 < 4 * w₁ * w₂ := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hw₁) hw₂
    have hpos2 : 0 < P.re - k * P.im :=
      pos_of_mul_pos_left (pos_of_mul_pos_right hpos_lhs h4w.le) hAB.le
    linarith
  have hPre_pos : 0 < P.re := lt_trans (mul_pos hk hPim_pos) hPre_gt
  have hParg_lt : P.arg < Real.arctan (1 / k) := by
    have hmem : P.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hPre_pos))
    rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg, Real.arctan_lt_arctan_iff,
      div_lt_div_iff₀ hPre_pos hk]
    linarith
  have hdiff_mem : ζ₂.arg - ζ₁.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hlt := alphaRay_strictMono (σ := σ) hx hw₁ h12
    have hm1 := alphaRay_mem_Ioo (σ := σ) hx hw₁; have hm2 := alphaRay_mem_Ioo (σ := σ) hx hw₂
    rw [h1] at hm1; rw [h2] at hm2; rw [h1, h2] at hlt
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hAng : ((P.arg : ℝ) : Real.Angle) = ((ζ₂.arg - ζ₁.arg : ℝ) : Real.Angle) := by
    have hne1' : starRingEnd ℂ ζ₁ ≠ 0 := by simp [hne1]
    have hconj1 : ((starRingEnd ℂ ζ₁).arg : Real.Angle) = -(ζ₁.arg : Real.Angle) :=
      Complex.arg_conj_coe_angle ζ₁
    rw [Complex.arg_mul_coe_angle hne2 hne1', hconj1, sub_eq_add_neg,
      Real.Angle.coe_add, Real.Angle.coe_neg]
  have hEq : P.arg = ζ₂.arg - ζ₁.arg := by
    have h1' := congrArg Real.Angle.toReal hAng
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hdiff_mem] at h1'
    exact h1'
  rw [h1, h2, ← hEq]; exact hParg_lt

theorem ray_conj_factor_eq (σ x : ℝ) :
    1 - (fzc σ * (1 + (x : ℂ))) / starRingEnd ℂ (fzc σ) =
      -Complex.exp ((fth σ : ℂ) * Complex.I) * u0Ray σ x := by
  have hzc := fzc_polar σ
  have hconj : starRingEnd ℂ (fzc σ) = (fR σ : ℂ) * Complex.exp (-((fth σ : ℂ) * Complex.I)) := by
    rw [hzc, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hRne : (fR σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fR_pos σ).ne'
  have hdiv : fzc σ / starRingEnd ℂ (fzc σ) = Complex.exp ((fth σ : ℂ) * Complex.I) ^ 2 := by
    rw [hconj, hzc, mul_div_mul_left _ _ hRne, ← Complex.exp_sub, sub_neg_eq_add, sq, ←
      Complex.exp_add]
  rw [mul_div_right_comm, hdiv]
  have hinv : Complex.exp ((fth σ : ℂ) * Complex.I) * Complex.exp (-((fth σ : ℂ) * Complex.I)) = 1
    := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp1 : Complex.exp ((fth σ : ℂ) * Complex.I) =
      (Real.cos (fth σ) : ℂ) + (Real.sin (fth σ) : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (fth σ : ℂ)
  have hexp2 : Complex.exp (-((fth σ : ℂ) * Complex.I)) =
      (Real.cos (fth σ) : ℂ) - (Real.sin (fth σ) : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      using Complex.exp_mul_I ((-fth σ : ℝ) : ℂ)
  calc 1 - Complex.exp ((fth σ : ℂ) * Complex.I) ^ 2 * (1 + (x : ℂ))
      = Complex.exp ((fth σ : ℂ) * Complex.I) *
          (Complex.exp (-((fth σ : ℂ) * Complex.I)) -
            Complex.exp ((fth σ : ℂ) * Complex.I) * (1 + (x : ℂ))) := by
        linear_combination -hinv
    _ = -Complex.exp ((fth σ : ℂ) * Complex.I) * u0Ray σ x := by
        rw [hexp1, hexp2]; unfold u0Ray; push_cast; ring

theorem u0Ray_re_eq (σ x : ℝ) : (u0Ray σ x).re = x * Real.cos (fth σ) := by
  simp only [u0Ray, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem u0Ray_im_eq (σ x : ℝ) : (u0Ray σ x).im = (2 + x) * Real.sin (fth σ) := by
  simp only [u0Ray, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

theorem u0Ray_im_pos {σ x : ℝ} (hx : 0 ≤ x) : 0 < (u0Ray σ x).im := by
  rw [u0Ray_im_eq]; exact mul_pos (by linarith) (sin_fth_pos σ)

theorem u0Ray_ne_zero {σ x : ℝ} (hx : 0 ≤ x) : u0Ray σ x ≠ 0 := by
  intro h; have h0 := congrArg Complex.im h; rw [Complex.zero_im] at h0
  linarith [u0Ray_im_pos (σ := σ) hx]

theorem arg_u0Ray_pos {σ x : ℝ} (hx : 0 ≤ x) : 0 < (u0Ray σ x).arg := by
  have h0 : 0 ≤ (u0Ray σ x).arg := Complex.arg_nonneg_iff.mpr (u0Ray_im_pos hx).le
  refine lt_of_le_of_ne h0 ?_
  intro heq; have hsin := Complex.sin_arg (u0Ray σ x)
  rw [← heq, Real.sin_zero] at hsin
  have hpos : 0 < (u0Ray σ x).im / ‖u0Ray σ x‖ :=
    div_pos (u0Ray_im_pos hx) (norm_pos_iff.mpr (u0Ray_ne_zero hx))
  linarith

theorem arg_u0Ray_bounds_nonneg {σ x : ℝ} (hx : 0 ≤ x) (hcos : 0 ≤ Real.cos (fth σ)) :
    fth σ ≤ (u0Ray σ x).arg ∧ (u0Ray σ x).arg ≤ Real.pi / 2 := by
  have hre : 0 ≤ (u0Ray σ x).re := by rw [u0Ray_re_eq]; exact mul_nonneg hx hcos
  have hle_half : (u0Ray σ x).arg ≤ Real.pi / 2 :=
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)
  refine ⟨?_, hle_half⟩
  have hth_le : fth σ ≤ Real.pi / 2 := by
    have hm := fth_mem_Ioo σ
    by_contra hgt; push Not at hgt
    have := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    linarith
  have hsin_diff : 0 ≤ Real.sin ((u0Ray σ x).arg - fth σ) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg (u0Ray_ne_zero hx)]
    have hnum : (u0Ray σ x).im * Real.cos (fth σ) - (u0Ray σ x).re * Real.sin (fth σ) =
        2 * Real.sin (fth σ) * Real.cos (fth σ) := by rw [u0Ray_im_eq, u0Ray_re_eq]; ring
    have hdiv : (u0Ray σ x).im / ‖u0Ray σ x‖ * Real.cos (fth σ) -
        (u0Ray σ x).re / ‖u0Ray σ x‖ * Real.sin (fth σ) =
        ((u0Ray σ x).im * Real.cos (fth σ) - (u0Ray σ x).re * Real.sin (fth σ)) / ‖u0Ray σ x‖ := by
          ring
    rw [hdiv, hnum]
    exact div_nonneg (by nlinarith [sin_fth_pos σ]) (norm_nonneg _)
  have hm := fth_mem_Ioo σ; have hu0 := arg_u0Ray_pos (σ := σ) hx
  by_contra hlt; push Not at hlt
  have hneg : Real.sin ((u0Ray σ x).arg - fth σ) < 0 := by
    rw [← neg_neg ((u0Ray σ x).arg - fth σ), Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith

theorem arg_u0Ray_sub_fth_neg {σ x : ℝ} (hx : 0 ≤ x) (hcos : Real.cos (fth σ) < 0) :
    (u0Ray σ x).arg < fth σ ∧
    fth σ - (u0Ray σ x).arg =
      Real.arctan ((-2 * Real.sin (fth σ) * Real.cos (fth σ)) / (x + 2 * (Real.sin (fth σ)) ^ 2)) :=
        by
  set Q := Complex.exp ((fth σ : ℂ) * Complex.I) * starRingEnd ℂ (u0Ray σ x)
  have hexp : Complex.exp ((fth σ : ℂ) * Complex.I) =
      (Real.cos (fth σ) : ℂ) + (Real.sin (fth σ) : ℂ) * Complex.I := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (fth σ : ℂ)
  have hQre : Q.re = x + 2 * (Real.sin (fth σ)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (fth σ)
    simp only [Q, hexp, u0Ray, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
    linear_combination x * h1
  have hQim : Q.im = -2 * Real.sin (fth σ) * Real.cos (fth σ) := by
    simp only [Q, hexp, u0Ray, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
    ring
  have hQre_pos : 0 < Q.re := by rw [hQre]; nlinarith [sq_pos_of_pos (sin_fth_pos σ)]
  have hQim_pos : 0 < Q.im := by rw [hQim]; nlinarith [sin_fth_pos σ]
  have hQarg_mem : Q.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hQre_pos))
  have hQarg_pos : 0 < Q.arg := by
    have h0 := Complex.arg_nonneg_iff.mpr hQim_pos.le
    refine lt_of_le_of_ne h0 fun heq => ?_
    have hs := Complex.sin_arg Q; rw [← heq, Real.sin_zero] at hs
    have hne : Q ≠ 0 := by intro h; rw [h] at hQre_pos; simp at hQre_pos
    linarith [div_pos hQim_pos (norm_pos_iff.mpr hne)]
  have hQarg_eq : Q.arg = Real.arctan ((-2 * Real.sin (fth σ) * Real.cos (fth σ)) /
      (x + 2 * (Real.sin (fth σ)) ^ 2)) := by
    rw [← Real.arctan_tan hQarg_mem.1 hQarg_mem.2, Complex.tan_arg, hQim, hQre]
  have hAng : ((Q.arg : ℝ) : Real.Angle) = ((fth σ - (u0Ray σ x).arg : ℝ) : Real.Angle) := by
    have hneE : Complex.exp ((fth σ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hneU : starRingEnd ℂ (u0Ray σ x) ≠ 0 := by simp [u0Ray_ne_zero hx]
    have hm := fth_mem_Ioo σ
    have hargE : (Complex.exp ((fth σ : ℂ) * Complex.I)).arg = fth σ := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Complex.arg_mul_coe_angle hneE hneU, hargE, Complex.arg_conj_coe_angle, sub_eq_add_neg,
      Real.Angle.coe_add, Real.Angle.coe_neg]
  have hdiff_mem : fth σ - (u0Ray σ x).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hm := fth_mem_Ioo σ; have hu0 := arg_u0Ray_pos (σ := σ) hx
    have hu_lt : (u0Ray σ x).arg < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi (u0Ray σ x)) with h | h
      · exact h
      · exfalso; have hs := Complex.sin_arg (u0Ray σ x); rw [h, Real.sin_pi] at hs
        linarith [div_pos (u0Ray_im_pos (σ := σ) hx) (norm_pos_iff.mpr (u0Ray_ne_zero (σ := σ) hx))]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hEq : Q.arg = fth σ - (u0Ray σ x).arg := by
    have h1 := congrArg Real.Angle.toReal hAng
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hdiff_mem] at h1
    exact h1
  exact ⟨by linarith, by rw [← hEq, hQarg_eq]⟩

theorem arg_fg_ray_coe_angle (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ((Complex.arg (fg σ (fzc σ * (1 + (x : ℂ)))) : ℝ) : Real.Angle) =
      ((((u0Ray σ x).arg - Real.pi - fth σ) / 2 +
        (alphaRay σ x (fs σ) - alphaRay σ x (fr1 σ)⁻¹) / 2 +
        (alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹) / 2 : ℝ) : Real.Angle) := by
  set z := fzc σ * (1 + (x : ℂ))
  have hz_ne : z ≠ 0 := mul_ne_zero (fzc_ne_zero σ) (by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith)
  have h0_eq := ray_conj_factor_eq σ x
  have hf0_ne : 1 - z / starRingEnd ℂ (fzc σ) ≠ 0 := by
    rw [h0_eq]; exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) (u0Ray_ne_zero hx)
  have hf1_ne : 1 - z / (fr1 σ : ℂ) ≠ 0 := by
    have him := ray_factor_im_neg (σ := σ) hx (inv_pos.mpr (fr1_pos σ))
    intro h; rw [div_eq_mul_inv, ← Complex.ofReal_inv] at h; rw [h] at him; simp at him
  have hf2_ne : 1 - z / (fr2 σ : ℂ) ≠ 0 := by
    have him := ray_factor_im_neg (σ := σ) hx (inv_pos.mpr (fr2_pos σ))
    intro h; rw [div_eq_mul_inv, ← Complex.ofReal_inv] at h; rw [h] at him; simp at him
  have hfs_ne : 1 - (fs σ : ℂ) * z ≠ 0 := by
    have him := ray_factor_im_neg (σ := σ) hx (fs_pos σ)
    intro h; rw [mul_comm] at h; rw [h] at him; simp at him
  have h2uz_ne : 2 * (fu σ : ℂ) * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos σ).ne')) hz_ne
  have hcp0_ne : (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hf0_ne)
  have hcp1_ne : (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hf1_ne)
  have hcp2_ne : (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hf2_ne)
  have harg0 : (1 - z / starRingEnd ℂ (fzc σ)).arg = fth σ + (u0Ray σ x).arg - Real.pi := by
    have hE_ne : -Complex.exp ((fth σ : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero
      _)
    have hm := fth_mem_Ioo σ; have hu0 := arg_u0Ray_pos (σ := σ) hx
    have hu_lt : (u0Ray σ x).arg < 2 * Real.pi / 3 := by
      by_cases hcos : 0 ≤ Real.cos (fth σ)
      · linarith [(arg_u0Ray_bounds_nonneg hx hcos).2, Real.pi_pos]
      · linarith [(arg_u0Ray_sub_fth_neg hx (lt_of_not_ge hcos)).1]
    have hargE : (Complex.exp ((fth σ : ℂ) * Complex.I)).arg = fth σ := by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hAng : (((1 - z / starRingEnd ℂ (fzc σ)).arg : ℝ) : Real.Angle) =
        ((fth σ + (u0Ray σ x).arg - Real.pi : ℝ) : Real.Angle) := by
      rw [h0_eq, Complex.arg_mul_coe_angle hE_ne (u0Ray_ne_zero hx),
        Complex.arg_neg_coe_angle (Complex.exp_ne_zero _), hargE]
      rw [show (fth σ + (u0Ray σ x).arg - Real.pi : ℝ) =
        (fth σ + Real.pi) + (u0Ray σ x).arg - 2 * Real.pi by ring]
      simp [Real.Angle.coe_add, Real.Angle.coe_sub]
    have h1 := congrArg Real.Angle.toReal hAng
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩] at h1
    exact h1
  have harg_2uz : (2 * (fu σ : ℂ) * z).arg = fth σ := by
    have hpos : 0 < 2 * fu σ * (1 + x) := by nlinarith [fu_pos σ]
    have heq : 2 * (fu σ : ℂ) * z = ((2 * fu σ * (1 + x) : ℝ) : ℂ) * fzc σ := by
      dsimp only [z]; push_cast; ring
    rw [heq, Complex.arg_real_mul _ hpos]; rfl
  have harg1 : (1 - z / (fr1 σ : ℂ)).arg = -alphaRay σ x (fr1 σ)⁻¹ := by
    unfold alphaRay; rw [div_eq_mul_inv, ← Complex.ofReal_inv, neg_neg]
  have harg2 : (1 - z / (fr2 σ : ℂ)).arg = -alphaRay σ x (fr2 σ)⁻¹ := by
    unfold alphaRay; rw [div_eq_mul_inv, ← Complex.ofReal_inv, neg_neg]
  have hargs : (1 - (fs σ : ℂ) * z).arg = -alphaRay σ x (fs σ) := by
    unfold alphaRay; rw [mul_comm (fs σ : ℂ) z, neg_neg]
  unfold fg
  rw [Complex.arg_div_coe_angle (mul_ne_zero (mul_ne_zero hcp0_ne hcp1_ne) hcp2_ne)
    (mul_ne_zero h2uz_ne hfs_ne),
    Complex.arg_mul_coe_angle (mul_ne_zero hcp0_ne hcp1_ne) hcp2_ne,
    Complex.arg_mul_coe_angle hcp0_ne hcp1_ne,
    Complex.arg_mul_coe_angle h2uz_ne hfs_ne,
    arg_cpow_half hf0_ne, arg_cpow_half hf1_ne, arg_cpow_half hf2_ne,
    harg0, harg1, harg2, harg_2uz, hargs]
  push_cast [← Real.Angle.coe_add, ← Real.Angle.coe_sub]
  congr 1; ring

/-! ### 3. Global Fourth-Quadrant Invariance, Global `ψ ∈ (-π, -π/2)` & Right-Tail `ψ > -2π/3` -/

private theorem case1_tail_discs {σ : ℝ} (hσ : σ ≤ -2) :
    let w1 := (fr1 σ)⁻¹; let w2 := (fr2 σ)⁻¹; let wa := fs σ
    (0 < 4 * wa * w1 * (fdc σ) ^ 2 -
      ((wa - w1) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (7 / 2 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * (7 / 2 : ℝ) * (wa + w1) * ((wa - w1) / fsu σ) * (1 - fsu σ * σ) * fdc σ) ∧
    (0 < 4 * wa * w2 * (fdc σ) ^ 2 -
      ((wa - w2) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (1 / 3 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * (1 / 3 : ℝ) * (wa + w2) * ((wa - w2) / fsu σ) * (1 - fsu σ * σ) * fdc σ) := by
  set a := -σ
  have ha2 : 2 ≤ a := by linarith
  have htau5 : 5 ≤ ftau σ := by unfold ftau; nlinarith
  have hst_pos : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr (ftau_pos σ)
  have hst_sq : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt (ftau_pos σ).le
  have ha_lt_st : a < Real.sqrt (ftau σ) := by
    have : a ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [hst_sq]; unfold ftau; nlinarith
    nlinarith
  have hinv_su : fsu σ = (ftau σ * Real.sqrt (ftau σ) + a * fc σ)⁻¹ := by
    rw [← inv_inv (fsu σ), ← fsu_neg]; unfold fsu; rw [ftau_neg, fc_neg]
  have hden_lb : ftau σ * (Real.sqrt (ftau σ) + a) < ftau σ * Real.sqrt (ftau σ) + a * fc σ := by
    have := fc_gt_tau_add_half σ; nlinarith
  have hden_pos : 0 < ftau σ * Real.sqrt (ftau σ) + a * fc σ := by nlinarith
  have hsu_lt_inv : fsu σ < (ftau σ * (Real.sqrt (ftau σ) + a))⁻¹ := by
    rw [hinv_su]; exact inv_strictAnti₀ (by positivity) hden_lb
  have hsu_lt : fsu σ < 1 / (4 * ftau σ) := by
    have h1 : 4 * ftau σ < ftau σ * (Real.sqrt (ftau σ) + a) := by nlinarith
    have h2 := inv_strictAnti₀ (by linarith : 0 < 4 * ftau σ) h1
    rw [one_div]; exact lt_trans hsu_lt_inv h2
  have hsu_lt20 : fsu σ < 1 / 20 := by
    have : 1 / (4 * ftau σ) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hsu_a : fsu σ * a < 1 / (2 * ftau σ) := by
    have h1 : 2 * a * ftau σ < ftau σ * (Real.sqrt (ftau σ) + a) := by nlinarith
    have h2 : fsu σ < (2 * a * ftau σ)⁻¹ := lt_trans hsu_lt_inv (inv_strictAnti₀ (by positivity) h1)
    have h3 : fsu σ * a < (2 * a * ftau σ)⁻¹ * a := mul_lt_mul_of_pos_right h2 (by linarith)
    have h4 : (2 * a * ftau σ)⁻¹ * a = 1 / (2 * ftau σ) := by field_simp
    linarith
  have hsu_adr : fsu σ * (a + fdr σ) < 1 / ftau σ := by
    have hdr_lt := fdr_lt_sqrt_tau σ
    have h1 : fsu σ * (a + fdr σ) < (ftau σ * (Real.sqrt (ftau σ) + a))⁻¹ * (Real.sqrt (ftau σ) + a)
      := by
      have hlt1 := mul_lt_mul_of_pos_right hsu_lt_inv (by linarith [fdr_pos σ] : 0 < a + fdr σ)
      have hlt2 := mul_lt_mul_of_pos_left (by linarith : a + fdr σ < Real.sqrt (ftau σ) + a)
        (inv_pos.mpr (by positivity : 0 < ftau σ * (Real.sqrt (ftau σ) + a)))
      exact lt_trans hlt1 hlt2
    have h2 : (ftau σ * (Real.sqrt (ftau σ) + a))⁻¹ * (Real.sqrt (ftau σ) + a) = 1 / ftau σ := by
      have : Real.sqrt (ftau σ) + a ≠ 0 := by linarith
      field_simp
    linarith
  have hA_lo : 1 < 1 - fsu σ * σ := by nlinarith only [fsu_pos σ, hσ]
  have hA_hi : 1 - fsu σ * σ < 11 / 10 := by
    have : 1 / (2 * ftau σ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have : 1 - fsu σ * σ = 1 + fsu σ * a := by ring
    linarith
  have hdc_lo : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc_hi : fdc σ < 2 * Real.sqrt (ftau σ) := by
    have hsq : (fdc σ) ^ 2 < (2 * Real.sqrt (ftau σ)) ^ 2 := by
      rw [fdc_sq, mul_pow, hst_sq]; linarith [fc_lt_tau_add_one σ]
    nlinarith only [hsq, fdc_pos σ, hst_pos]
  have hsu_dc : fsu σ * fdc σ < 1 / 4 := by
    have h1 : fsu σ * fdc σ < (1 / (4 * ftau σ)) * (2 * Real.sqrt (ftau σ)) :=
      mul_lt_mul'' hsu_lt hdc_hi (fsu_pos σ).le (fdc_pos σ).le
    have h2 : (1 / (4 * ftau σ)) * (2 * Real.sqrt (ftau σ)) = Real.sqrt (ftau σ) / (2 * ftau σ) :=
      by
      field_simp; ring
    have h3 : Real.sqrt (ftau σ) / (2 * ftau σ) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have : (2 * Real.sqrt (ftau σ)) ^ 2 < (ftau σ) ^ 2 := by
        rw [mul_pow, hst_sq]; nlinarith only [htau5]
      nlinarith only [this, hst_pos, htau5]
    linarith
  have hwa_lo : 1 < fs σ := fs_gt_one σ
  have hwa_hi : fs σ < 101 / 100 := by unfold fs fu; nlinarith only [fsu_pos σ, hsu_lt20]
  have hw1_eq : (fr1 σ)⁻¹ = 1 + fsu σ * (σ + fdr σ) := by unfold fr1; rw [inv_inv]
  have hw2_eq : (fr2 σ)⁻¹ = 1 + fsu σ * (σ - fdr σ) := by unfold fr2; rw [inv_inv]
  have hw1_lo : 1 < (fr1 σ)⁻¹ := by
    rw [hw1_eq]; have hdr := fdr_gt_abs σ; rw [abs_of_neg (by linarith : σ < 0)] at hdr
    nlinarith only [fsu_pos σ, hdr]
  have hw1_hi : (fr1 σ)⁻¹ < fs σ := by rw [hw1_eq]; exact fr1_inv_lt_fs σ
  have hd1_eq : (fs σ - (fr1 σ)⁻¹) / fsu σ = fsu σ - σ - fdr σ := by
    rw [hw1_eq]; unfold fs fu; have := (fsu_pos σ).ne'; field_simp; ring
  have hd2_eq : (fs σ - (fr2 σ)⁻¹) / fsu σ = fsu σ - σ + fdr σ := by
    rw [hw2_eq]; unfold fs fu; have := (fsu_pos σ).ne'; field_simp; ring
  have hd1_pos : 0 < fsu σ - σ - fdr σ := by
    rw [← hd1_eq]; exact div_pos (by linarith) (fsu_pos σ)
  have hd1_hi : fsu σ - σ - fdr σ < 1 / (4 * ftau σ) := by
    have hdr := fdr_gt_abs σ; rw [abs_of_neg (by linarith : σ < 0)] at hdr; linarith
  have hd2_hi : fsu σ - σ + fdr σ < 41 / 20 * Real.sqrt (ftau σ) := by
    have hdr := fdr_lt_sqrt_tau σ
    have hst2 : 2 < Real.sqrt (ftau σ) := by nlinarith only [hst_sq, htau5, hst_pos]
    linarith
  have hw2_lo : 1 - 1 / ftau σ < (fr2 σ)⁻¹ := by
    rw [hw2_eq]; have : σ - fdr σ = -(a + fdr σ) := by ring
    rw [this]; linarith
  have hw2_hi : (fr2 σ)⁻¹ < 1 := by rw [hw2_eq]; nlinarith only [fsu_pos σ, fdr_pos σ, hσ]
  dsimp only
  rw [hd1_eq, hd2_eq]
  constructor
  · have ht1 : 72 < 4 * fs σ * (fr1 σ)⁻¹ * (fdc σ) ^ 2 := by
      have h18 : 18 < (fdc σ) ^ 2 := by linarith
      have h4 : 4 < 4 * fs σ * (fr1 σ)⁻¹ := by nlinarith only [hwa_lo, hw1_lo]
      nlinarith only [h4, h18]
    have ht2 : (fsu σ - σ - fdr σ) ^ 2 *
        ((1 - fsu σ * σ) ^ 2 + (7 / 2 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) < 1 := by
      have h1 : fsu σ - σ - fdr σ < 1 / 20 := by
        have : 1 / (4 * ftau σ) ≤ 1 / 20 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have hbr : (1 - fsu σ * σ) ^ 2 + (7 / 2 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2 < 2 := by
        have hsu_dc_nn : 0 ≤ fsu σ * fdc σ := mul_nonneg (fsu_pos σ).le (fdc_pos σ).le
        nlinarith only [hA_lo, hA_hi, hsu_dc, hsu_dc_nn]
      nlinarith only [hd1_pos, h1, hbr]
    have ht3 : 2 * (7 / 2 : ℝ) * (fs σ + (fr1 σ)⁻¹) * (fsu σ - σ - fdr σ) *
        (1 - fsu σ * σ) * fdc σ < 16 := by
      have hprod : (fsu σ - σ - fdr σ) * fdc σ < 1 / 4 := by
        have h1 := mul_lt_mul'' hd1_hi hdc_hi hd1_pos.le (fdc_pos σ).le
        have h2 : 1 / (4 * ftau σ) * (2 * Real.sqrt (ftau σ)) = Real.sqrt (ftau σ) / (2 * ftau σ) :=
          by
          field_simp; ring
        have h3 : Real.sqrt (ftau σ) / (2 * ftau σ) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          have : (2 * Real.sqrt (ftau σ)) ^ 2 < (ftau σ) ^ 2 := by
            rw [mul_pow, hst_sq]; nlinarith only [htau5]
          nlinarith only [this, hst_pos, htau5]
        linarith
      have hsum : fs σ + (fr1 σ)⁻¹ < 21 / 10 := by linarith
      have hsum_pos : 0 < fs σ + (fr1 σ)⁻¹ := by linarith
      have hfac1 : 2 * (7 / 2 : ℝ) * (fs σ + (fr1 σ)⁻¹) * (1 - fsu σ * σ) < 20 := by
        nlinarith only [hsum, hsum_pos, hA_lo, hA_hi]
      have hprod_pos : 0 < (fsu σ - σ - fdr σ) * fdc σ := mul_pos hd1_pos (fdc_pos σ)
      have hreord : 2 * (7 / 2 : ℝ) * (fs σ + (fr1 σ)⁻¹) * (fsu σ - σ - fdr σ) *
          (1 - fsu σ * σ) * fdc σ =
          (2 * (7 / 2 : ℝ) * (fs σ + (fr1 σ)⁻¹) * (1 - fsu σ * σ)) * ((fsu σ - σ - fdr σ) * fdc σ)
            := by ring
      rw [hreord]; nlinarith only [hfac1, hprod, hprod_pos, hsum_pos, hA_lo]
    linarith
  · have ht1 : 12 * ftau σ - 12 / 5 < 4 * fs σ * (fr2 σ)⁻¹ * (fdc σ) ^ 2 := by
      have hinv5 : 12 / ftau σ ≤ 12 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hprod : 4 * (1 - 1 / ftau σ) * (3 * ftau σ + 3) = 12 * ftau σ - 12 / ftau σ := by
        have := (ftau_pos σ).ne'; field_simp; ring
      have hpos2 : 0 < 1 - 1 / ftau σ := by
        have : 1 / ftau σ ≤ 1 / 5 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      have h1 : 4 * (1 - 1 / ftau σ) < 4 * fs σ * (fr2 σ)⁻¹ := by
        nlinarith only [hwa_lo, hw2_lo, hpos2]
      have hstep : 4 * (1 - 1 / ftau σ) * (3 * ftau σ + 3) < 4 * fs σ * (fr2 σ)⁻¹ * (fdc σ) ^ 2 :=
        by
        nlinarith only [h1, hdc_lo, hpos2, htau5]
      linarith
    have hd2_pos : 0 < fsu σ - σ + fdr σ := by linarith [fsu_pos σ, fdr_pos σ]
    have hd2_sq : (fsu σ - σ + fdr σ) ^ 2 < (41 / 20) ^ 2 * ftau σ := by
      have h1 : (fsu σ - σ + fdr σ) ^ 2 < (41 / 20 * Real.sqrt (ftau σ)) ^ 2 := by
        nlinarith only [hd2_pos, hd2_hi]
      rwa [mul_pow, hst_sq] at h1
    have ht2 : (fsu σ - σ + fdr σ) ^ 2 *
        ((1 - fsu σ * σ) ^ 2 + (1 / 3 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) <
        (513 / 100 : ℝ) * ftau σ := by
      have hsu_dc_nn : 0 ≤ fsu σ * fdc σ := mul_nonneg (fsu_pos σ).le (fdc_pos σ).le
      have hbr : (1 - fsu σ * σ) ^ 2 + (1 / 3 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2 < 122 / 100 := by
        nlinarith only [hA_lo, hA_hi, hsu_dc, hsu_dc_nn]
      nlinarith only [hd2_sq, hbr, sq_nonneg (fsu σ - σ + fdr σ), htau5]
    have ht3 : 2 * (1 / 3 : ℝ) * (fs σ + (fr2 σ)⁻¹) * (fsu σ - σ + fdr σ) *
        (1 - fsu σ * σ) * fdc σ < (632 / 100 : ℝ) * ftau σ := by
      have hsum : fs σ + (fr2 σ)⁻¹ < 21 / 10 := by linarith
      have hsum_pos : 0 < fs σ + (fr2 σ)⁻¹ := by linarith [fr2_pos σ]
      have hmul_rt : (fsu σ - σ + fdr σ) * fdc σ < 41 / 10 * ftau σ := by
        have h1 := mul_lt_mul'' hd2_hi hdc_hi hd2_pos.le (fdc_pos σ).le
        have h2 : 41 / 20 * Real.sqrt (ftau σ) * (2 * Real.sqrt (ftau σ)) = 41 / 10 * ftau σ := by
          linarith [hst_sq]
        linarith
      have hprod_pos : 0 < (fsu σ - σ + fdr σ) * fdc σ := mul_pos hd2_pos (fdc_pos σ)
      have hfac1 : 2 * (1 / 3 : ℝ) * (fs σ + (fr2 σ)⁻¹) * (1 - fsu σ * σ) < 154 / 100 := by
        nlinarith only [hsum, hsum_pos, hA_lo, hA_hi]
      have hreord : 2 * (1 / 3 : ℝ) * (fs σ + (fr2 σ)⁻¹) * (fsu σ - σ + fdr σ) *
          (1 - fsu σ * σ) * fdc σ =
          (2 * (1 / 3 : ℝ) * (fs σ + (fr2 σ)⁻¹) * (1 - fsu σ * σ)) * ((fsu σ - σ + fdr σ) * fdc σ)
            := by ring
      rw [hreord]; nlinarith only [hfac1, hmul_rt, hprod_pos, hsum_pos, hA_lo, htau5]
    linarith

private theorem case1_sigma_le {σ : ℝ} (hA : 0 ≤ 1 - fsu σ * σ) : σ ≤ 15 / 32 := by
  by_contra hgt; push Not at hgt
  have hsu_mono : fsu (15 / 32) < fsu σ := fsu_strictMono hgt
  have hsu_lb : (32 / 15 : ℝ) < fsu (15 / 32) := by
    have ht : ftau (15 / 32) = 1249 / 1024 := by unfold ftau; norm_num
    have hst : (11 / 10 : ℝ) < Real.sqrt (ftau (15 / 32)) := by
      have : (11 / 10 : ℝ) ^ 2 < (Real.sqrt (ftau (15 / 32))) ^ 2 := by
        rw [Real.sq_sqrt (ftau_pos _).le, ht]; norm_num
      nlinarith [Real.sqrt_nonneg (ftau (15 / 32))]
    have hc : (19 / 10 : ℝ) < fc (15 / 32) := by
      have : (19 / 10 : ℝ) ^ 2 < (fc (15 / 32)) ^ 2 := by rw [fc_sq, ht]; norm_num
      nlinarith [fc_pos (15 / 32)]
    unfold fsu; rw [ht] at hst ⊢; nlinarith
  nlinarith

private theorem case1_box_implies_discs {S : ℕ} {B : FerrariZBox} {σ : ℝ} (hS : 0 < S)
    (hmem : B.Mem S σ) (hchk : case1DiscCheckZ S B = true) :
    let w1 := (fr1 σ)⁻¹; let w2 := (fr2 σ)⁻¹; let wa := fs σ
    (0 < 4 * wa * w1 * (fdc σ) ^ 2 -
      ((wa - w1) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (7 / 2 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * (7 / 2 : ℝ) * (wa + w1) * ((wa - w1) / fsu σ) * (1 - fsu σ * σ) * fdc σ) ∧
    (0 < 4 * wa * w2 * (fdc σ) ^ 2 -
      ((wa - w2) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (1 / 3 : ℝ) ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * (1 / 3 : ℝ) * (wa + w2) * ((wa - w2) / fsu σ) * (1 - fsu σ * σ) * fdc σ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  rcases hmem with ⟨hsig, _, _, hsu, hdr, hdc⟩
  have hone : (ZIv.const S 1).Mem S (1 : ℝ) := by
    simpa only [Int.cast_one] using ZIv.mem_const hS 1
  have hA : (ZIv.const S 1 |>.sub (B.suIv.mul S B.sigIv)).Mem S (1 - fsu σ * σ) :=
    ZIv.mem_sub hone (ZIv.mem_mul hS hsu hsig)
  have hwa : (ZIv.const S 1 |>.add (B.suIv.sq S)).Mem S (fs σ) := by
    unfold fs fu; exact ZIv.mem_add hone (ZIv.mem_sq hS hsu)
  have hw1 : (ZIv.const S 1 |>.add (B.suIv.mul S (B.sigIv.add B.drIv))).Mem S (fr1 σ)⁻¹ := by
    unfold fr1; rw [inv_inv]; exact ZIv.mem_add hone (ZIv.mem_mul hS hsu (ZIv.mem_add hsig hdr))
  have hw2 : (ZIv.const S 1 |>.add (B.suIv.mul S (B.sigIv.sub B.drIv))).Mem S (fr2 σ)⁻¹ := by
    unfold fr2; rw [inv_inv]; exact ZIv.mem_add hone (ZIv.mem_mul hS hsu (ZIv.mem_sub hsig hdr))
  have hB2 : ((B.suIv.mul S B.dcIv).sq S).Mem S ((fsu σ * fdc σ) ^ 2) :=
    ZIv.mem_sq hS (ZIv.mem_mul hS hsu hdc)
  have hd1_eq : (fs σ - (fr1 σ)⁻¹) / fsu σ = fsu σ - σ - fdr σ := by
    unfold fs fu fr1; rw [inv_inv]; have := (fsu_pos σ).ne'; field_simp; ring
  have hd2_eq : (fs σ - (fr2 σ)⁻¹) / fsu σ = fsu σ - σ + fdr σ := by
    unfold fs fu fr2; rw [inv_inv]; have := (fsu_pos σ).ne'; field_simp; ring
  have hd1 : ((B.suIv.sub B.sigIv).sub B.drIv).Mem S ((fs σ - (fr1 σ)⁻¹) / fsu σ) := by
    rw [hd1_eq]; exact ZIv.mem_sub (ZIv.mem_sub hsu hsig) hdr
  have hd2 : ((B.suIv.sub B.sigIv).add B.drIv).Mem S ((fs σ - (fr2 σ)⁻¹) / fsu σ) := by
    rw [hd2_eq]; exact ZIv.mem_add (ZIv.mem_sub hsu hsig) hdr
  have eval_sound : ∀ {wrI diffI : ZIv} {wr diff : ℝ} {knum kden : ℤ}
      (hwr : wrI.Mem S wr) (hdiff : diffI.Mem S diff) (hkn : 0 ≤ knum) (hkd : 0 < kden),
      let one := ZIv.const S 1
      let A := one.sub (B.suIv.mul S B.sigIv)
      let wa := one.add (B.suIv.sq S)
      let B2 := (B.suIv.mul S B.dcIv).sq S
      let t1 := ZIv.scaleQ 4 1 ((wa.mul S wrI).mul S (B.dcIv.sq S))
      let t2 := (diffI.sq S).mul S (A.sq S |>.add (ZIv.scaleQ (knum * knum) (kden * kden) B2))
      let t3 := ZIv.scaleQ (2 * knum) kden ((((wa.add wrI).mul S diffI).mul S A).mul S B.dcIv)
      0 < ((t1.sub t2).sub t3).lo →
      0 < 4 * fs σ * wr * (fdc σ) ^ 2 -
        diff ^ 2 * ((1 - fsu σ * σ) ^ 2 + ((knum : ℝ) / (kden : ℝ)) ^ 2 * (fsu σ * fdc σ) ^ 2) -
        2 * ((knum : ℝ) / (kden : ℝ)) * (fs σ + wr) * diff * (1 - fsu σ * σ) * fdc σ := by
    intro wrI diffI wr diff knum kden hwr hdiff hkn hkd
    dsimp only
    intro hpos
    have ht1 := ZIv.mem_scaleQ hS (num := 4) (den := 1) (by norm_num) (by norm_num)
      (ZIv.mem_mul hS (ZIv.mem_mul hS hwa hwr) (ZIv.mem_sq hS hdc))
    have ht2 := ZIv.mem_mul hS (ZIv.mem_sq hS hdiff)
      (ZIv.mem_add (ZIv.mem_sq hS hA)
        (ZIv.mem_scaleQ hS (mul_nonneg hkn hkn) (mul_pos hkd hkd) hB2))
    have ht3 := ZIv.mem_scaleQ hS (by lia : 0 ≤ 2 * knum) hkd
      (ZIv.mem_mul hS (ZIv.mem_mul hS (ZIv.mem_mul hS (ZIv.mem_add hwa hwr) hdiff) hA) hdc)
    have hsub := ZIv.mem_sub (ZIv.mem_sub ht1 ht2) ht3
    have hlo_pos : (0 : ℝ) < (((((ZIv.scaleQ 4 1 ((ZIv.const S 1 |>.add (B.suIv.sq S) |>.mul S
      wrI).mul S (B.dcIv.sq S))).sub
        ((diffI.sq S).mul S ((ZIv.const S 1 |>.sub (B.suIv.mul S B.sigIv) |>.sq S).add
          (ZIv.scaleQ (knum * knum) (kden * kden) ((B.suIv.mul S B.dcIv).sq S))))).sub
        (ZIv.scaleQ (2 * knum) kden (((((ZIv.const S 1 |>.add (B.suIv.sq S)).add wrI).mul S
          diffI).mul S
          (ZIv.const S 1 |>.sub (B.suIv.mul S B.sigIv))).mul S B.dcIv))).lo : ℤ) : ℝ) / (S : ℝ) :=
      div_pos (by exact_mod_cast hpos) hSR
    have hval := hsub.1
    push_cast at hval
    have hring : ((4 : ℝ) / 1) * (fs σ * wr * (fdc σ) ^ 2) -
        diff ^ 2 * ((1 - fsu σ * σ) ^ 2 + ((knum : ℝ) * (knum : ℝ)) / ((kden : ℝ) * (kden : ℝ)) *
          (fsu σ * fdc σ) ^ 2) -
        (2 * (knum : ℝ) / (kden : ℝ)) * ((fs σ + wr) * diff * (1 - fsu σ * σ) * fdc σ) =
        4 * fs σ * wr * (fdc σ) ^ 2 -
        diff ^ 2 * ((1 - fsu σ * σ) ^ 2 + ((knum : ℝ) / (kden : ℝ)) ^ 2 * (fsu σ * fdc σ) ^ 2) -
        2 * ((knum : ℝ) / (kden : ℝ)) * (fs σ + wr) * diff * (1 - fsu σ * σ) * fdc σ := by
      have hkdR : (kden : ℝ) ≠ 0 := (by exact_mod_cast hkd : (0 : ℝ) < (kden : ℝ)).ne'
      field_simp
    linarith
  unfold case1DiscCheckZ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  refine ⟨?_, ?_⟩
  · simpa using eval_sound hw1 hd1 (by norm_num : (0 : ℤ) ≤ 7) (by norm_num : (0 : ℤ) < 2) hchk.1
  · simpa using eval_sound hw2 hd2 (by norm_num : (0 : ℤ) ≤ 1) (by norm_num : (0 : ℤ) < 3) hchk.2

private theorem case2_lower_bound {σ x : ℝ} (hx : 0 ≤ x) (hA : 1 - fsu σ * σ < 0) :
    fth σ - (u0Ray σ x).arg < alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹ := by
  have hσ_pos : 0 < σ := by nlinarith only [fsu_pos σ, hA]
  have hcos_neg : Real.cos (fth σ) < 0 := by rw [cos_fth]; nlinarith only [fR_pos σ, hA]
  set C := -Real.cos (fth σ)
  have hC_pos : 0 < C := by linarith
  have hC_lt : C < 1 / 2 := by
    have hm := fth_mem_Ioo σ
    have hcos_gt : -(1 / 2 : ℝ) < Real.cos (fth σ) := by
      have hpi : fth σ < Real.pi := by linarith [Real.pi_pos]
      have h1 := Real.strictAntiOn_cos ⟨hm.1.le, hpi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hm.2
      have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      linarith
    linarith
  have hsu_gt_4sig : 4 * σ < fsu σ := by
    have hst : 1 + 3 / 2 * σ ^ 2 ≤ ftau σ * Real.sqrt (ftau σ) := by
      have hsq : (1 + 3 / 2 * σ ^ 2) ^ 2 ≤ (ftau σ * Real.sqrt (ftau σ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (ftau_pos σ).le]; unfold ftau; nlinarith [sq_nonneg (σ ^ 2)]
      have hL : 0 ≤ 1 + 3 / 2 * σ ^ 2 := by positivity
      have hR : 0 ≤ ftau σ * Real.sqrt (ftau σ) := mul_nonneg (ftau_pos σ).le (Real.sqrt_nonneg _)
      nlinarith only [hsq, hL, hR]
    have hc : ftau σ + 1 / 2 < fc σ := fc_gt_tau_add_half σ
    have hsos : 0 < σ * (σ - 1) ^ 2 + 7 / 2 * (σ - 1 / 2) ^ 2 + 1 / 8 := by positivity
    unfold fsu; unfold ftau at hc; nlinarith
  have hu_gt_4 : 4 < fu σ := by
    unfold fu
    by_cases h1 : 1 / 2 ≤ σ
    · have : 2 < fsu σ := by linarith
      nlinarith
    · have : 2 < fsu σ := by nlinarith
      nlinarith
  have hRinv_gt_5 : 5 < (fR σ)⁻¹ := by
    have hc17 : 17 / 10 < fc σ := by
      have : (17 / 10 : ℝ) ^ 2 < (fc σ) ^ 2 := by rw [fc_sq]; nlinarith [ftau_ge_one σ]
      nlinarith [fc_pos σ]
    have hdc2 : 32 / 5 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [ftau_ge_one σ]
    have hsq : 25 < (fR σ)⁻¹ ^ 2 := by
      rw [fR_inv_sq, mul_pow]; unfold fu at hu_gt_4; nlinarith only [hu_gt_4, hdc2, sq_nonneg (1 -
        fsu σ * σ)]
    nlinarith only [hsq, inv_pos.mpr (fR_pos σ)]
  have hfr2_inv_lt : (fr2 σ)⁻¹ < 13 / 16 := by
    have htau_ge : 1 ≤ ftau σ := ftau_ge_one σ
    have hst_pos : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr (ftau_pos σ)
    have hst_sq : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt (ftau_pos σ).le
    have hσ_lt : σ < Real.sqrt (ftau σ) := by
      have : σ ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [hst_sq]; unfold ftau; linarith
      nlinarith
    have hdr_sum : fdr σ + σ < 2 * Real.sqrt (ftau σ) := by linarith [fdr_lt_sqrt_tau σ]
    have h2c : 3 / (8 * ftau σ) < 2 * fc σ - 2 * ftau σ - 1 := by
      have hc := fc_gt_S1_fine σ
      have hdiff : 2 * (3 / (8 * ftau σ) - 3 / (16 * (ftau σ) ^ 2)) - 3 / (8 * ftau σ) =
          3 * (ftau σ - 1) / (8 * (ftau σ) ^ 2) := by
        have := (ftau_pos σ).ne'; field_simp; ring
      have hnn : 0 ≤ 3 * (ftau σ - 1) / (8 * (ftau σ) ^ 2) := by positivity
      linarith
    have hdiff_dr : fdr σ - σ = (2 * fc σ - 2 * ftau σ - 1) / (fdr σ + σ) := by
      have h1 : (fdr σ - σ) * (fdr σ + σ) = (fdr σ) ^ 2 - σ ^ 2 := by ring
      have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hpos : fdr σ + σ ≠ 0 := by linarith [fdr_pos σ]
      rw [eq_div_iff hpos, h1, fdr_sq, h2]; ring
    have hsu_gt : ftau σ * Real.sqrt (ftau σ) < fsu σ := by unfold fsu; nlinarith [fc_pos σ]
    have hprod : 3 / 16 < fsu σ * (fdr σ - σ) := by
      rw [hdiff_dr, ← mul_div_assoc, lt_div_iff₀ (by linarith [fdr_pos σ])]
      have h1 : 3 / 16 * (2 * Real.sqrt (ftau σ)) = ftau σ * Real.sqrt (ftau σ) * (3 / (8 * ftau σ))
        := by
        have := (ftau_pos σ).ne'; field_simp; ring
      have h2 : 3 / 16 * (fdr σ + σ) < 3 / 16 * (2 * Real.sqrt (ftau σ)) := by linarith
      have h3 : ftau σ * Real.sqrt (ftau σ) * (3 / (8 * ftau σ)) <
          fsu σ * (2 * fc σ - 2 * ftau σ - 1) :=
        mul_lt_mul'' hsu_gt h2c (by positivity) (by positivity)
      linarith
    unfold fr2; rw [inv_inv]; linarith
  set p := fR σ * fs σ
  set q := fR σ * (fr2 σ)⁻¹
  have hp_gt1 : 1 < p := by
    have hfac : σ * ((fs σ) ^ 2 - (fR σ)⁻¹ ^ 2) =
        fsu σ * (fsu σ * σ - 1) * (fu σ - 2 * σ ^ 2 - 1) := by
      rw [fR_inv_sq]; unfold fs fu
      have hdc := fdc_sq σ; have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have hsu := fsu_sq_sub_one σ
      linear_combination -σ * (fsu σ) ^ 2 * hdc + σ * (fsu σ) ^ 2 * h2 + fsu σ * hsu
    have hu_gt : 2 * σ ^ 2 + 1 < fu σ := by
      unfold fu
      have h1 : ftau σ * Real.sqrt (ftau σ) < fsu σ := by unfold fsu; nlinarith [fc_pos σ]
      have h2 : (ftau σ) ^ 3 < (fsu σ) ^ 2 := by
        have hnn : 0 ≤ ftau σ * Real.sqrt (ftau σ) := mul_nonneg (ftau_pos σ).le (Real.sqrt_nonneg
          _)
        have hsq := mul_lt_mul'' h1 h1 hnn hnn
        have h3 : (ftau σ * Real.sqrt (ftau σ)) * (ftau σ * Real.sqrt (ftau σ)) = (ftau σ) ^ 3 := by
          rw [show ftau σ * Real.sqrt (ftau σ) * (ftau σ * Real.sqrt (ftau σ)) =
            (ftau σ) ^ 2 * (Real.sqrt (ftau σ)) ^ 2 by ring, Real.sq_sqrt (ftau_pos σ).le]; ring
        rw [h3, ← sq] at hsq; exact hsq
      unfold ftau at h2; nlinarith [sq_nonneg (σ ^ 2)]
    have hprod_pos : 0 < σ * ((fs σ) ^ 2 - (fR σ)⁻¹ ^ 2) := by
      rw [hfac]; exact mul_pos (mul_pos (fsu_pos σ) (by linarith)) (by linarith)
    have hsq : (fR σ)⁻¹ ^ 2 < (fs σ) ^ 2 := by
      have : 0 < (fs σ) ^ 2 - (fR σ)⁻¹ ^ 2 := pos_of_mul_pos_right hprod_pos hσ_pos.le
      linarith
    have hlt : (fR σ)⁻¹ < fs σ := by nlinarith only [hsq, fs_pos σ, inv_pos.mpr (fR_pos σ)]
    have := mul_lt_mul_of_pos_left hlt (fR_pos σ)
    rwa [mul_inv_cancel₀ (fR_pos σ).ne'] at this
  have hq_pos : 0 < q := mul_pos (fR_pos σ) (inv_pos.mpr (fr2_pos σ))
  have hq_lt : q < 1 / 6 := by
    have hRlt : fR σ < 1 / 5 := by
      have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5) hRinv_gt_5
      rwa [inv_inv, ← one_div] at h1
    have : fR σ * (fr2 σ)⁻¹ < (1 / 5) * (13 / 16) :=
      mul_lt_mul'' hRlt hfr2_inv_lt (fR_pos σ).le (inv_pos.mpr (fr2_pos σ)).le
    linarith
  have hC_div_p : C / p < 1 / 4 := by
    have hCp : C / p = (fsu σ * σ - 1) / fs σ := by
      dsimp only [C, p]; rw [cos_fth]
      have hR := (fR_pos σ).ne'; field_simp; ring
    rw [hCp, div_lt_div_iff₀ (fs_pos σ) (by norm_num)]
    unfold fs fu; nlinarith only [fsu_pos σ, hsu_gt_4sig]
  set y := 1 + x
  set ζ₁ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * Complex.ofReal (fr2 σ)⁻¹)
  set ζ₂ := starRingEnd ℂ (1 - (fzc σ * (1 + (x : ℂ))) * Complex.ofReal (fs σ))
  set P := ζ₂ * starRingEnd ℂ ζ₁
  have hre1 : ζ₁.re = 1 + q * y * C := by
    simp only [ζ₁, Complex.conj_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_im,
      mul_zero, sub_zero, add_zero]
    dsimp only [q, y, C]; rw [fzc_re_eq, cos_fth]; ring
  have him1 : ζ₁.im = q * y * Real.sin (fth σ) := by
    simp only [ζ₁, Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re,
      mul_zero, add_zero, zero_sub, neg_neg]
    dsimp only [q, y]; rw [fzc_im_eq, sin_fth]; ring
  have hre2 : ζ₂.re = 1 + p * y * C := by
    simp only [ζ₂, Complex.conj_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_im,
      mul_zero, sub_zero, add_zero]
    dsimp only [p, y, C]; rw [fzc_re_eq, cos_fth]; ring
  have him2 : ζ₂.im = p * y * Real.sin (fth σ) := by
    simp only [ζ₂, Complex.conj_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.one_re,
      mul_zero, add_zero, zero_sub, neg_neg]
    dsimp only [p, y]; rw [fzc_im_eq, sin_fth]; ring
  have hPim : P.im = (p - q) * y * Real.sin (fth σ) := by
    simp only [P, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    rw [hre1, him1, hre2, him2]; ring
  have hPre : P.re = 1 + (p + q) * y * C + p * q * y ^ 2 := by
    have hsc : (Real.sin (fth σ)) ^ 2 + C ^ 2 = 1 := by
      dsimp only [C]; rw [neg_sq]; exact Real.sin_sq_add_cos_sq (fth σ)
    simp only [P, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hre1, him1, hre2, him2]; linear_combination p * q * y ^ 2 * hsc
  have hPre_pos : 0 < P.re := by rw [hPre]; positivity
  have hParg_eq : alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹ = Real.arctan (P.im / P.re) := by
    have h1 : alphaRay σ x (fr2 σ)⁻¹ = ζ₁.arg := alphaRay_eq_arg_conj (σ := σ) hx (inv_pos.mpr
      (fr2_pos σ))
    have h2 : alphaRay σ x (fs σ) = ζ₂.arg := alphaRay_eq_arg_conj (σ := σ) hx (fs_pos σ)
    have hne1 : ζ₁ ≠ 0 := by
      intro h; have h0 := congrArg Complex.im h; rw [him1, Complex.zero_im] at h0
      exact (mul_pos (mul_pos hq_pos (by linarith)) (sin_fth_pos σ)).ne' h0
    have hne2 : ζ₂ ≠ 0 := by
      intro h; have h0 := congrArg Complex.im h; rw [him2, Complex.zero_im] at h0
      exact (mul_pos (mul_pos (by linarith : 0 < p) (by linarith)) (sin_fth_pos σ)).ne' h0
    have hmemP : P.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hPre_pos))
    have hAng : ((P.arg : ℝ) : Real.Angle) = ((ζ₂.arg - ζ₁.arg : ℝ) : Real.Angle) := by
      have hconj1 : ((starRingEnd ℂ ζ₁).arg : Real.Angle) = -(ζ₁.arg : Real.Angle) :=
        Complex.arg_conj_coe_angle ζ₁
      rw [Complex.arg_mul_coe_angle hne2 (by simp [hne1]), hconj1,
        sub_eq_add_neg, Real.Angle.coe_add, Real.Angle.coe_neg]
    have hlt := alphaRay_strictMono (σ := σ) hx (inv_pos.mpr (fr2_pos σ))
      (lt_trans (inv_strictAnti₀ (fr1_pos σ) (fr1_lt_fr2 σ)) (by
        have := inv_fs_lt_fr1 σ; exact inv_strictAnti₀ (inv_pos.mpr (fs_pos σ)) this |> fun h => by
          rwa [inv_inv] at h))
    have hm1 := alphaRay_mem_Ioo (σ := σ) hx (inv_pos.mpr (fr2_pos σ))
    have hm2 := alphaRay_mem_Ioo (σ := σ) hx (fs_pos σ)
    rw [h1] at hm1; rw [h2] at hm2; rw [h1, h2] at hlt ⊢
    have hEq := congrArg Real.Angle.toReal hAng
    rw [Complex.arg_coe_angle_toReal_eq_arg,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩] at hEq
    rw [← hEq, ← Real.arctan_tan hmemP.1 hmemP.2, Complex.tan_arg]
  rw [(arg_u0Ray_sub_fth_neg hx hcos_neg).2, hParg_eq, Real.arctan_lt_arctan_iff]
  have hden1 : 0 < x + 2 * (Real.sin (fth σ)) ^ 2 := by
    nlinarith only [hx, sq_pos_of_pos (sin_fth_pos σ)]
  rw [div_lt_div_iff₀ hden1 hPre_pos, hPim, hPre]
  have hsc : (Real.sin (fth σ)) ^ 2 = 1 - C ^ 2 := by
    have := Real.sin_sq_add_cos_sq (fth σ); dsimp only [C]; linarith
  have haR_lt1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hCaR : C * p⁻¹ < 1 / 4 := by rwa [div_eq_mul_inv] at hC_div_p
  have hc2 : 0 < (p - q) - 2 * C * p * q := by
    have h1 : 0 < 1 - q * p⁻¹ - 2 * C * q := by
      nlinarith only [hq_pos, hq_lt, haR_lt1, hC_pos, hC_lt]
    have h2 : (p - q) - 2 * C * p * q = p * (1 - q * p⁻¹ - 2 * C * q) := by
      have : p ≠ 0 := by linarith
      field_simp
    rw [h2]; exact mul_pos (by linarith) h1
  have hc1 : 0 < (p - q) * (1 + 2 * (1 - C ^ 2)) - 2 * C ^ 2 * (p + q) - 4 * C * p * q := by
    have h1 : 0 < (1 - q * p⁻¹) * (3 - 2 * C ^ 2) - 2 * C ^ 2 * (1 + q * p⁻¹) - 4 * C * q := by
      nlinarith only [hq_pos, hq_lt, haR_lt1, hC_pos, hC_lt]
    have h2 : (p - q) * (1 + 2 * (1 - C ^ 2)) - 2 * C ^ 2 * (p + q) - 4 * C * p * q =
        p * ((1 - q * p⁻¹) * (3 - 2 * C ^ 2) - 2 * C ^ 2 * (1 + q * p⁻¹) - 4 * C * q) := by
      have : p ≠ 0 := by linarith
      field_simp; ring
    rw [h2]; exact mul_pos (by linarith) h1
  have hc0 : 0 < (p - q) * (2 * (1 - C ^ 2)) - 2 * C * (1 + (p + q) * C + p * q) := by
    have h1 : 0 < 2 - 4 * C ^ 2 - 2 * C * p⁻¹ - 2 * q * (p⁻¹ + C) := by
      nlinarith only [hq_pos, hq_lt, haR_lt1, hC_pos, hC_lt, hCaR]
    have h2 : (p - q) * (2 * (1 - C ^ 2)) - 2 * C * (1 + (p + q) * C + p * q) =
        p * (2 - 4 * C ^ 2 - 2 * C * p⁻¹ - 2 * q * (p⁻¹ + C)) := by
      have : p ≠ 0 := by linarith
      field_simp; ring
    rw [h2]; exact mul_pos (by linarith) h1
  have hpoly : (p - q) * y * (x + 2 * (Real.sin (fth σ)) ^ 2) -
      2 * C * (1 + (p + q) * y * C + p * q * y ^ 2) =
      ((p - q) - 2 * C * p * q) * x ^ 2 +
      ((p - q) * (1 + 2 * (1 - C ^ 2)) - 2 * C ^ 2 * (p + q) - 4 * C * p * q) * x +
      ((p - q) * (2 * (1 - C ^ 2)) - 2 * C * (1 + (p + q) * C + p * q)) := by
    rw [hsc]; dsimp only [y]; ring
  have hpos_poly : 0 < (p - q) * y * (x + 2 * (Real.sin (fth σ)) ^ 2) -
      2 * C * (1 + (p + q) * y * C + p * q * y ^ 2) := by
    rw [hpoly]; nlinarith only [hc2, hc1, hc0, hx, sq_nonneg x]
  have hsin := sin_fth_pos σ
  have hCeq : -2 * Real.sin (fth σ) * Real.cos (fth σ) = 2 * C * Real.sin (fth σ) := by
    dsimp only [C]; ring
  rw [hCeq]
  nlinarith only [hpos_poly, hsin]

/-- Global fourth-quadrant invariance: `arg g(z_c(σ)(1 + x)) ∈ (-π/2, 0)` for ALL `σ ∈ ℝ, x ≥ 0`. -/
theorem arg_fg_ray_mem (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    -(Real.pi / 2) < Complex.arg (fg σ (fzc σ * (1 + (x : ℂ)))) ∧
    Complex.arg (fg σ (fzc σ * (1 + (x : ℂ)))) < 0 := by
  set S := ((u0Ray σ x).arg - Real.pi - fth σ) / 2 +
      (alphaRay σ x (fs σ) - alphaRay σ x (fr1 σ)⁻¹) / 2 +
      (alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹) / 2
  have h1_lt_s : (fr1 σ)⁻¹ < fs σ := by unfold fr1; rw [inv_inv]; exact fr1_inv_lt_fs σ
  have h2_lt_1 : (fr2 σ)⁻¹ < (fr1 σ)⁻¹ := by
    unfold fr1 fr2; rw [inv_inv, inv_inv]; exact fr1_inv_gt_fr2_inv σ
  have h2_lt_s : (fr2 σ)⁻¹ < fs σ := lt_trans h2_lt_1 h1_lt_s
  have ha1 : 0 < alphaRay σ x (fs σ) - alphaRay σ x (fr1 σ)⁻¹ :=
    sub_pos.mpr (alphaRay_strictMono hx (inv_pos.mpr (fr1_pos σ)) h1_lt_s)
  have ha2 : 0 < alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹ :=
    sub_pos.mpr (alphaRay_strictMono hx (inv_pos.mpr (fr2_pos σ)) h2_lt_s)
  have hS_mem : -(Real.pi / 2) < S ∧ S < 0 := by
    by_cases hA : 0 ≤ 1 - fsu σ * σ
    · have hcos : 0 ≤ Real.cos (fth σ) := by rw [cos_fth]; exact mul_nonneg hA (fR_pos σ).le
      have hu0 := arg_u0Ray_bounds_nonneg hx hcos
      have hdiscs : (0 < 4 * fs σ * (fr1 σ)⁻¹ * (fdc σ) ^ 2 -
          ((fs σ - (fr1 σ)⁻¹) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (7 / 2 : ℝ) ^ 2 * (fsu σ * fdc
            σ) ^ 2) -
          2 * (7 / 2 : ℝ) * (fs σ + (fr1 σ)⁻¹) * ((fs σ - (fr1 σ)⁻¹) / fsu σ) * (1 - fsu σ * σ) *
            fdc σ) ∧
        (0 < 4 * fs σ * (fr2 σ)⁻¹ * (fdc σ) ^ 2 -
          ((fs σ - (fr2 σ)⁻¹) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (1 / 3 : ℝ) ^ 2 * (fsu σ * fdc
            σ) ^ 2) -
          2 * (1 / 3 : ℝ) * (fs σ + (fr2 σ)⁻¹) * ((fs σ - (fr2 σ)⁻¹) / fsu σ) * (1 - fsu σ * σ) *
            fdc σ) := by
        by_cases hm2 : σ ≤ -2
        · exact case1_tail_discs hm2
        · by_cases h0 : σ ≤ 0
          · rcases checkZRange_sound (by norm_num) (by norm_num) (by norm_num) case1_boxes_neg
              (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hBmem, hBchk⟩
            exact case1_box_implies_discs (by norm_num) hBmem hBchk
          · have hhi := case1_sigma_le hA
            rcases checkZRange_sound (by norm_num) (by norm_num) (by norm_num) case1_boxes_pos
              (σ := σ) ⟨by norm_num; linarith, by norm_num; linarith⟩ with ⟨B, hBmem, hBchk⟩
            exact case1_box_implies_discs (by norm_num) hBmem hBchk
      have hlt1 := alphaRay_diff_lt_arctan hx (inv_pos.mpr (fr1_pos σ)) h1_lt_s (by norm_num : (0 :
        ℝ) < 7 / 2) hdiscs.1
      have hlt2 := alphaRay_diff_lt_arctan hx (inv_pos.mpr (fr2_pos σ)) h2_lt_s (by norm_num : (0 :
        ℝ) < 1 / 3) hdiscs.2
      have harc : Real.arctan (1 / (7 / 2 : ℝ)) + Real.arctan (1 / (1 / 3 : ℝ)) < Real.pi / 2 :=
        Real.arctan_add_arctan_lt_pi_div_two (by norm_num)
      have hm := fth_mem_Ioo σ
      exact ⟨by dsimp only [S]; linarith, by dsimp only [S]; linarith⟩
    · push Not at hA
      have hcos : Real.cos (fth σ) < 0 := by rw [cos_fth]; nlinarith [fR_pos σ]
      have hlo := case2_lower_bound hx hA
      have hu0_lt := (arg_u0Ray_sub_fth_neg hx hcos).1
      have hα_half : alphaRay σ x (fs σ) < Real.pi / 2 := by
        have hre : 0 < (1 - (fzc σ * (1 + (x : ℂ))) * (fs σ : ℂ)).re := by
          simp only [Complex.sub_re, Complex.one_re, Complex.one_im, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
            mul_zero, sub_zero, add_zero]
          have hfre : (fzc σ).re < 0 := by rw [fzc_re_eq]; nlinarith [sq_pos_of_pos (fR_pos σ)]
          have hprod : 0 < (-(fzc σ).re) * (1 + x) * fs σ :=
            mul_pos (mul_pos (by linarith) (by linarith)) (fs_pos σ)
          linarith
        have hgt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
        unfold alphaRay; linarith [(abs_lt.mp hgt).1]
      have hα1_pos := (alphaRay_mem_Ioo (σ := σ) hx (inv_pos.mpr (fr1_pos σ))).1
      have hα2_pos := (alphaRay_mem_Ioo (σ := σ) hx (inv_pos.mpr (fr2_pos σ))).1
      exact ⟨by dsimp only [S]; linarith, by dsimp only [S]; linarith⟩
  have hAng := arg_fg_ray_coe_angle σ hx
  have hEq := congrArg Real.Angle.toReal hAng
  have hS_ioc : S ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos, hS_mem.1], by linarith [Real.pi_pos, hS_mem.2]⟩
  dsimp only [S] at hS_ioc
  rw [Complex.arg_coe_angle_toReal_eq_arg,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hS_ioc] at hEq
  rw [hEq]; exact hS_mem

/-- Global phase enclosure: `ψ(σ) ∈ (-π, -π/2)` for ALL `σ ∈ ℝ` (total oscillation `< π/2`). -/
theorem fpsi_mem_Ioo (σ : ℝ) : -Real.pi < fpsi σ ∧ fpsi σ < -(Real.pi / 2) := by
  have h := arg_fg_ray_mem σ le_rfl
  simp only [Complex.ofReal_zero, add_zero, mul_one] at h
  unfold fpsi; constructor <;> linarith

/-- Right-tail phase bound: `ψ(σ) > -2π/3` for ALL `σ ≥ 2`. -/
theorem fpsi_gt_neg_two_pi_div_three {σ : ℝ} (hσ : 2 ≤ σ) : -(2 * Real.pi / 3) < fpsi σ := by
  suffices harg : Complex.arg (fg σ (fzc σ)) < -(Real.pi / 3) by unfold fpsi; linarith
  have hq4 : -(Real.pi / 2) < Complex.arg (fg σ (fzc σ)) ∧ Complex.arg (fg σ (fzc σ)) < 0 := by
    have h := arg_fg_ray_mem σ le_rfl; simpa using h
  have hg_ne : fg σ (fzc σ) ≠ 0 := by
    intro h; rw [h, Complex.arg_zero] at hq4; exact lt_irrefl 0 hq4.2
  have hsq_arg : Complex.arg ((fg σ (fzc σ)) ^ 2) = 2 * Complex.arg (fg σ (fzc σ)) := by
    rw [sq, Complex.arg_mul hg_ne hg_ne ⟨by linarith, by linarith [Real.pi_pos]⟩]; ring
  suffices h2 : Complex.arg ((fg σ (fzc σ)) ^ 2) < -(2 * Real.pi / 3) by linarith
  have htau5 : 5 ≤ ftau σ := by unfold ftau; nlinarith
  have htau_pos : 0 < ftau σ := by linarith
  have hst_pos : 0 < Real.sqrt (ftau σ) := Real.sqrt_pos.mpr htau_pos
  have hst_sq : (Real.sqrt (ftau σ)) ^ 2 = ftau σ := Real.sq_sqrt htau_pos.le
  have hσ_lt_st : σ < Real.sqrt (ftau σ) := by
    have : σ ^ 2 < (Real.sqrt (ftau σ)) ^ 2 := by rw [hst_sq]; unfold ftau; linarith
    nlinarith only [this, hσ, hst_pos]
  have hcube5 : 5 * (ftau σ) ^ 2 ≤ (ftau σ) ^ 3 := by nlinarith only [htau5]
  have hcube25 : 25 * ftau σ ≤ (ftau σ) ^ 3 := by nlinarith only [htau5, hcube5]
  have hsu_lb : (19 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ) < fsu σ := by
    have hsc : (9 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ) < σ * (ftau σ + 1 / 2) := by
      have hsq : ((9 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ)) ^ 2 < (σ * (ftau σ + 1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, hst_sq, mul_pow]
        have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
        rw [h2]; nlinarith only [htau5, hcube5, hcube25]
      have hL : 0 < (9 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ) := by positivity
      have hR : 0 < σ * (ftau σ + 1 / 2) := by positivity
      nlinarith only [hsq, hL, hR]
    unfold fsu; have hc := fc_gt_tau_add_half σ; nlinarith only [hsc, hc, hσ]
  have hsu_ge20 : 20 < fsu σ := by
    have hsq : (20 : ℝ) ^ 2 < ((19 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ)) ^ 2 := by
      rw [mul_pow, mul_pow, hst_sq]; nlinarith only [htau5, hcube5, hcube25]
    have hpos : 0 < (19 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ) := by positivity
    nlinarith only [hsq, hpos, hsu_lb]
  have hsu_inv_lt : (fsu σ)⁻¹ < 10 / (19 * ftau σ * Real.sqrt (ftau σ)) := by
    have h1 := inv_strictAnti₀ (by positivity : (0 : ℝ) < (19 / 10) * ftau σ * Real.sqrt (ftau σ))
      hsu_lb
    have hEq : ((19 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ))⁻¹ = 10 / (19 * ftau σ * Real.sqrt (ftau
      σ)) := by
      field_simp
    rwa [hEq] at h1
  have hσ_inv_su : σ * (fsu σ)⁻¹ < 10 / (19 * ftau σ) := by
    have h1 : σ * (fsu σ)⁻¹ < Real.sqrt (ftau σ) * (10 / (19 * ftau σ * Real.sqrt (ftau σ))) :=
      mul_lt_mul'' hσ_lt_st hsu_inv_lt (by linarith) (inv_pos.mpr (fsu_pos σ)).le
    have hEq : Real.sqrt (ftau σ) * (10 / (19 * ftau σ * Real.sqrt (ftau σ))) = 10 / (19 * ftau σ)
      := by
      have := hst_pos.ne'; field_simp
    linarith
  set a := σ - (fsu σ)⁻¹
  have ha_pos : 0 < a := by
    have h1 : (fsu σ)⁻¹ < 1 / 20 := by
      rw [one_div]; exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 20) hsu_ge20
    linarith
  have ha_lt_σ : a < σ := by linarith [inv_pos.mpr (fsu_pos σ)]
  set t1 := (fdc σ - Real.sqrt 3 * a) / (Real.sqrt 3 * fdc σ + a)
  set t2 := (fc σ - σ ^ 2) / (σ * fdc σ)
  set t3 := fdc σ / (fsu σ + σ)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdc_lb : 3 * ftau σ + 3 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdc_gt_sq3a : Real.sqrt 3 * a < fdc σ := by
    have : (Real.sqrt 3 * a) ^ 2 < (fdc σ) ^ 2 := by
      rw [mul_pow, hsqrt3_sq]
      have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      nlinarith only [hdc_lb, h2, ha_pos, ha_lt_σ]
    nlinarith only [this, fdc_pos σ, hsqrt3_pos, ha_pos]
  have ht1_den_pos : 0 < Real.sqrt 3 * fdc σ + a :=
    add_pos (mul_pos hsqrt3_pos (fdc_pos σ)) ha_pos
  have ht1_pos : 0 < t1 := div_pos (by linarith) ht1_den_pos
  have ht1_lt : t1 < 1 / (2 * ftau σ) := by
    dsimp only [t1]
    rw [div_lt_div_iff₀ ht1_den_pos (by linarith)]
    suffices hsq : (2 * ftau σ * fdc σ - a) ^ 2 < (Real.sqrt 3 * (2 * ftau σ * a + fdc σ)) ^ 2 by
      have hR : 0 < Real.sqrt 3 * (2 * ftau σ * a + fdc σ) :=
        mul_pos hsqrt3_pos (add_pos (mul_pos (by linarith) ha_pos) (fdc_pos σ))
      nlinarith only [hsq, hR]
    rw [mul_pow, hsqrt3_sq]
    have hdiff : 3 * (2 * ftau σ * a + fdc σ) ^ 2 - (2 * ftau σ * fdc σ - a) ^ 2 =
        4 * (ftau σ) ^ 2 * (3 * a ^ 2 - (fdc σ) ^ 2) + 16 * ftau σ * a * fdc σ +
        (3 * (fdc σ) ^ 2 - a ^ 2) := by ring
    rw [← sub_pos, hdiff]
    have ha2_lb : ftau σ - 1 - 20 / (19 * ftau σ) < a ^ 2 := by
      have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have h3 : a ^ 2 = σ ^ 2 - 2 * (σ * (fsu σ)⁻¹) + (fsu σ)⁻¹ ^ 2 := by dsimp only [a]; ring
      have h20 : 2 * (10 / (19 * ftau σ)) = 20 / (19 * ftau σ) := by ring
      nlinarith only [h2, h3, h20, hσ_inv_su, sq_nonneg (fsu σ)⁻¹]
    have h3a2 : -24 * (ftau σ) ^ 2 - 16 * ftau σ < 4 * (ftau σ) ^ 2 * (3 * a ^ 2 - (fdc σ) ^ 2) :=
      by
      have hc := fc_lt_S1 σ
      have h34 : 2 * (3 / (8 * ftau σ)) = 3 / (4 * ftau σ) := by ring
      have hdc_ub : (fdc σ) ^ 2 < 3 * ftau σ + 3 + 3 / (4 * ftau σ) := by rw [fdc_sq]; linarith
      have hgap : -6 - 4 / ftau σ < 3 * a ^ 2 - (fdc σ) ^ 2 := by
        have hfrac : 3 * (20 / (19 * ftau σ)) + 3 / (4 * ftau σ) < 4 / ftau σ := by
          have : 4 / ftau σ - (3 * (20 / (19 * ftau σ)) + 3 / (4 * ftau σ)) = 7 / (76 * ftau σ) :=
            by
            field_simp; ring
          have hpos : 0 < 7 / (76 * ftau σ) := by positivity
          linarith
        linarith
      have hmul := mul_lt_mul_of_pos_left hgap (by positivity : 0 < 4 * (ftau σ) ^ 2)
      have hEq : 4 * (ftau σ) ^ 2 * (-6 - 4 / ftau σ) = -24 * (ftau σ) ^ 2 - 16 * ftau σ := by
        field_simp; ring
      linarith
    have hadc : (8 / 5 : ℝ) * ftau σ < a * fdc σ := by
      have hsq : ((8 / 5 : ℝ) * ftau σ) ^ 2 < (a * fdc σ) ^ 2 := by
        have hpos_a2 : 0 < ftau σ - 1 - 20 / (19 * ftau σ) := by
          have : 20 / (19 * ftau σ) ≤ 4 / 19 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith
        have hmul : (ftau σ - 1 - 20 / (19 * ftau σ)) * (3 * ftau σ + 3) < a ^ 2 * (fdc σ) ^ 2 :=
          mul_lt_mul'' ha2_lb hdc_lb hpos_a2.le (by linarith)
        have hEq : (ftau σ - 1 - 20 / (19 * ftau σ)) * (3 * ftau σ + 3) =
            3 * (ftau σ) ^ 2 - 117 / 19 - 60 / (19 * ftau σ) := by field_simp; ring
        have h60 : 60 / (19 * ftau σ) ≤ 12 / 19 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        rw [mul_pow]; nlinarith only [hmul, hEq, h60, htau5]
      have hprod_pos : 0 < a * fdc σ := mul_pos ha_pos (fdc_pos σ)
      nlinarith only [hsq, hprod_pos, htau5]
    have h3dc : 8 * ftau σ + 10 < 3 * (fdc σ) ^ 2 - a ^ 2 := by
      have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
      have ha2_ub : a ^ 2 < ftau σ - 1 := by nlinarith only [ha_pos, ha_lt_σ, h2]
      linarith
    nlinarith only [h3a2, hadc, h3dc, htau5]
  have ht2_pos : 0 < t2 := by
    have hc := fc_gt_tau_add_half σ
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    exact div_pos (by linarith) (mul_pos (by linarith) (fdc_pos σ))
  have ht2_lt : t2 < 19 / (20 * ftau σ) := by
    dsimp only [t2]
    rw [div_lt_div_iff₀ (mul_pos (by linarith) (fdc_pos σ)) (by linarith)]
    have hc := fc_lt_S1 σ
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hnum : (fc σ - σ ^ 2) * (20 * ftau σ) < 30 * ftau σ + 15 / 2 := by
      have h1 : fc σ - σ ^ 2 < 3 / 2 + 3 / (8 * ftau σ) := by linarith
      have hmul := mul_lt_mul_of_pos_right h1 (by linarith : 0 < 20 * ftau σ)
      have hEq : (3 / 2 + 3 / (8 * ftau σ)) * (20 * ftau σ) = 30 * ftau σ + 15 / 2 := by
        field_simp; ring
      linarith
    have hrhs : 30 * ftau σ + 15 / 2 < 19 * (σ * fdc σ) := by
      have hsq : (30 * ftau σ + 15 / 2) ^ 2 < (19 * (σ * fdc σ)) ^ 2 := by
        rw [mul_pow, mul_pow, h2]
        have h1 : (ftau σ - 1) * (3 * ftau σ + 3) < (ftau σ - 1) * (fdc σ) ^ 2 :=
          mul_lt_mul_of_pos_left hdc_lb (by linarith)
        nlinarith only [h1, htau5]
      have hpos : 0 < 19 * (σ * fdc σ) := mul_pos (by norm_num) (mul_pos (by linarith) (fdc_pos σ))
      nlinarith only [hsq, hpos, htau5]
    linarith
  have ht3_pos : 0 < t3 := div_pos (fdc_pos σ) (by linarith [fsu_pos σ])
  have ht3_gt : 4 / (5 * ftau σ) < t3 := by
    dsimp only [t3]
    rw [div_lt_div_iff₀ (by linarith) (by linarith [fsu_pos σ])]
    have hsu_ub : fsu σ + σ < Real.sqrt (ftau σ) * (2 * ftau σ + 3 / 2 + 3 / (8 * ftau σ)) := by
      have hc := fc_lt_S1 σ
      have hσc : σ * fc σ < Real.sqrt (ftau σ) * (ftau σ + 1 / 2 + 3 / (8 * ftau σ)) :=
        mul_lt_mul'' hσ_lt_st hc (by linarith) (fc_pos σ).le
      unfold fsu; linarith
    suffices h4 : 4 * (Real.sqrt (ftau σ) * (2 * ftau σ + 3 / 2 + 3 / (8 * ftau σ))) <
        fdc σ * (5 * ftau σ) by linarith
    have hsq : (4 * (Real.sqrt (ftau σ) * (2 * ftau σ + 3 / 2 + 3 / (8 * ftau σ)))) ^ 2 <
        (fdc σ * (5 * ftau σ)) ^ 2 := by
      have hL : (4 * (Real.sqrt (ftau σ) * (2 * ftau σ + 3 / 2 + 3 / (8 * ftau σ)))) ^ 2 =
          64 * (ftau σ) ^ 3 + 96 * (ftau σ) ^ 2 + 60 * ftau σ + 18 + 9 / (4 * ftau σ) := by
        rw [mul_pow, mul_pow, hst_sq]; field_simp; ring
      have h9 : 9 / (4 * ftau σ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hR : 75 * (ftau σ) ^ 3 + 75 * (ftau σ) ^ 2 < (fdc σ * (5 * ftau σ)) ^ 2 := by
        rw [mul_pow, mul_pow]; nlinarith only [hdc_lb, htau5, sq_pos_of_pos htau_pos]
      rw [hL]; nlinarith only [hR, h9, htau5, hcube5, hcube25]
    have hposR : 0 < fdc σ * (5 * ftau σ) := mul_pos (fdc_pos σ) (by linarith)
    have hposL : 0 < 4 * (Real.sqrt (ftau σ) * (2 * ftau σ + 3 / 2 + 3 / (8 * ftau σ))) := by
      positivity
    nlinarith only [hsq, hposL, hposR]
  have ht3_lt : t3 < (Real.sqrt 3)⁻¹ := by
    dsimp only [t3]
    rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith [fsu_pos σ]) hsqrt3_pos, one_mul]
    have hsq : (fdc σ * Real.sqrt 3) ^ 2 < (fsu σ + σ) ^ 2 := by
      rw [mul_pow, hsqrt3_sq]
      have hdc_ub : (fdc σ) ^ 2 < 3 * ftau σ + 4 := by rw [fdc_sq]; linarith [fc_lt_tau_add_one σ]
      have hsu2 : (19 / 10 : ℝ) ^ 2 * (ftau σ) ^ 3 < (fsu σ) ^ 2 := by
        have h1 : ((19 / 10 : ℝ) * ftau σ * Real.sqrt (ftau σ)) ^ 2 < (fsu σ) ^ 2 :=
          pow_lt_pow_left₀ hsu_lb (by positivity) (by norm_num)
        rw [mul_pow, mul_pow, hst_sq] at h1; linarith
      nlinarith only [hdc_ub, hsu2, hcube25, htau5, hσ, fsu_pos σ]
    nlinarith only [hsq, fdc_pos σ, hsqrt3_pos, fsu_pos σ, hσ]
  have ht3_lt1 : t3 < 1 := lt_trans ht3_lt (by
    rw [inv_lt_one_iff₀]; right; have : (1 : ℝ) ^ 2 < (Real.sqrt 3) ^ 2 := by
      rw [hsqrt3_sq]; norm_num
    nlinarith only [this, hsqrt3_pos])
  have harctan_lt : Real.arctan t1 + Real.arctan t2 < 2 * Real.arctan t3 := by
    have ht1_10 : t1 < 1 / 10 := lt_of_lt_of_le ht1_lt (by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have ht2_19 : t2 < 19 / 100 := lt_of_lt_of_le ht2_lt (by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have hprod1 : t1 * t2 < 1 := by nlinarith only [ht1_pos, ht2_pos, ht1_10, ht2_19]
    rw [Real.arctan_add hprod1, Real.two_mul_arctan (by linarith) ht3_lt1,
      Real.arctan_lt_arctan_iff]
    have hden1 : 29 / 32 < 1 - t1 * t2 := by nlinarith only [ht1_pos, ht2_pos, ht1_10, ht2_19]
    have hsum : t1 + t2 < 29 / (20 * ftau σ) := by
      have : 1 / (2 * ftau σ) + 19 / (20 * ftau σ) = 29 / (20 * ftau σ) := by field_simp; ring
      linarith
    have hL : (t1 + t2) / (1 - t1 * t2) < 8 / (5 * ftau σ) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have h1 : (t1 + t2) * (5 * ftau σ) < 29 / 4 := by
        have hmul := mul_lt_mul_of_pos_right hsum (by linarith : 0 < 5 * ftau σ)
        have hEq : 29 / (20 * ftau σ) * (5 * ftau σ) = 29 / 4 := by field_simp; ring
        linarith
      linarith
    have hR : 8 / (5 * ftau σ) < 2 * t3 / (1 - t3 ^ 2) := by
      have h85 : 2 * (4 / (5 * ftau σ)) = 8 / (5 * ftau σ) := by ring
      have h1 : 8 / (5 * ftau σ) < 2 * t3 := by linarith
      have hden3 : 0 < 1 - t3 ^ 2 := by nlinarith only [ht3_pos, ht3_lt1]
      have h2 : 2 * t3 < 2 * t3 / (1 - t3 ^ 2) := by
        rw [lt_div_iff₀ hden3]; nlinarith only [ht3_pos, sq_pos_of_pos ht3_pos]
      linarith
    linarith
  set z1 : ℂ := ((-fdc σ : ℝ) : ℂ) + (a : ℂ) * Complex.I
  set z2 : ℂ := ((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * Complex.I
  set z3 : ℂ := ((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * Complex.I
  have hz1_ne : z1 ≠ 0 := by
    intro h; have h0 := congrArg Complex.im h
    simp only [z1, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at h0
    linarith
  have hz2_ne : z2 ≠ 0 := by
    intro h; have h0 := congrArg Complex.im h
    simp only [z2, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at h0
    exact (mul_pos (by linarith : 0 < σ) (fdc_pos σ)).ne' h0
  have hz3_ne : z3 ≠ 0 := by
    intro h; have h0 := congrArg Complex.im h
    simp only [z3, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at h0
    exact (fdc_pos σ).ne' h0
  have hsq_eq : (fg σ (fzc σ)) ^ 2 =
      (((2 * fdc σ / (fsu σ) ^ 2 : ℝ) : ℂ)) * (z1 * z2 / z3 ^ 2) := by
    rw [fg_zc_sq]
    have hfzci : -Complex.I * fzcInv σ = (fsu σ : ℂ) * z1 := by
      have hre_im : fzcInv σ = ((1 - fsu σ * σ : ℝ) : ℂ) - ((fsu σ * fdc σ : ℝ) : ℂ) * Complex.I :=
        by
        apply Complex.ext <;> simp [fzcInv]
      have ha_mul : fsu σ * a = fsu σ * σ - 1 := by
        dsimp only [a]; have := (fsu_pos σ).ne'; field_simp
      have ha_mulC : (fsu σ : ℂ) * (a : ℂ) = (fsu σ : ℂ) * (σ : ℂ) - 1 := by exact_mod_cast ha_mul
      rw [hre_im]; dsimp only [z1]; push_cast
      linear_combination -Complex.I * ha_mulC + (fsu σ : ℂ) * (fdc σ : ℂ) * Complex.I_sq
    have hsu_ne : (fsu σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fsu_pos σ).ne'
    have hz3_sq_ne : z3 ^ 2 ≠ 0 := pow_ne_zero 2 hz3_ne
    have hrew : -2 * Complex.I * (fdc σ : ℂ) * fzcInv σ * z2 =
        2 * (fdc σ : ℂ) * (-Complex.I * fzcInv σ) * z2 := by ring
    change (-2 * Complex.I * (fdc σ : ℂ) * fzcInv σ * z2) / ((fsu σ : ℂ) ^ 3 * z3 ^ 2) = _
    rw [hrew, hfzci]; push_cast; field_simp [hsu_ne, hz3_sq_ne]
  have hz1_ang : ((z1.arg : ℝ) : Real.Angle) = ((5 * Real.pi / 6 + Real.arctan t1 : ℝ) : Real.Angle)
    := by
    set e56 := Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
    set w1 := z1 * Complex.exp (-(((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I))
    have he56_ne : e56 ≠ 0 := Complex.exp_ne_zero _
    have hw1_ne : w1 ≠ 0 := mul_ne_zero hz1_ne (Complex.exp_ne_zero _)
    have hz1_fac : z1 = e56 * w1 := by
      dsimp only [e56, w1]; rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
        mul_one]
    have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_six]
    have hsin56 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show (5 * Real.pi / 6 : ℝ) = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    have hexp_neg : Complex.exp (-(((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)) =
        ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hcos56, hsin56]
      push_cast; ring
    have hw1_re : w1.re = (Real.sqrt 3 * fdc σ + a) / 2 := by
      dsimp only [w1]; rw [hexp_neg]
      simp only [z1, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hw1_im : w1.im = (fdc σ - Real.sqrt 3 * a) / 2 := by
      dsimp only [w1]; rw [hexp_neg]
      simp only [z1, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hw1_re_pos : 0 < w1.re := by rw [hw1_re]; linarith
    have hw1_arg : w1.arg = Real.arctan t1 := by
      have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re_pos))
      rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg, hw1_im, hw1_re]
      congr 1; dsimp only [t1]; field_simp
    have he56_arg : e56.arg = 5 * Real.pi / 6 := by
      dsimp only [e56]; rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hz1_fac, Complex.arg_mul_coe_angle he56_ne hw1_ne, he56_arg, hw1_arg, Real.Angle.coe_add]
  have hz2_ang : ((z2.arg : ℝ) : Real.Angle) = ((Real.pi / 2 + Real.arctan t2 : ℝ) : Real.Angle) :=
    by
    set w2 := z2 * (-Complex.I)
    have hw2_ne : w2 ≠ 0 := mul_ne_zero hz2_ne (neg_ne_zero.mpr Complex.I_ne_zero)
    have hz2_fac : z2 = Complex.I * w2 := by
      dsimp only [w2]; linear_combination z2 * Complex.I_sq
    have hw2_re : w2.re = σ * fdc σ := by
      simp only [w2, z2, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have hw2_im : w2.im = fc σ - σ ^ 2 := by
      simp only [w2, z2, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      ring
    have hw2_re_pos : 0 < w2.re := by rw [hw2_re]; exact mul_pos (by linarith) (fdc_pos σ)
    have hw2_arg : w2.arg = Real.arctan t2 := by
      have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw2_re_pos))
      rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg, hw2_im, hw2_re]
    rw [hz2_fac, Complex.arg_mul_coe_angle Complex.I_ne_zero hw2_ne, Complex.arg_I, hw2_arg,
      Real.Angle.coe_add]
  have hz3_arg : z3.arg = Real.arctan t3 := by
    have hre : z3.re = fsu σ + σ := by
      simp only [z3, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have him : z3.im = fdc σ := by
      simp only [z3, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hre_pos : 0 < z3.re := by rw [hre]; linarith [fsu_pos σ]
    have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
    rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg, him, hre]
  set A := -(2 * Real.pi / 3) + Real.arctan t1 + Real.arctan t2 - 2 * Real.arctan t3
  have hAng : ((((fg σ (fzc σ)) ^ 2).arg : ℝ) : Real.Angle) = (A : Real.Angle) := by
    have hc_pos : 0 < 2 * fdc σ / (fsu σ) ^ 2 :=
      div_pos (mul_pos (by norm_num) (fdc_pos σ)) (sq_pos_of_pos (fsu_pos σ))
    rw [hsq_eq, Complex.arg_real_mul _ hc_pos,
      Complex.arg_div_coe_angle (mul_ne_zero hz1_ne hz2_ne) (pow_ne_zero 2 hz3_ne),
      Complex.arg_mul_coe_angle hz1_ne hz2_ne, sq, Complex.arg_mul_coe_angle hz3_ne hz3_ne,
      hz1_ang, hz2_ang, hz3_arg]
    push_cast [← Real.Angle.coe_add, ← Real.Angle.coe_sub]
    have hshift : (5 * Real.pi / 6 + Real.arctan t1) + (Real.pi / 2 + Real.arctan t2) -
        (Real.arctan t3 + Real.arctan t3) = A + 2 * Real.pi := by dsimp only [A]; ring
    rw [hshift, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  have hA_lt : A < -(2 * Real.pi / 3) := by dsimp only [A]; linarith
  have hA_gt : -Real.pi < A := by
    have h1 : 0 < Real.arctan t1 := Real.arctan_pos.mpr ht1_pos
    have h2 : 0 < Real.arctan t2 := Real.arctan_pos.mpr ht2_pos
    have h3 : Real.arctan t3 < Real.pi / 6 := by
      rw [← Real.arctan_inv_sqrt_three]; exact Real.arctan_lt_arctan_iff.mpr ht3_lt
    dsimp only [A]; linarith
  have hEq := congrArg Real.Angle.toReal hAng
  rw [Complex.arg_coe_angle_toReal_eq_arg,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨hA_gt, by linarith [Real.pi_pos]⟩] at hEq
  rw [hEq]; exact hA_lt

end RealRooted.BigDescents132.Lee
