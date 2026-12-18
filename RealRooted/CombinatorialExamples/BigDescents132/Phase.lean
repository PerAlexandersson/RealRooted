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

/-- The difference of two ray phases as a single arctangent. -/
private theorem alphaRay_diff_lt_arctan_eq {σ x w₁ w₂ : ℝ} (hx : 0 ≤ x) (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂)
    (hre : 0 < 1 - (w₂ + w₁) * (1 + x) * (fzc σ).re + w₁ * w₂ * (1 + x) ^ 2 * fR σ ^ 2) :
    alphaRay σ x w₂ - alphaRay σ x w₁ = Real.arctan ((w₂ - w₁) * (1 + x) * (fzc σ).im /
      (1 - (w₂ + w₁) * (1 + x) * (fzc σ).re + w₁ * w₂ * (1 + x) ^ 2 * fR σ ^ 2)) := by
  have h1 := ray_factor_im_neg (σ := σ) hx hw₁
  have h2 := ray_factor_im_neg (σ := σ) hx hw₂
  have a2 := Complex.arg_neg_iff.mpr h2
  have hc : (starRingEnd ℂ (1 - fzc σ * (1 + (x : ℂ)) * (w₂ : ℂ))).arg =
      -(1 - fzc σ * (1 + (x : ℂ)) * (w₂ : ℂ)).arg := by
    simp only [Complex.arg_conj, (a2.trans Real.pi_pos).ne, ↓reduceIte]
  have hP : ((1 - fzc σ * (1 + (x : ℂ)) * (w₁ : ℂ)) *
      starRingEnd ℂ (1 - fzc σ * (1 + (x : ℂ)) * (w₂ : ℂ))).arg =
      alphaRay σ x w₂ - alphaRay σ x w₁ := by
    have := Complex.neg_pi_lt_arg (1 - fzc σ * (1 + (x : ℂ)) * (w₁ : ℂ))
    have := Complex.neg_pi_lt_arg (1 - fzc σ * (1 + (x : ℂ)) * (w₂ : ℂ))
    unfold alphaRay
    rw [Complex.arg_mul (fun h => by simp [h] at h1)
      ((map_ne_zero _).mpr fun h => by simp [h] at h2), hc]
    · ring
    · rw [hc]; constructor <;> linarith [Complex.arg_neg_iff.mpr h1]
  set P := (1 - fzc σ * (1 + (x : ℂ)) * (w₁ : ℂ)) *
    starRingEnd ℂ (1 - fzc σ * (1 + (x : ℂ)) * (w₂ : ℂ))
  have hre' : P.re = 1 - (w₂ + w₁) * (1 + x) * (fzc σ).re + w₁ * w₂ * (1 + x) ^ 2 * fR σ ^ 2 := by
    simp [P, Complex.mul_re, Complex.mul_im, fR, Complex.sq_norm, Complex.normSq_apply]; ring
  have him : P.im = (w₂ - w₁) * (1 + x) * (fzc σ).im := by
    simp [P, Complex.mul_re, Complex.mul_im]; ring
  have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre' ▸ hre)))
  rw [← hP, ← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg, hre', him]

theorem alphaRay_diff_lt_arctan {σ x w₁ w₂ k : ℝ} (hx : 0 ≤ x) (hw₁ : 0 < w₁) (h12 : w₁ < w₂)
    (hk : 0 < k)
    (hdisc : 0 < 4 * w₂ * w₁ * (fdc σ) ^ 2 -
      ((w₂ - w₁) / fsu σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + k ^ 2 * (fsu σ * fdc σ) ^ 2) -
      2 * k * (w₂ + w₁) * ((w₂ - w₁) / fsu σ) * (1 - fsu σ * σ) * fdc σ) :
    alphaRay σ x w₂ - alphaRay σ x w₁ < Real.arctan (1 / k) := by
  have hw₂ : 0 < w₂ := hw₁.trans h12
  have hsu := fsu_pos σ
  have hlt : k * ((w₂ - w₁) * (1 + x) * (fsu σ * fdc σ)) < (1 - fsu σ * σ) ^ 2 +
      (fsu σ * fdc σ) ^ 2 - (w₂ + w₁) * (1 + x) * (1 - fsu σ * σ) + w₁ * w₂ * (1 + x) ^ 2 := by
    obtain ⟨d, rfl⟩ : ∃ d, w₂ = w₁ + d * fsu σ :=
      ⟨(w₂ - w₁) / fsu σ, by rw [div_mul_cancel₀ _ hsu.ne']; ring⟩
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hsu.ne'] at hdisc
    nlinarith [sq_nonneg (2 * w₁ * (w₁ + d * fsu σ) * (1 + x) - ((w₁ + d * fsu σ + w₁) *
      (1 - fsu σ * σ) + k * (d * fsu σ) * (fsu σ * fdc σ))), mul_pos (pow_pos hsu 2) hdisc,
      mul_pos hw₁ hw₂]
  have hR2 : fR σ ^ 2 * ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) = 1 := by
    rw [← fR_inv_sq, ← mul_pow, mul_inv_cancel₀ (fR_pos σ).ne', one_pow]
  have him : 0 < (w₂ - w₁) * (1 + x) * (fzc σ).im :=
    mul_pos (mul_pos (by linarith) (by linarith)) (fzc_im_pos σ)
  have hden : k * ((w₂ - w₁) * (1 + x) * (fzc σ).im) <
      1 - (w₂ + w₁) * (1 + x) * (fzc σ).re + w₁ * w₂ * (1 + x) ^ 2 * fR σ ^ 2 := by
    rw [fzc_re_eq, fzc_im_eq]
    linear_combination mul_lt_mul_of_pos_left hlt (pow_pos (fR_pos σ) 2) + hR2
  rw [alphaRay_diff_lt_arctan_eq hx hw₁ hw₂ ((mul_pos hk him).trans hden),
    Real.arctan_lt_arctan_iff, div_lt_div_iff₀ ((mul_pos hk him).trans hden) hk]
  linarith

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
  have ht : 5 ≤ ftau σ := by unfold ftau; nlinarith only [hσ]
  have hs := Real.sq_sqrt (ftau_pos σ).le
  have hs0 := Real.sqrt_nonneg (ftau σ)
  have hs2 : 2 < Real.sqrt (ftau σ) := by nlinarith only [hs, hs0, ht]
  have hsa : -σ < Real.sqrt (ftau σ) := by
    nlinarith only [hs, hs0, hσ, show σ ^ 2 = ftau σ - 1 by unfold ftau; ring]
  have hdr := fdr_gt_abs σ
  rw [abs_of_neg (by linarith)] at hdr
  have hdr' := fdr_lt_sqrt_tau σ
  have hsu := fsu_pos σ
  have hdc := fdc_pos σ
  have hdc2 : 3 * ftau σ + 3 < fdc σ ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ]
  have hdcs : fdc σ < 2 * Real.sqrt (ftau σ) := by
    nlinarith only [fdc_sq σ, fc_lt_tau_add_one σ, hdc, hs, hs0, ht]
  have hH : fsu σ * ftau σ * (Real.sqrt (ftau σ) - σ) < 1 := by
    linarith only [fsu_mul_conj σ, mul_pos (mul_pos hsu (by linarith : (0 : ℝ) < -σ))
      (by linarith [fc_gt_tau_add_half σ] : 0 < fc σ - ftau σ)]
  have hst := mul_pos hsu (ftau_pos σ)
  have he : fsu σ * ftau σ * 4 < 1 := by nlinarith only [hH, hst, hs2, hσ]
  have hea : fsu σ * -σ * ftau σ * 2 < 1 := by nlinarith only [hH, hst, hsa]
  have hedr : fsu σ * (fdr σ - σ) * ftau σ < 1 := by nlinarith only [hH, hst, hdr']
  have hedc : fsu σ * fdc σ < 1 / 4 := by
    nlinarith only [mul_lt_mul_of_pos_left hdcs hsu, mul_lt_mul_of_pos_left hs2 (mul_pos hsu
      (by linarith : 0 < Real.sqrt (ftau σ))), he, congrArg (fsu σ * ·) hs]
  have hw1 : (fr1 σ)⁻¹ = 1 + fsu σ * (σ + fdr σ) := by unfold fr1; rw [inv_inv]
  have hw2 : (fr2 σ)⁻¹ = 1 + fsu σ * (σ - fdr σ) := by unfold fr2; rw [inv_inv]
  have hfs : fs σ = 1 + fsu σ ^ 2 := rfl
  have hd1 : 0 < fsu σ - σ - fdr σ := by nlinarith only [fr1_inv_lt_fs σ, hfs, hsu]
  dsimp only
  rw [hw1, hw2, hfs, show (1 + fsu σ ^ 2 - (1 + fsu σ * (σ + fdr σ))) / fsu σ =
    fsu σ - σ - fdr σ by field_simp; ring, show (1 + fsu σ ^ 2 - (1 + fsu σ * (σ - fdr σ))) /
    fsu σ = fsu σ - σ + fdr σ by field_simp; ring]
  have hσe := mul_pos hsu (by linarith : (0 : ℝ) < -σ)
  have hA : 1 - fsu σ * σ < 11 / 10 := by nlinarith only [hea, ht, hσe]
  have he20 : fsu σ < 1 / 20 := by nlinarith only [he, ht, hsu]
  have hA2 : (1 - fsu σ * σ) ^ 2 < 121 / 100 := by nlinarith only [hA, hσe]
  have hedc2 : (fsu σ * fdc σ) ^ 2 < 1 / 16 := by nlinarith only [hedc, mul_pos hsu hdc]
  have hA0 : 0 < 1 - fsu σ * σ := by nlinarith only [hsu, hσ]
  constructor
  · have hw : 0 < fsu σ * (σ + fdr σ) := mul_pos hsu (by linarith)
    have hdd : (fsu σ - σ - fdr σ) * fdc σ < 1 / 4 := by
      nlinarith only [mul_lt_mul_of_pos_right (by linarith : fsu σ - σ - fdr σ < fsu σ) hdc, hedc]
    have h1 : 72 < 4 * (1 + fsu σ ^ 2) * (1 + fsu σ * (σ + fdr σ)) * fdc σ ^ 2 := by
      have : 1 ≤ (1 + fsu σ ^ 2) * (1 + fsu σ * (σ + fdr σ)) := by
        nlinarith only [hw, mul_nonneg (sq_nonneg (fsu σ)) hw.le, sq_nonneg (fsu σ)]
      nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (fdc σ)), hdc2, ht]
    have h2 : (fsu σ - σ - fdr σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (7 / 2) ^ 2 * (fsu σ * fdc σ) ^ 2)
        < 1 := by
      have hd2 : (fsu σ - σ - fdr σ) ^ 2 < 1 / 400 := by nlinarith only [hd1, he20, hdr]
      nlinarith only [mul_lt_mul'' hd2 (by linarith : (1 - fsu σ * σ) ^ 2 + (7 / 2) ^ 2 *
        (fsu σ * fdc σ) ^ 2 < 2) (sq_nonneg _) (by positivity)]
    have h3 : 2 * (7 / 2) * (1 + fsu σ ^ 2 + (1 + fsu σ * (σ + fdr σ))) * (fsu σ - σ - fdr σ) *
        (1 - fsu σ * σ) * fdc σ < 16 := by
      have hW : 0 < 1 + fsu σ ^ 2 + (1 + fsu σ * (σ + fdr σ)) := by positivity
      have hX : (1 + fsu σ ^ 2 + (1 + fsu σ * (σ + fdr σ))) * (1 - fsu σ * σ) < 12 / 5 := by
        nlinarith only [mul_lt_mul'' (by nlinarith only [hd1, he20, hsu] : 1 + fsu σ ^ 2 +
          (1 + fsu σ * (σ + fdr σ)) < 21 / 10) hA hW.le hA0.le]
      nlinarith only [mul_lt_mul'' hX hdd (mul_pos hW hA0).le (mul_pos hd1 hdc).le]
    linarith only [h1, h2, h3]
  · have hw2 : 0 < 1 + fsu σ * (σ - fdr σ) := by rw [← hw2]; exact inv_pos.2 (fr2_pos σ)
    have hw21 : fsu σ * (σ - fdr σ) < 0 := mul_neg_of_pos_of_neg hsu (by linarith)
    have hd2 : 0 < fsu σ - σ + fdr σ := by linarith
    have hd2s : fsu σ - σ + fdr σ < 41 / 20 * Real.sqrt (ftau σ) := by linarith
    have h1 : 12 * ftau σ - 12 / 5 <
        4 * (1 + fsu σ ^ 2) * (1 + fsu σ * (σ - fdr σ)) * fdc σ ^ 2 := by
      nlinarith only [mul_lt_mul_of_pos_right (by linarith : ftau σ - 1 <
        (1 + fsu σ * (σ - fdr σ)) * ftau σ) (pow_pos hdc 2), mul_le_mul_of_nonneg_left hdc2.le
        (by linarith : 0 ≤ ftau σ - 1), ht, mul_nonneg (sq_nonneg (fsu σ)) (mul_pos hw2
        (pow_pos hdc 2)).le]
    have h2 : (fsu σ - σ + fdr σ) ^ 2 * ((1 - fsu σ * σ) ^ 2 + (1 / 3) ^ 2 * (fsu σ * fdc σ) ^ 2)
        < 513 / 100 * ftau σ := by
      have := mul_lt_mul'' (by nlinarith only [hd2, hd2s, hs] : (fsu σ - σ + fdr σ) ^ 2 <
        1681 / 400 * ftau σ) (by linarith : (1 - fsu σ * σ) ^ 2 + (1 / 3) ^ 2 *
        (fsu σ * fdc σ) ^ 2 < 122 / 100) (sq_nonneg _) (by positivity)
      linarith only [this, ht]
    have h3 : 2 * (1 / 3) * (1 + fsu σ ^ 2 + (1 + fsu σ * (σ - fdr σ))) * (fsu σ - σ + fdr σ) *
        (1 - fsu σ * σ) * fdc σ < 632 / 100 * ftau σ := by
      have hW : 0 < 1 + fsu σ ^ 2 + (1 + fsu σ * (σ - fdr σ)) := by positivity
      have hX := mul_lt_mul'' (by nlinarith only [hw21, he20, hsu] : 1 + fsu σ ^ 2 +
        (1 + fsu σ * (σ - fdr σ)) < 201 / 100) hA hW.le hA0.le
      have hY := mul_lt_mul'' hd2s hdcs hd2.le hdc.le
      nlinarith only [mul_lt_mul'' hX hY (mul_pos hW hA0).le (mul_pos hd2 hdc).le, hs, ht]
    linarith only [h1, h2, h3, ht]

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
  rcases hmem with ⟨hsig, _, _, hsu, hdr, hdc⟩
  have hone : (ZIv.const S 1).Mem S (1 : ℝ) := by simpa only [Int.cast_one] using ZIv.mem_const hS 1
  have hA := ZIv.mem_sub hone (ZIv.mem_mul hS hsu hsig)
  have hwa : (ZIv.const S 1 |>.add (B.suIv.sq S)).Mem S (fs σ) :=
    ZIv.mem_add hone (ZIv.mem_sq hS hsu)
  have key := fun {wrI diffI : ZIv} {wr diff : ℝ} (hwr : wrI.Mem S wr) (hdiff : diffI.Mem S diff)
      {knum kden : ℤ} (hkn : 0 ≤ knum) (hkd : 0 < kden) =>
    ZIv.mem_sub (ZIv.mem_sub (ZIv.mem_scaleQ hS (num := 4) (den := 1) (by norm_num) (by norm_num)
      (ZIv.mem_mul hS (ZIv.mem_mul hS hwa hwr) (ZIv.mem_sq hS hdc)))
      (ZIv.mem_mul hS (ZIv.mem_sq hS hdiff) (ZIv.mem_add (ZIv.mem_sq hS hA)
        (ZIv.mem_scaleQ hS (mul_nonneg hkn hkn) (mul_pos hkd hkd)
          (ZIv.mem_sq hS (ZIv.mem_mul hS hsu hdc))))))
      (ZIv.mem_scaleQ hS (by lia : 0 ≤ 2 * knum) hkd
        (ZIv.mem_mul hS (ZIv.mem_mul hS (ZIv.mem_mul hS (ZIv.mem_add hwa hwr) hdiff) hA) hdc))
  have hd : ∀ w, (fs σ - (1 + fsu σ * w)) / fsu σ = fsu σ - w := fun w => by
    unfold fs fu; field_simp [(fsu_pos σ).ne']; ring
  have hw1 := ZIv.mem_add hone (ZIv.mem_mul hS hsu (ZIv.mem_add hsig hdr))
  have hw2 := ZIv.mem_add hone (ZIv.mem_mul hS hsu (ZIv.mem_sub hsig hdr))
  unfold case1DiscCheckZ at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  dsimp only
  unfold fr1 fr2; simp only [inv_inv, hd]
  refine ⟨(div_pos (Int.cast_pos.2 hchk.1) (Nat.cast_pos.2 hS)).trans_le ((key hw1
    (ZIv.mem_sub (ZIv.mem_sub hsu hsig) hdr) (knum := 7) (kden := 2) (by norm_num)
    (by norm_num)).1.trans_eq ?_), (div_pos (Int.cast_pos.2 hchk.2) (Nat.cast_pos.2 hS)).trans_le
    ((key hw2 (ZIv.mem_add (ZIv.mem_sub hsu hsig) hdr) (knum := 1) (kden := 3) (by norm_num)
    (by norm_num)).1.trans_eq ?_)⟩ <;> push_cast <;> ring

/-- The polynomial inequality behind `case2_lower_bound`, in abstract variables. -/
private theorem case2_lower_bound_poly {p q C s x : ℝ} (hx : 0 ≤ x) (hp : 1 < p) (hq : 0 < q)
    (hq6 : q < 1 / 6) (hC : 0 < C) (hC2 : C < 1 / 2) (hCp : 4 * C < p) (hs : s ^ 2 = 1 - C ^ 2) :
    0 < (p - q) * (1 + x) * (x + 2 * s ^ 2) -
      2 * C * (1 + (p + q) * (1 + x) * C + p * q * (1 + x) ^ 2) := by
  have hpq := mul_pos (sub_pos.2 hC2) (mul_pos (by linarith : 0 < p) hq)
  have hCp' := mul_pos (mul_pos (sub_pos.2 hC2) hC) (by linarith : 0 < p)
  have h2 : 0 < p - q - 2 * C * p * q := by nlinarith
  have h1 : 0 < 3 * (p - q) - 4 * C ^ 2 * p - 4 * C * p * q := by nlinarith
  have h0 : 0 < p - q - 2 * p * C ^ 2 - C - C * p * q := by nlinarith
  rw [hs]; nlinarith [mul_nonneg (sq_nonneg x) h2.le, mul_nonneg hx h1.le]

private theorem case2_lower_bound {σ x : ℝ} (hx : 0 ≤ x) (hA : 1 - fsu σ * σ < 0) :
    fth σ - (u0Ray σ x).arg < alphaRay σ x (fs σ) - alphaRay σ x (fr2 σ)⁻¹ := by
  have hσ : 0 < σ := by nlinarith only [fsu_pos σ, hA]
  have hR := fR_pos σ
  have hsu := fsu_pos σ
  have hw₁ := inv_pos.2 (fr2_pos σ)
  have hcos : Real.cos (fth σ) < 0 := by rw [cos_fth]; nlinarith only [hR, hA]
  have hC2 : -(1 / 2) < Real.cos (fth σ) := by
    have hm := fth_mem_Ioo σ
    rw [← Real.cos_pi_div_three, ← Real.cos_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hm.1.le (by linarith [Real.pi_pos]) (by linarith)
  have hsu4 : 4 * σ < fsu σ := by
    have h1 : ftau σ ≤ ftau σ * Real.sqrt (ftau σ) :=
      le_mul_of_one_le_right (ftau_pos σ).le (Real.one_le_sqrt.mpr (ftau_ge_one σ))
    have := fc_gt_tau_add_half σ
    unfold fsu; unfold ftau at *
    nlinarith [mul_nonneg hσ.le (sq_nonneg (σ - 1 / 2)), sq_nonneg (σ - 11 / 16)]
  have hR2 : fR σ ^ 2 * ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2) = 1 := by
    rw [← fR_inv_sq, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
  have hp : 1 < fR σ * fs σ := by
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have h : σ * (fs σ ^ 2 - ((1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2)) =
        fsu σ * (fsu σ * σ - 1) * (fu σ - 2 * σ ^ 2 - 1) := by
      unfold fs fu
      linear_combination -σ * fsu σ ^ 2 * fdc_sq σ + σ * fsu σ ^ 2 * h2 + fsu σ * fsu_sq_sub_one σ
    have : 0 < fsu σ * (fsu σ * σ - 1) * (fu σ - 2 * σ ^ 2 - 1) :=
      mul_pos (mul_pos hsu (by linarith)) (by unfold fu; nlinarith)
    have hN : (1 - fsu σ * σ) ^ 2 + (fsu σ * fdc σ) ^ 2 < fs σ ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hN (pow_pos hR 2), mul_pos hR (fs_pos σ)]
  have hw₁13 : (fr2 σ)⁻¹ < 13 / 16 := by
    have ht := ftau_ge_one σ
    have hst := Real.sqrt_pos.2 (ftau_pos σ)
    have h2 : σ ^ 2 = ftau σ - 1 := by unfold ftau; ring
    have hY : fdr σ + σ < 2 * Real.sqrt (ftau σ) := by
      linarith [fdr_lt_sqrt_tau σ, (Real.lt_sqrt hσ.le).2 (by linarith : σ ^ 2 < ftau σ)]
    have hXY : fsu σ * (fdr σ - σ) * (fdr σ + σ) = fsu σ * (2 * fc σ - 2 * ftau σ - 1) := by
      linear_combination fsu σ * (fdr_sq σ - h2)
    have hsu' : ftau σ * Real.sqrt (ftau σ) < fsu σ := by unfold fsu; nlinarith [fc_pos σ]
    have hE : 3 < 8 * ftau σ * (2 * fc σ - 2 * ftau σ - 1) := by
      have h8 : 8 * ftau σ * (3 / (8 * ftau σ)) = 3 := by field_simp
      have h16 : 8 * ftau σ * (3 / (16 * ftau σ ^ 2)) ≤ 3 / 2 := by
        rw [show 8 * ftau σ * (3 / (16 * ftau σ ^ 2)) = 3 / (2 * ftau σ) by field_simp; ring,
          div_le_iff₀ (by positivity)]
        linarith
      nlinarith [mul_lt_mul_of_pos_left (fc_gt_S1_fine σ) (by positivity : 0 < 8 * ftau σ)]
    have hEpos : 0 < 2 * fc σ - 2 * ftau σ - 1 := by linarith [fc_gt_tau_add_half σ]
    unfold fr2; rw [inv_inv]
    nlinarith [mul_lt_mul_of_pos_right hsu' hEpos, mul_lt_mul_of_pos_right hE hst, fdr_pos σ]
  have hq6 : fR σ * (fr2 σ)⁻¹ < 1 / 6 := by
    have : 6 < (fdc σ) ^ 2 := by rw [fdc_sq]; linarith [fc_gt_tau_add_half σ, ftau_ge_one σ]
    have : 24 < (fsu σ * fdc σ) ^ 2 := by rw [mul_pow]; nlinarith
    have : fR σ ^ 2 * 24 < 1 := by nlinarith [sq_nonneg (1 - fsu σ * σ), pow_pos hR 2]
    nlinarith [mul_pos hR hw₁, mul_lt_mul_of_pos_left
      (by nlinarith : (fr2 σ)⁻¹ ^ 2 < (13 / 16) ^ 2) (pow_pos hR 2)]
  have hz : (fzc σ).re = fR σ * Real.cos (fth σ) ∧ (fzc σ).im = fR σ * Real.sin (fth σ) := by
    rw [fzc_re_eq, fzc_im_eq, cos_fth, sin_fth]; constructor <;> ring
  have hden : 0 < 1 - (fs σ + (fr2 σ)⁻¹) * (1 + x) * (fzc σ).re +
      (fr2 σ)⁻¹ * fs σ * (1 + x) ^ 2 * fR σ ^ 2 := by
    rw [hz.1]
    nlinarith [mul_pos (mul_pos (add_pos (fs_pos σ) hw₁) (by linarith : 0 < 1 + x))
      (mul_pos hR (neg_pos.2 hcos)), mul_pos (mul_pos hw₁ (fs_pos σ)) (pow_pos (mul_pos
      (by linarith : 0 < 1 + x) hR) 2)]
  have hpoly := case2_lower_bound_poly (s := Real.sin (fth σ)) hx hp (mul_pos hR hw₁) hq6
    (neg_pos.2 hcos) (by linarith)
    (by rw [cos_fth]; unfold fs fu; nlinarith [mul_pos hR (mul_pos hsu (sub_pos.2 hsu4))])
    (by rw [neg_sq]; linarith [Real.sin_sq_add_cos_sq (fth σ)])
  rw [(arg_u0Ray_sub_fth_neg hx hcos).2, alphaRay_diff_lt_arctan_eq hx hw₁ (fs_pos σ) hden,
    Real.arctan_lt_arctan_iff, div_lt_div_iff₀ (by nlinarith [sin_fth_pos σ]) hden, hz.1, hz.2]
  nlinarith [mul_pos (sin_fth_pos σ) hpoly]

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

/-- The real inequalities behind `fpsi_gt_neg_two_pi_div_three`, in abstract variables. -/
private theorem fpsi_arctan_bounds {σ τ c d u : ℝ} (hσ : 2 ≤ σ) (hτ : τ = 1 + σ ^ 2)
    (hc1 : τ + 1 / 2 < c) (hc2 : c < τ + 1 / 2 + 3 / (8 * τ)) (hd : d ^ 2 = 2 * c + τ + 2)
    (hd0 : 0 < d) (hu : u = τ * √τ + σ * c) :
    0 < σ - u⁻¹ ∧ 0 < c - σ ^ 2 ∧ Real.arctan (d / (σ - u⁻¹)) +
      Real.arctan ((c - σ ^ 2) / (σ * d)) - 2 * Real.arctan (d / (u + σ)) < π / 3 := by
  have hτ5 : 5 ≤ τ := by nlinarith
  have hτ0 : 0 < τ := by linarith
  have hτsq : 5 * τ ≤ τ ^ 2 := by nlinarith
  have hσ2 : σ ^ 2 = τ - 1 := by linarith
  have hs := Real.sq_sqrt hτ0.le
  have hσs : σ < √τ := (Real.lt_sqrt (by linarith)).mpr (by linarith)
  have hc8 : 8 * τ * c < 8 * τ ^ 2 + 4 * τ + 3 := by
    have := div_mul_cancel₀ (3 : ℝ) (by positivity : 8 * τ ≠ 0)
    linarith [mul_lt_mul_of_pos_right hc2 (by positivity : 0 < 8 * τ)]
  have hc6 : c < τ + 3 / 5 := lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ 8 * τ)
  have hd3 : 3 * τ + 3 < d ^ 2 := by linarith
  have hd4 : 4 * τ * d ^ 2 < 12 * τ ^ 2 + 12 * τ + 3 := by rw [hd]; linarith
  have hu2 : 2 * σ * τ < u := by
    linarith [mul_lt_mul_of_pos_left hσs hτ0, mul_lt_mul_of_pos_left hc1 (by linarith : 0 < σ)]
  have hu0 : 0 < u := lt_trans (mul_pos (by linarith) hτ0) hu2
  have hr := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hr2 : √3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hv0 : 0 < u⁻¹ := inv_pos.mpr hu0
  have hv := mul_lt_mul_of_pos_left hu2 hv0
  rw [inv_mul_cancel₀ hu0.ne'] at hv
  obtain ⟨a, ha⟩ : ∃ a, a = σ - u⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hσ hτ5 (by norm_num) (by linarith)) hv0.le]
  have has : a ^ 2 < τ - 1 := by
    rw [← hσ2]; exact pow_lt_pow_left₀ (by linarith) ha0.le two_ne_zero
  have ha2 : τ ^ 2 - τ - 1 < τ * a ^ 2 := by
    have : τ * a ^ 2 = τ * (τ - 1) - u⁻¹ * (2 * σ * τ) + τ * u⁻¹ ^ 2 := by rw [ha, hτ]; ring
    linarith [(by positivity : 0 ≤ τ * u⁻¹ ^ 2)]
  have had : 8 / 5 * τ < a * d := by
    have h1 := mul_lt_mul'' ha2 hd3 (by linarith) (by linarith)
    have h2 : 25 * τ ≤ τ ^ 3 := by linarith [mul_le_mul_of_nonneg_left hτsq hτ0.le]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_mul_lt_mul_right ?_ hτ0.le)
    linarith
  -- `t₁ = tan(arg w₁ - π/3)`
  obtain ⟨t1, ht1⟩ : ∃ t, t = (d - √3 * a) / (√3 * d + a) := ⟨_, rfl⟩
  have hden : 0 < √3 * d + a := by positivity
  have ht1d : t1 * (√3 * d + a) = d - √3 * a := by rw [ht1]; field_simp
  have ht10 : 0 < t1 := by
    rw [ht1]; refine div_pos (sub_pos.mpr (lt_of_pow_lt_pow_left₀ 2 hd0.le ?_)) hden
    rw [mul_pow, hr]; linarith
  have P1 : 2 * τ * t1 < 1 := by
    have key : (2 * τ * d - a) ^ 2 < (√3 * (2 * τ * a + d)) ^ 2 := by
      rw [mul_pow, hr]
      linarith [mul_lt_mul_of_pos_left ha2 hτ0, mul_lt_mul_of_pos_left hd4 hτ0,
        mul_lt_mul_of_pos_left had hτ0]
    rw [ht1, mul_div_assoc', div_lt_one hden]
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) key]
  -- `t₂ = tan(arg w₂)`
  obtain ⟨t2, ht2⟩ : ∃ t, t = (c - σ ^ 2) / (σ * d) := ⟨_, rfl⟩
  have hσd : 0 < σ * d := by positivity
  have ht20 : 0 < t2 := by rw [ht2]; exact div_pos (by linarith) hσd
  have P2 : 20 * τ * t2 < 19 := by
    rw [ht2, mul_div_assoc', div_lt_iff₀ hσd, hσ2]
    have : 30 * τ + 15 / 2 < 19 * (σ * d) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      simp only [mul_pow, hσ2]
      linarith [mul_lt_mul_of_pos_left hd3 (by linarith : (0 : ℝ) < τ - 1)]
    linarith
  -- `t₃ = tan(arg z₃)`
  obtain ⟨t3, ht3⟩ : ∃ t, t = d / (u + σ) := ⟨_, rfl⟩
  have huσ : 0 < u + σ := by linarith
  have ht30 : 0 < t3 := by rw [ht3]; positivity
  have P3 : 4 < 5 * τ * t3 := by
    rw [ht3, mul_div_assoc', lt_div_iff₀ huσ]
    have : 4 * (√τ * (τ + c + 1)) < 5 * τ * d := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      have : 16 * (τ + c + 1) ^ 2 < 25 * τ * (2 * c + τ + 2) := by
        linarith [mul_lt_mul_of_pos_left hc6 (by linarith : 0 < τ + c + 1),
          mul_lt_mul_of_pos_right hc1 (by linarith : (0 : ℝ) < 18 * τ - 128 / 5)]
      simp only [mul_pow, hs, hd]
      linarith [mul_lt_mul_of_pos_left this hτ0]
    linarith [mul_lt_mul_of_pos_left hσs (by linarith : 0 < c)]
  have ht31 : t3 < 1 := by
    rw [ht3, div_lt_one huσ]
    have : d < 2 * τ := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [hd]; linarith)
    linarith [mul_le_mul_of_nonneg_right hσ hτ0.le]
  have ht1s : t1 < 1 / 10 := by linarith [mul_le_mul_of_nonneg_right hτ5 ht10.le]
  have ht2s : t2 < 1 / 5 := by linarith [mul_le_mul_of_nonneg_right hτ5 ht20.le]
  have h12 := mul_lt_mul'' ht1s ht2s ht10.le ht20.le
  have hθ1 : Real.arctan (d / a) = π / 3 + Real.arctan t1 := by
    have := mul_lt_mul_of_pos_right hr2 ht10
    rw [← Real.arctan_sqrt_three, Real.arctan_add (by linarith)]
    congr 1
    rw [div_eq_div_iff ha0.ne' (by linarith)]
    linear_combination -ht1d
  have hmain : Real.arctan t1 + Real.arctan t2 < 2 * Real.arctan t3 := by
    rw [Real.arctan_add (by linarith), Real.two_mul_arctan (by linarith) ht31,
      Real.arctan_lt_arctan_iff, div_lt_div_iff₀ (by linarith)
        (by linarith [mul_lt_mul'' ht31 ht31 ht30.le ht30.le])]
    have hS : t1 + t2 < 29 / 16 * t3 := lt_of_mul_lt_mul_right (by linarith) hτ0.le
    linarith [mul_nonneg (by linarith : 0 ≤ t1 + t2) (sq_nonneg t3),
      mul_lt_mul_of_pos_left h12 ht30]
  rw [← ha, ← ht2, ← ht3, hθ1]
  exact ⟨ha0, by linarith, by linarith⟩

/-- The argument of `x + y i` with `x > 0`. -/
private theorem fpsi_arg_add_mul_I {x y : ℝ} (hx : 0 < x) :
    (x : ℂ) + y * I ≠ 0 ∧ ((x : ℂ) + y * I).arg = Real.arctan (y / x) := by
  have h : 0 < ((x : ℂ) + y * I).re := by simpa using hx
  have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  refine ⟨Complex.ne_zero_of_re_pos h, ?_⟩
  rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg]; simp

/-- Right-tail phase bound: `ψ(σ) > -2π/3` for ALL `σ ≥ 2`. -/
theorem fpsi_gt_neg_two_pi_div_three {σ : ℝ} (hσ : 2 ≤ σ) : -(2 * Real.pi / 3) < fpsi σ := by
  obtain ⟨ha, hc, hlt⟩ := fpsi_arctan_bounds (τ := ftau σ) (u := fsu σ) hσ rfl
    (fc_gt_tau_add_half σ) (fc_lt_S1 σ) (fdc_sq σ) (fdc_pos σ) rfl
  have hd := fdc_pos σ
  have hu := fsu_pos σ
  obtain ⟨h1, e1⟩ := fpsi_arg_add_mul_I (y := fdc σ) ha
  obtain ⟨h2, e2⟩ := fpsi_arg_add_mul_I (y := fc σ - σ ^ 2) (mul_pos (by linarith : 0 < σ) hd)
  obtain ⟨h3, e3⟩ := fpsi_arg_add_mul_I (y := fdc σ) (by linarith : 0 < fsu σ + σ)
  have hK : fg σ (fzc σ) ^ 2 = ((2 * fdc σ / fsu σ ^ 2 : ℝ) : ℂ) *
      (I * (↑(σ - (fsu σ)⁻¹) + ↑(fdc σ) * I) * (I * (↑(σ * fdc σ) + ↑(fc σ - σ ^ 2) * I)) /
        (↑(fsu σ + σ) + ↑(fdc σ) * I) ^ 2) := by
    have hz2 : ((σ ^ 2 - fc σ : ℝ) : ℂ) + ((σ * fdc σ : ℝ) : ℂ) * I =
        I * (↑(σ * fdc σ) + ↑(fc σ - σ ^ 2) * I) := by
      exact Complex.ext (by simp) (by simp; ring)
    rw [fg_zc_sq, hz2]
    generalize ((fsu σ + σ : ℝ) : ℂ) + (fdc σ : ℂ) * I = z at h3 ⊢
    have hu' : (fsu σ : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    simp only [fzcInv, Complex.mk_eq_add_mul_I]
    push_cast
    field_simp
    ring
  have hg := fpsi_mem_Ioo σ
  unfold fpsi at hg ⊢
  have hg0 : fg σ (fzc σ) ≠ 0 := fun h => by simp [h] at hg
  have hA := Complex.arg_mul_coe_angle hg0 hg0
  rw [← sq, hK, Complex.arg_real_mul _ (by positivity), Complex.arg_div_coe_angle
    (mul_ne_zero (mul_ne_zero I_ne_zero h1) (mul_ne_zero I_ne_zero h2)) (pow_ne_zero 2 h3),
    Complex.arg_mul_coe_angle (mul_ne_zero I_ne_zero h1) (mul_ne_zero I_ne_zero h2),
    Complex.arg_mul_coe_angle I_ne_zero h1, Complex.arg_mul_coe_angle I_ne_zero h2,
    sq (_ + (fdc σ : ℂ) * I), Complex.arg_mul_coe_angle h3 h3, Complex.arg_I, e1, e2, e3] at hA
  simp only [← Real.Angle.coe_add, ← Real.Angle.coe_sub] at hA
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hA
  have hk0 : (0 : ℝ) < k := by
    nlinarith [Real.pi_pos, Real.arctan_pos.mpr (div_pos hd ha),
      Real.arctan_pos.mpr (div_pos hc (mul_pos (by linarith : 0 < σ) hd)),
      Real.arctan_lt_pi_div_two (fdc σ / (fsu σ + σ))]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast hk0)
  linarith [mul_le_mul_of_nonneg_left hk1 Real.pi_pos.le]

end RealRooted.BigDescents132.Lee
