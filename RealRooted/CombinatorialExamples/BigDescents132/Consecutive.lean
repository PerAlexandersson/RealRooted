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

public import RealRooted.CombinatorialExamples.BigDescents132.Bounds

/-!
# Consecutive for big-descents polynomials

Strict consecutive interlacing in the analytic tail, from index sixty.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology MeasureTheory Set

/-! ### 1. The `90°` Interlacing Operator `dop` & Exact `dcpx` Kernel Bound -/

/-- `90°` interlacing operator `D_n(σ) = (R B_{n+1}(-u) - (α_{n+1}/α_n) cos θ · B_n(-u)) / sin θ`.
-/
noncomputable def dop (n : ℕ) (σ : ℝ) : ℝ :=
  (fR σ * (b132 (n + 1)).eval (-fu σ) -
    (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * (b132 n).eval (-fu σ)) /
    Real.sin (fth σ)

/-- Leading oscillatory main term `D_main(n, σ) = -2 α_{n+1} R^{-n} |g(z_c)| sin(nθ + ψ)`. -/
noncomputable def dmain (n : ℕ) (σ : ℝ) : ℝ :=
  -(2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) * Real.sin (fPhi n σ)

/-- Complex-cut contribution to `dop n σ`. -/
noncomputable def dcpx (n : ℕ) (σ : ℝ) : ℝ :=
  (fR σ * icpx (n + 1) σ -
    (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * icpx n σ) /
    Real.sin (fth σ)

/-- Real-cut contribution to `dop n σ`. -/
noncomputable def dreal (n : ℕ) (σ : ℝ) : ℝ :=
  (fR σ * ireal (n + 1) σ -
    (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * ireal n σ) /
    Real.sin (fth σ)

/-- Exact complex-cut kernel weight `jd n σ k p` normalized to `Amp_{D,n} = 2 α_{n+1} R^{-n}
|g(z_c)|`. -/
noncomputable def jd (n : ℕ) (σ : ℝ) (k p : ℕ) : ℝ :=
  ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) +
      3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1)) * jbeta n k (p + 1) +
    |Real.cos (fth σ) / Real.sin (fth σ)| * jbeta n (k + 1) (p + 1)

/-- Normalized two-cut error envelope `e_D(n, σ)` around `dmain n σ`. -/
noncomputable def eD (n : ℕ) (σ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (fA σ * jd n σ 1 2 + fQ σ * jd n σ 2 2 +
     (fA σ) ^ 2 * jd n σ 2 4 + 2 * fA σ * fQ σ * jd n σ 3 4 +
     (fQ σ) ^ 2 * jd n σ 4 4) +
  if σ < 0 then
    (|((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin (fth
      σ)|) *
      ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)) +
    ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) *
      (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ)
  else
    (max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ)))
        |Real.cos (fth σ)| / Real.sin (fth σ)) *
      ((fR σ / fr1 σ) ^ n * (fM0 σ / 2))

theorem dop_eq_Dcpx_add_Dreal {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    dop n σ = dcpx n σ + dreal n σ := by
  unfold dop dcpx dreal
  rw [b132_eval_neg_eq_two_cut hn σ, b132_eval_neg_eq_two_cut (by lia : 1 ≤ n + 1) σ]
  ring

theorem alphaCoeff_ratio {n : ℕ} (hn : 1 ≤ n) :
    alphaCoeff (n + 1) / alphaCoeff n = (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) := by
  have ha := alphaCoeff_succ hn
  have h1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : alphaCoeff n ≠ 0 := (alphaCoeff_pos n).ne'
  rw [div_eq_div_iff h2 h1]; linarith

theorem alphaCoeff_inv_ratio {n : ℕ} (hn : 1 ≤ n) :
    alphaCoeff n / alphaCoeff (n + 1) = (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) := by
  have ha := alphaCoeff_succ hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
  have h2 : alphaCoeff (n + 1) ≠ 0 := (alphaCoeff_pos (n + 1)).ne'
  rw [div_eq_div_iff h2 h1]; linarith

/-- Exact main-term trigonometry for the `90°` operator `dmain`. -/
theorem dmain_eq_op_Mmain (n : ℕ) (σ : ℝ) :
    (fR σ * mmain (n + 1) σ -
      (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * mmain n σ) /
      Real.sin (fth σ) = dmain n σ := by
  unfold mmain dmain fPhi
  have hR : fR σ ≠ 0 := (fR_pos σ).ne'
  have hsin : Real.sin (fth σ) ≠ 0 := (sin_fth_pos σ).ne'
  have ha : alphaCoeff n ≠ 0 := (alphaCoeff_pos n).ne'
  have hpow : fR σ * (fR σ)⁻¹ ^ (n + 1) = (fR σ)⁻¹ ^ n := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
  have hcos : Real.cos (((n + 1 : ℕ) : ℝ) * fth σ + fpsi σ) =
      Real.cos ((n : ℝ) * fth σ + fpsi σ) * Real.cos (fth σ) -
      Real.sin ((n : ℝ) * fth σ + fpsi σ) * Real.sin (fth σ) := by
    have hadd : ((n + 1 : ℕ) : ℝ) * fth σ + fpsi σ =
        ((n : ℝ) * fth σ + fpsi σ) + fth σ := by push_cast; ring
    rw [hadd, Real.cos_add]
  rw [hcos]
  have h1 : fR σ * (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ (n + 1) * ‖fg σ (fzc σ)‖ *
        (Real.cos ((n : ℝ) * fth σ + fpsi σ) * Real.cos (fth σ) -
         Real.sin ((n : ℝ) * fth σ + fpsi σ) * Real.sin (fth σ))) =
      2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖ *
        (Real.cos ((n : ℝ) * fth σ + fpsi σ) * Real.cos (fth σ) -
         Real.sin ((n : ℝ) * fth σ + fpsi σ) * Real.sin (fth σ)) := by
    linear_combination (2 * alphaCoeff (n + 1) * ‖fg σ (fzc σ)‖ *
      (Real.cos ((n : ℝ) * fth σ + fpsi σ) * Real.cos (fth σ) -
       Real.sin ((n : ℝ) * fth σ + fpsi σ) * Real.sin (fth σ))) * hpow
  rw [h1]
  field_simp [ha, hsin]
  ring

/-- Complex kernel `K_D(n, σ, x) = (e^{-iθ}/(1+x) - ((2n-1)/(2n+2)) cos θ) / sin θ`. -/
private noncomputable def kD (n : ℕ) (σ x : ℝ) : ℂ :=
  (Complex.exp (-((fth σ : ℂ) * Complex.I)) / (1 + (x : ℂ)) -
    (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) : ℝ) : ℂ)) /
    ((Real.sin (fth σ) : ℝ) : ℂ)

/-- Exact triangle-inequality norm bound on `K_D(n, σ, x)` for `n ≥ 1`, `x ≥ 0`. -/
private theorem KD_norm_le {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖kD n σ x‖ ≤
      ((1 + 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) + 2)) +
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * |Real.cos (fth σ) / Real.sin (fth σ)| * x) /
        (1 + x) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1x : 0 < 1 + x := by linarith
  have hsin : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have h2n2 : 0 < 2 * (n : ℝ) + 2 := by linarith
  have h2n1 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hsplit : kD n σ x =
      (-Complex.I) / ((1 + x : ℝ) : ℂ) +
        (((Real.cos (fth σ) / Real.sin (fth σ)) *
          ((3 - (2 * (n : ℝ) - 1) * x) / ((2 * (n : ℝ) + 2) * (1 + x))) : ℝ) : ℂ) := by
    unfold kD
    have hexp : Complex.exp (-((fth σ : ℂ) * Complex.I)) =
        (Real.cos (fth σ) : ℂ) - (Real.sin (fth σ) : ℂ) * Complex.I := by
      rw [show -((fth σ : ℂ) * Complex.I) = ((-fth σ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp]
    have h1xC : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1x.ne'
    have hsinC : (Real.sin (fth σ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin.ne'
    have h2n2C : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast h2n2.ne'
    have h1xC' : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1xC']
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_natCast]
    have h1xC2 : (1 : ℂ) + (x : ℂ) ≠ 0 := h1xC'.symm ▸ h1xC
    field_simp [h1xC, h1xC2, hsinC, h2n2C]; ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1x, abs_mul,
    abs_div (3 - (2 * (n : ℝ) - 1) * x), abs_of_pos (mul_pos h2n2 h1x)]
  have htri : |3 - (2 * (n : ℝ) - 1) * x| ≤ 3 + (2 * (n : ℝ) - 1) * x := by
    have h1 := abs_sub (3 : ℝ) ((2 * (n : ℝ) - 1) * x)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (mul_nonneg h2n1.le hx)] at h1
    exact h1
  have hmul : |Real.cos (fth σ) / Real.sin (fth σ)| * (|3 - (2 * (n : ℝ) - 1) * x| / ((2 * (n : ℝ) +
    2) * (1 + x))) ≤
      |Real.cos (fth σ) / Real.sin (fth σ)| * ((3 + (2 * (n : ℝ) - 1) * x) / ((2 * (n : ℝ) + 2) * (1
        + x))) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri (mul_pos h2n2 h1x).le) (abs_nonneg _)
  have heq : 1 / (1 + x) + |Real.cos (fth σ) / Real.sin (fth σ)| *
        ((3 + (2 * (n : ℝ) - 1) * x) / ((2 * (n : ℝ) + 2) * (1 + x))) =
      ((1 + 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) + 2)) +
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * |Real.cos (fth σ) / Real.sin (fth σ)| * x) /
        (1 + x) := by
    field_simp [h1x.ne', h2n2.ne']; ring
  linarith

/-- Pointwise real-part identity for `W * kD n σ x`. -/
private theorem mul_KD_re (n : ℕ) (σ x : ℝ) (W : ℂ) :
    (W * kD n σ x).re =
      ((W * Complex.exp (-((fth σ : ℂ) * Complex.I))).re / (1 + x) -
        ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ)) * W.re) /
        Real.sin (fth σ) := by
  set c : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ)
  unfold kD
  have h1xC : (1 : ℂ) + (x : ℂ) = ((1 + x : ℝ) : ℂ) := by push_cast; rfl
  have hcC : (((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) : ℝ) : ℂ) = (c : ℂ) := rfl
  rw [h1xC, hcC,
    show W * ((Complex.exp (-((fth σ : ℂ) * Complex.I)) / ((1 + x : ℝ) : ℂ) - (c : ℂ)) / (Real.sin
      (fth σ) : ℂ)) =
      (W * Complex.exp (-((fth σ : ℂ) * Complex.I)) / ((1 + x : ℝ) : ℂ) - W * (c : ℂ)) / (Real.sin
        (fth σ) : ℂ) by ring,
    Complex.div_ofReal_re, Complex.sub_re, Complex.div_ofReal_re]
  have hWc : (W * (c : ℂ)).re = c * W.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  rw [hWc]

/-- Integrability of the `icpx - mmain` integrand on `Ioi 0`. -/
private theorem integrableOn_Icpx_sub_Mmain {m : ℕ} (hm : 1 ≤ m) (σ : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (m + 1)) *
      ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-((m : ℂ) * (fth σ : ℂ) * Complex.I))).re) (Ioi (0 : ℝ)) := by
  have h1 := integrableOn_Icpx hm σ
  have h2 : IntegrableOn (fun x : ℝ => (Real.sqrt x / (1 + x) ^ (m + 1)) *
      (fg σ (fzc σ) * Complex.exp (-((m : ℂ) * (fth σ : ℂ) * Complex.I))).re) (Ioi (0 : ℝ)) := by
    have h0 := (integrableOn_beta_Ioi (n := m) (k := 0) (p := 0) (by lia)).mul_const
      (fg σ (fzc σ) * Complex.exp (-((m : ℂ) * (fth σ : ℂ) * Complex.I))).re
    refine MeasureTheory.IntegrableOn.congr_fun h0 (fun x _ => ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul, add_zero]
  refine MeasureTheory.IntegrableOn.congr_fun (h1.sub h2) (fun x _ => ?_) measurableSet_Ioi
  change (Real.sqrt x / (1 + x) ^ (m + 1)) * _ - (Real.sqrt x / (1 + x) ^ (m + 1)) * _ = _
  rw [sub_mul, Complex.sub_re, mul_sub]

/-- Exact integral formula for `dcpx n σ - dmain n σ` via the complex kernel `kD`. -/
private theorem dcpx_sub_Dmain_eq {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    dcpx n σ - dmain n σ =
      -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
        ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
          ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
            Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * kD n σ x).re := by
  rw [← dmain_eq_op_Mmain n σ]
  unfold dcpx
  have hsub : (fR σ * icpx (n + 1) σ - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * icpx
    n σ) /
        Real.sin (fth σ) -
      (fR σ * mmain (n + 1) σ - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * mmain n σ)
        /
        Real.sin (fth σ) =
      (fR σ * (icpx (n + 1) σ - mmain (n + 1) σ) -
        (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * (icpx n σ - mmain n σ)) /
        Real.sin (fth σ) := by ring
  rw [hsub, icpx_sub_Mmain (by lia : 1 ≤ n + 1) σ, icpx_sub_Mmain hn σ, alphaCoeff_ratio hn]
  let f1 : ℝ → ℝ := fun x => (Real.sqrt x / (1 + x) ^ (n + 1 + 1)) *
    ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I))).re
  let f0 : ℝ → ℝ := fun x => (Real.sqrt x / (1 + x) ^ (n + 1)) *
    ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re
  have hf1 : IntegrableOn f1 (Ioi (0 : ℝ)) := integrableOn_Icpx_sub_Mmain (by lia) σ
  have hf0 : IntegrableOn f0 (Ioi (0 : ℝ)) := integrableOn_Icpx_sub_Mmain hn σ
  set c : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ)
  have hpow : fR σ * (fR σ)⁻¹ ^ (n + 1) = (fR σ)⁻¹ ^ n := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (fR_pos σ).ne', one_mul]
  have hpre : (fR σ * (-(2 / Real.pi) * (fR σ)⁻¹ ^ (n + 1) * ∫ x in Ioi (0 : ℝ), f1 x) -
        c * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n * ∫ x in Ioi (0 : ℝ), f0 x)) / Real.sin (fth σ) =
      -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
        ((Real.sin (fth σ))⁻¹ * ((∫ x in Ioi (0 : ℝ), f1 x) - c * (∫ x in Ioi (0 : ℝ), f0 x))) := by
    have h1 : fR σ * (-(2 / Real.pi) * (fR σ)⁻¹ ^ (n + 1) * ∫ x in Ioi (0 : ℝ), f1 x) =
        -(2 / Real.pi) * (fR σ)⁻¹ ^ n * ∫ x in Ioi (0 : ℝ), f1 x := by
      linear_combination (-(2 / Real.pi) * ∫ x in Ioi (0 : ℝ), f1 x) * hpow
    rw [h1]; field_simp [(sin_fth_pos σ).ne']; ring
  have hcomb : (Real.sin (fth σ))⁻¹ * ((∫ x in Ioi (0 : ℝ), f1 x) - c * (∫ x in Ioi (0 : ℝ), f0 x))
    =
      ∫ x in Ioi (0 : ℝ), (Real.sqrt x / (1 + x) ^ (n + 1)) *
        ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
          Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * kD n σ x).re := by
    rw [← MeasureTheory.integral_const_mul c, ← MeasureTheory.integral_sub hf1 (hf0.const_mul c),
      ← MeasureTheory.integral_const_mul (Real.sin (fth σ))⁻¹]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    set W : ℂ := (fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))
    have hexp_succ : Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I)) =
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * Complex.exp (-((fth σ : ℂ) *
          Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hW1 : (fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I)) =
        W * Complex.exp (-((fth σ : ℂ) * Complex.I)) := by rw [hexp_succ]; dsimp only [W]; ring
    dsimp only [f1, f0]
    have hW0 : ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re = W.re := rfl
    rw [hW1, hW0, mul_KD_re, pow_succ]
    set aW : ℝ := (W * Complex.exp (-((fth σ : ℂ) * Complex.I))).re
    set bW : ℝ := W.re
    dsimp only [c]
    change (Real.sin (fth σ))⁻¹ * (Real.sqrt x / ((1 + x) ^ (n + 1) * (1 + x)) * aW -
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) * (Real.sqrt x / (1 + x) ^ (n + 1) *
        bW)) =
      Real.sqrt x / (1 + x) ^ (n + 1) *
        ((aW / (1 + x) - (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) * bW) / Real.sin
          (fth σ))
    field_simp [h1x.ne', (sin_fth_pos σ).ne']
  calc (fR σ * (-(2 / Real.pi) * (fR σ)⁻¹ ^ (n + 1) * ∫ x in Ioi (0 : ℝ), f1 x) -
          c * (-(2 / Real.pi) * (fR σ)⁻¹ ^ n * ∫ x in Ioi (0 : ℝ), f0 x)) / Real.sin (fth σ)
      = -(2 / Real.pi) * (fR σ)⁻¹ ^ n *
          ((Real.sin (fth σ))⁻¹ * ((∫ x in Ioi (0 : ℝ), f1 x) - c * (∫ x in Ioi (0 : ℝ), f0 x))) :=
            hpre
    _ = _ := by rw [hcomb]

/-- Normalized complex-cut remainder bound for `dop`: `|dcpx n σ - dmain n σ| ≤ Amp_{D,n} *
e_{cpx,D}`. -/
theorem dcpx_rem_bound {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |dcpx n σ - dmain n σ| ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((1 / 2 : ℝ) *
          (fA σ * jd n σ 1 2 + fQ σ * jd n σ 2 2 +
           (fA σ) ^ 2 * jd n σ 2 4 + 2 * fA σ * fQ σ * jd n σ 3 4 +
           (fQ σ) ^ 2 * jd n σ 4 4)) := by
  rw [dcpx_sub_Dmain_eq (by lia : 1 ≤ n) σ, abs_mul, abs_mul, abs_neg,
    abs_of_pos (div_pos (by norm_num) Real.pi_pos), abs_of_pos (pow_pos (inv_pos.mpr (fR_pos σ)) n)]
  set c0 : ℝ := 1 + 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) + 2)
  set c1 : ℝ := ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2)) * |Real.cos (fth σ) / Real.sin (fth σ)|
  set f : ℝ → ℝ := fun x => (Real.sqrt x / (1 + x) ^ (n + 1)) *
    ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * kD n σ x).re
  let bterm : ℕ → ℕ → ℝ → ℝ := fun k p x =>
    c0 * (x ^ k * Real.sqrt x / (1 + x) ^ (n + (p + 1) + 1)) +
    c1 * (x ^ (k + 1) * Real.sqrt x / (1 + x) ^ (n + (p + 1) + 1))
  set g : ℝ → ℝ := fun x => ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
    (fA σ * bterm 1 2 x + fQ σ * bterm 2 2 x + (fA σ) ^ 2 * bterm 2 4 x +
     2 * fA σ * fQ σ * bterm 3 4 x + (fQ σ) ^ 2 * bterm 4 4 x))
  have hint_bt : ∀ k p : ℕ, k + 1 ≤ n + p → IntegrableOn (bterm k p) (Ioi (0 : ℝ)) := fun k p hkp =>
    ((integrableOn_beta_Ioi (n := n) (k := k) (p := p + 1) (by lia)).const_mul c0).add
      ((integrableOn_beta_Ioi (n := n) (k := k + 1) (p := p + 1) (by lia)).const_mul c1)
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) :=
    ((((((hint_bt 1 2 (by lia)).const_mul _).add ((hint_bt 2 2 (by lia)).const_mul _)).add
      ((hint_bt 2 4 (by lia)).const_mul _)).add ((hint_bt 3 4 (by lia)).const_mul _)).add
      ((hint_bt 4 4 (by lia)).const_mul _)).const_mul _ |>.const_mul _
  have hint_f : IntegrableOn f (Ioi (0 : ℝ)) := by
    set c : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ)
    have hcomb : IntegrableOn (fun x : ℝ => (Real.sin (fth σ))⁻¹ *
        ((Real.sqrt x / (1 + x) ^ (n + 1 + 1)) *
          ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
            Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I))).re -
        c * ((Real.sqrt x / (1 + x) ^ (n + 1)) *
          ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
            Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re))) (Ioi (0 : ℝ)) :=
      ((integrableOn_Icpx_sub_Mmain (by lia : 1 ≤ n + 1) σ).sub
        ((integrableOn_Icpx_sub_Mmain (by lia : 1 ≤ n) σ).const_mul c)).const_mul (Real.sin (fth
          σ))⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun hcomb (fun x hx => ?_) measurableSet_Ioi
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    set W : ℂ := (fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
      Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))
    have hexp_succ : Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I)) =
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * Complex.exp (-((fth σ : ℂ) *
          Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hW1 : (fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-(((n + 1 : ℕ) : ℂ) * (fth σ : ℂ) * Complex.I)) =
        W * Complex.exp (-((fth σ : ℂ) * Complex.I)) := by rw [hexp_succ]; dsimp only [W]; ring
    dsimp only [f]
    have hW0 : ((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))).re = W.re := rfl
    rw [hW1, hW0, mul_KD_re, pow_succ]
    set aW : ℝ := (W * Complex.exp (-((fth σ : ℂ) * Complex.I))).re
    set bW : ℝ := W.re
    dsimp only [c]
    change (Real.sin (fth σ))⁻¹ * (Real.sqrt x / ((1 + x) ^ (n + 1) * (1 + x)) * aW -
      (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) * (Real.sqrt x / (1 + x) ^ (n + 1) *
        bW)) =
      Real.sqrt x / (1 + x) ^ (n + 1) *
        ((aW / (1 + x) - (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2) * Real.cos (fth σ) * bW) / Real.sin
          (fth σ))
    field_simp [h1x.ne', (sin_fth_pos σ).ne']
  have hle_pt : ∀ x ∈ Ioi (0 : ℝ), ‖f x‖ ≤ g x := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 0 < 1 + x := by linarith
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg x) (pow_nonneg h1x.le
      _))]
    have hre_le : |((fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
        Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * kD n σ x).re| ≤
        ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ * ‖kD n σ x‖ := by
      calc _ ≤ ‖(fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)) *
              Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I)) * kD n σ x‖ :=
                Complex.abs_re_le_norm _
        _ = ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ *
              ‖Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ * ‖kD n σ x‖ := by
                rw [norm_mul, norm_mul]
        _ = ‖fg σ (fzc σ * (1 + (x : ℂ))) - fg σ (fzc σ)‖ * ‖kD n σ x‖ := by
            have he : ‖Complex.exp (-((n : ℂ) * (fth σ : ℂ) * Complex.I))‖ = 1 := by
              rw [Complex.norm_exp]; simp [Complex.mul_re]
            rw [he, mul_one]
    have hprod := mul_le_mul (fg_ray_sub_bound σ hx0.le) (KD_norm_le (n := n) (by lia) σ hx0.le)
      (norm_nonneg _) (by
        have hA := fA_nonneg σ; have hQ := fQ_nonneg σ; positivity)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hre_le hprod)
      (div_nonneg (Real.sqrt_nonneg x) (pow_nonneg h1x.le (n + 1)))
    refine le_trans hmul (le_of_eq ?_)
    dsimp only [g, bterm, c0, c1]
    have hp3 : (1 + x) ^ (n + 3 + 1) = (1 + x) ^ (n + 1) * (1 + x) ^ 2 * (1 + x) := by
      rw [← pow_add, ← pow_succ]
    have hp5 : (1 + x) ^ (n + 5 + 1) = (1 + x) ^ (n + 1) * (1 + x) ^ 4 * (1 + x) := by
      rw [← pow_add, ← pow_succ]
    change Real.sqrt x / (1 + x) ^ (n + 1) * _ = _
    rw [show (2 + 1 : ℕ) = 3 by rfl, show (4 + 1 : ℕ) = 5 by rfl, hp3, hp5]
    have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1x.ne', h2n2]; ring
  have hint_le : |∫ x in Ioi (0 : ℝ), f x| ≤ ∫ x in Ioi (0 : ℝ), g x := by
    calc |∫ x in Ioi (0 : ℝ), f x| = ‖∫ x in Ioi (0 : ℝ), f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ioi (0 : ℝ), ‖f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), g x := MeasureTheory.setIntegral_mono_on hint_f.norm hint_g
        measurableSet_Ioi hle_pt
  have hbt_eval : ∀ k p : ℕ, k + 1 ≤ n + p →
      (∫ x in Ioi (0 : ℝ), bterm k p x) =
        Real.pi * alphaCoeff (n + 1) * jd n σ k p := by
    intro k p hkp
    have h1 := (integrableOn_beta_Ioi (n := n) (k := k) (p := p + 1) (by lia)).const_mul c0
    have h2 := (integrableOn_beta_Ioi (n := n) (k := k + 1) (p := p + 1) (by lia)).const_mul c1
    dsimp only [bterm]
    rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    have hb : ∀ {k' p' : ℕ}, k' + 1 ≤ n + p' →
        (∫ x in Ioi (0 : ℝ), x ^ k' * Real.sqrt x / (1 + x) ^ (n + p' + 1)) =
          Real.pi * alphaCoeff n * jbeta n k' p' := fun {k' p'} hk' => by
      have h := integral_Ioi_beta_div_alpha (n := n) (k := k') (p := p') hk'
      have hpa : Real.pi * alphaCoeff n ≠ 0 := mul_ne_zero Real.pi_pos.ne' (alphaCoeff_pos n).ne'
      rw [div_eq_iff hpa] at h; linarith
    rw [hb (by lia), hb (by lia)]
    have ha := alphaCoeff_succ (by lia : 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n1 : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    have h2n2 : (2 * (n : ℝ) + 2) ≠ 0 := by linarith
    have ha_eq : alphaCoeff n = ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1)) * alphaCoeff (n + 1) := by
      rw [div_mul_eq_mul_div, eq_div_iff h2n1]; linarith
    rw [ha_eq]; unfold jd; dsimp only [c0, c1]
    field_simp [h2n1, h2n2]
  have hg_eval : ∫ x in Ioi (0 : ℝ), g x =
      ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) *
        (fA σ * (Real.pi * alphaCoeff (n + 1) * jd n σ 1 2) +
         fQ σ * (Real.pi * alphaCoeff (n + 1) * jd n σ 2 2) +
         (fA σ) ^ 2 * (Real.pi * alphaCoeff (n + 1) * jd n σ 2 4) +
         2 * fA σ * fQ σ * (Real.pi * alphaCoeff (n + 1) * jd n σ 3 4) +
         (fQ σ) ^ 2 * (Real.pi * alphaCoeff (n + 1) * jd n σ 4 4))) := by
    let t1 : ℝ → ℝ := fun x => fA σ * bterm 1 2 x
    let t2 : ℝ → ℝ := fun x => fQ σ * bterm 2 2 x
    let t3 : ℝ → ℝ := fun x => (fA σ) ^ 2 * bterm 2 4 x
    let t4 : ℝ → ℝ := fun x => 2 * fA σ * fQ σ * bterm 3 4 x
    let t5 : ℝ → ℝ := fun x => (fQ σ) ^ 2 * bterm 4 4 x
    have ht1 : IntegrableOn t1 (Ioi (0 : ℝ)) := (hint_bt 1 2 (by lia)).const_mul _
    have ht2 : IntegrableOn t2 (Ioi (0 : ℝ)) := (hint_bt 2 2 (by lia)).const_mul _
    have ht3 : IntegrableOn t3 (Ioi (0 : ℝ)) := (hint_bt 2 4 (by lia)).const_mul _
    have ht4 : IntegrableOn t4 (Ioi (0 : ℝ)) := (hint_bt 3 4 (by lia)).const_mul _
    have ht5 : IntegrableOn t5 (Ioi (0 : ℝ)) := (hint_bt 4 4 (by lia)).const_mul _
    have h12 : IntegrableOn (fun x => t1 x + t2 x) (Ioi (0 : ℝ)) := ht1.add ht2
    have h123 : IntegrableOn (fun x => t1 x + t2 x + t3 x) (Ioi (0 : ℝ)) := h12.add ht3
    have h1234 : IntegrableOn (fun x => t1 x + t2 x + t3 x + t4 x) (Ioi (0 : ℝ)) := h123.add ht4
    change ∫ x in Ioi (0 : ℝ), ‖fg σ (fzc σ)‖ * ((1 / 2 : ℝ) * (t1 x + t2 x + t3 x + t4 x + t5 x)) =
      _
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add h1234 ht5, MeasureTheory.integral_add h123 ht4,
      MeasureTheory.integral_add h12 ht3, MeasureTheory.integral_add ht1 ht2]
    dsimp only [t1, t2, t3, t4, t5]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      hbt_eval 1 2 (by lia), hbt_eval 2 2 (by lia), hbt_eval 2 4 (by lia),
      hbt_eval 3 4 (by lia), hbt_eval 4 4 (by lia)]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hint_le (le_of_eq hg_eval))
    (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
      (pow_nonneg (inv_nonneg.mpr (fR_pos σ).le) n))
  refine le_trans hmul (le_of_eq ?_)
  field_simp [Real.pi_pos.ne']

/-! ### 2. Leak-Free Cancellation-Preserving `dreal` Bounds (`σ < 0` & `σ ≥ 0`) -/

/-- Shared real-cut `tan² φ` integrand for `ireal n σ`. -/
private noncomputable def freal (n : ℕ) (σ φ : ℝ) : ℝ :=
  2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
    Real.sqrt (fym σ - Real.tan φ ^ 2) *
    ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ /
      (fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1)

private theorem Freal_continuousOn (n : ℕ) (σ : ℝ) :
    ContinuousOn (freal n σ) (uIcc 0 (Real.arctan (Real.sqrt (fym σ)))) := by
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  have hφm_lt : φm < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos_pos : ∀ φ ∈ uIcc (0 : ℝ) φm, 0 < Real.cos φ := by
    intro φ hφ; rw [Set.uIcc_of_le hφm_pos.le] at hφ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
  have htan_cont : ContinuousOn Real.tan (uIcc 0 φm) :=
    (ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
      fun φ hφ => (hcos_pos φ hφ).ne').congr fun φ _ => Real.tan_eq_sin_div_cos φ
  unfold freal
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((((continuousOn_const.mul (Real.continuous_sin.pow 2).continuousOn).mul
      (Real.continuous_cos.pow (2 * n)).continuousOn).mul
      (Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub (htan_cont.pow 2))
        (mapsTo_univ _ _))).mul
      (continuous_norm.continuousOn.comp
        ((Complex.continuous_ofReal.continuousOn.comp
          (continuousOn_const.mul (continuousOn_const.add (htan_cont.pow 2))) (mapsTo_univ _ _)).sub
          continuousOn_const) (mapsTo_univ _ _)))
  · exact (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_const.add (htan_cont.pow 2)))).sub continuousOn_const
  · intro φ _
    have hge : fr1 σ ≤ fr1 σ * (1 + Real.tan φ ^ 2) := by
      nlinarith only [sq_nonneg (Real.tan φ), fr1_pos σ]
    have h1 := lt_of_lt_of_le (inv_fs_lt_fr1 σ) hge
    have h2 := mul_lt_mul_of_pos_left h1 (fs_pos σ); rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h2
    exact (by linarith : 0 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1).ne'

private theorem Freal_nonneg (n : ℕ) (σ : ℝ) {φ : ℝ} :
    0 ≤ freal n σ φ := by
  unfold freal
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

/-- Combined single-integral representation of `dreal n σ` on `[0, arctan √(fym σ)]`. -/
private theorem dreal_eq_tan_integral (n : ℕ) (σ : ℝ) :
    dreal n σ = (fs σ / (2 * Real.pi * fu σ * Real.sin (fth σ))) * (fr1 σ)⁻¹ ^ n *
      ∫ φ in (0 : ℝ)..(Real.arctan (Real.sqrt (fym σ))),
        ((fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) *
          freal n σ φ := by
  unfold dreal
  rw [ireal_eq_tan_sub (n + 1) σ, ireal_eq_tan_sub n σ]
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hi1 : IntervalIntegrable (fun φ => (fR σ / fr1 σ) * Real.cos φ ^ 2 * freal n σ φ) volume 0 φm
    :=
    ((continuousOn_const.mul (Real.continuous_cos.pow 2).continuousOn).mul (Freal_continuousOn n
      σ)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun φ => (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) *
    freal n σ φ)
      volume 0 φm :=
    (continuousOn_const.mul (Freal_continuousOn n σ)).intervalIntegrable
  have hFsucc : ∀ φ : ℝ, freal (n + 1) σ φ = Real.cos φ ^ 2 * freal n σ φ := fun φ => by
    unfold freal
    rw [show 2 * (n + 1) = 2 * n + 2 by lia, pow_add]; ring
  have hsplit : (∫ φ in (0 : ℝ)..φm,
        ((fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) *
          freal n σ φ) =
      (fR σ / fr1 σ) * (∫ φ in (0 : ℝ)..φm, freal (n + 1) σ φ) -
        (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * (∫ φ in (0 : ℝ)..φm, freal n σ φ)
          := by
    have hcongr : ∫ φ in (0 : ℝ)..φm,
        ((fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) *
          freal n σ φ =
        ∫ φ in (0 : ℝ)..φm,
          ((fR σ / fr1 σ) * Real.cos φ ^ 2 * freal n σ φ -
           (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * freal n σ φ) :=
      intervalIntegral.integral_congr fun φ _ => by ring
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2]
    have h1 : ∫ φ in (0 : ℝ)..φm, (fR σ / fr1 σ) * Real.cos φ ^ 2 * freal n σ φ =
        (fR σ / fr1 σ) * ∫ φ in (0 : ℝ)..φm, freal (n + 1) σ φ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [hFsucc]; ring
    have h2 : ∫ φ in (0 : ℝ)..φm, (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * freal n σ
      φ =
        (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * ∫ φ in (0 : ℝ)..φm, freal n σ φ :=
          by
      rw [intervalIntegral.integral_const_mul]
    rw [h1, h2]
  have hL : (fR σ * (fs σ / (2 * Real.pi * fu σ) * (fr1 σ)⁻¹ ^ (n + 1) * ∫ φ in (0 : ℝ)..φm, freal
    (n + 1) σ φ) -
      alphaCoeff (n + 1) / alphaCoeff n * Real.cos (fth σ) *
        (fs σ / (2 * Real.pi * fu σ) * (fr1 σ)⁻¹ ^ n * ∫ φ in (0 : ℝ)..φm, freal n σ φ)) / Real.sin
          (fth σ) =
      (fs σ / (2 * Real.pi * fu σ * Real.sin (fth σ))) * (fr1 σ)⁻¹ ^ n *
        ((fR σ / fr1 σ) * (∫ φ in (0 : ℝ)..φm, freal (n + 1) σ φ) -
          (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) * (∫ φ in (0 : ℝ)..φm, freal n σ
            φ)) := by
    rw [pow_succ]
    field_simp [(fr1_pos σ).ne', Real.pi_pos.ne', (fu_pos σ).ne', (sin_fth_pos σ).ne']
  rw [hsplit]; exact hL

/-- Cancellation-preserving real-cut bound for `dop` (`σ < 0` primary; valid for all `σ : ℝ`, `n ≥
2`). -/
theorem dreal_bound_neg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |dreal n σ| ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((|((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin
          (fth σ)|) *
          ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)) +
        ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) *
          (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ)) := by
  rw [dreal_eq_tan_integral]
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  have hφm_lt : φm < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set C1 : ℝ := |fR σ / fr1 σ - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)|
  set pre : ℝ := (fs σ / (2 * Real.pi * fu σ * Real.sin (fth σ))) * (fr1 σ)⁻¹ ^ n
  have hpre_pos : 0 < pre := mul_pos (div_pos (fs_pos σ) (mul_pos (mul_pos (mul_pos (by norm_num)
    Real.pi_pos) (fu_pos σ)) (sin_fth_pos σ)))
    (pow_pos (inv_pos.mpr (fr1_pos σ)) n)
  rw [abs_mul, abs_of_pos hpre_pos]
  let hInt : ℝ → ℝ := fun φ =>
    ((fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) *
      freal n σ φ
  let hDom : ℝ → ℝ := fun φ => C1 * freal n σ φ + (fR σ / fr1 σ) * (Real.sin φ ^ 2 * freal n σ φ)
  have hInt_cont : ContinuousOn hInt (uIcc 0 φm) :=
    ((continuousOn_const.mul (Real.continuous_cos.pow 2).continuousOn).sub continuousOn_const).mul
      (Freal_continuousOn n σ)
  have hF_int : IntervalIntegrable (freal n σ) volume 0 φm := (Freal_continuousOn n
    σ).intervalIntegrable
  have hsinF_int : IntervalIntegrable (fun φ => Real.sin φ ^ 2 * freal n σ φ) volume 0 φm :=
    ((Real.continuous_sin.pow 2).continuousOn.mul (Freal_continuousOn n σ)).intervalIntegrable
  have hDom_int : IntervalIntegrable hDom volume 0 φm :=
    (hF_int.const_mul C1).add (hsinF_int.const_mul (fR σ / fr1 σ))
  have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) φm, |hInt φ| ≤ hDom φ := by
    intro φ _
    dsimp only [hInt, hDom]
    rw [abs_mul, abs_of_nonneg (Freal_nonneg n σ)]
    have hsplit : (fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos
      (fth σ) =
        (fR σ / fr1 σ - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) -
        (fR σ / fr1 σ) * Real.sin φ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ; linear_combination (fR σ / fr1 σ) * hsc
    rw [hsplit]
    have habs : |fR σ / fr1 σ - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ) -
        (fR σ / fr1 σ) * Real.sin φ ^ 2| ≤ C1 + (fR σ / fr1 σ) * Real.sin φ ^ 2 := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) (sq_nonneg _))]
    have := mul_le_mul_of_nonneg_right habs (Freal_nonneg n σ (φ := φ))
    linarith
  have hmono : |∫ φ in (0 : ℝ)..φm, hInt φ| ≤
      C1 * (∫ φ in (0 : ℝ)..φm, freal n σ φ) +
      (fR σ / fr1 σ) * (∫ φ in (0 : ℝ)..φm, Real.sin φ ^ 2 * freal n σ φ) := by
    calc |∫ φ in (0 : ℝ)..φm, hInt φ|
        ≤ ∫ φ in (0 : ℝ)..φm, |hInt φ| := intervalIntegral.abs_integral_le_integral_abs hφm_pos.le
      _ ≤ ∫ φ in (0 : ℝ)..φm, hDom φ := intervalIntegral.integral_mono_on hφm_pos.le
            (hInt_cont.abs.intervalIntegrable) hDom_int hpt
      _ = C1 * (∫ φ in (0 : ℝ)..φm, freal n σ φ) +
          (fR σ / fr1 σ) * (∫ φ in (0 : ℝ)..φm, Real.sin φ ^ 2 * freal n σ φ) := by
            dsimp only [hDom]
            rw [intervalIntegral.integral_add (hF_int.const_mul C1) (hsinF_int.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hterm1 : pre * (C1 * (∫ φ in (0 : ℝ)..φm, freal n σ φ)) ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((|((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin
          (fth σ)|) *
          ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ))) := by
    have hI : pre * (C1 * (∫ φ in (0 : ℝ)..φm, freal n σ φ)) = (C1 / Real.sin (fth σ)) * |ireal n σ|
      := by
      rw [abs_of_nonneg (ireal_nonneg n σ), ireal_eq_tan_sub]
      dsimp only [pre, φm]; change _ = (C1 / Real.sin (fth σ)) * (_ * ∫ φ in (0 : ℝ)..φm, freal n σ
        φ)
      ring
    rw [hI]
    have h1 := mul_le_mul_of_nonneg_left (ireal_bound_neg hn σ)
      (div_nonneg (show 0 ≤ C1 from abs_nonneg _) (sin_fth_pos σ).le)
    refine le_trans h1 (le_of_eq ?_)
    have hC1_rew : (C1 / Real.sin (fth σ)) * alphaCoeff n =
        alphaCoeff (n + 1) *
          |((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin
            (fth σ)| := by
      rw [abs_div, abs_of_pos (sin_fth_pos σ), ← alphaCoeff_inv_ratio (by lia : 1 ≤ n)]
      dsimp only [C1]
      have ha0 : 0 < alphaCoeff n := alphaCoeff_pos n
      have ha1 : 0 < alphaCoeff (n + 1) := alphaCoeff_pos (n + 1)
      have hpull : alphaCoeff (n + 1) * |alphaCoeff n / alphaCoeff (n + 1) * (fR σ / fr1 σ) -
        Real.cos (fth σ)| =
          |fR σ / fr1 σ - alphaCoeff (n + 1) / alphaCoeff n * Real.cos (fth σ)| * alphaCoeff n := by
        calc
          alphaCoeff (n + 1) *
              |alphaCoeff n / alphaCoeff (n + 1) * (fR σ / fr1 σ) - Real.cos (fth σ)|
              = |alphaCoeff (n + 1) *
                  (alphaCoeff n / alphaCoeff (n + 1) * (fR σ / fr1 σ) - Real.cos (fth σ))| := by
                rw [abs_mul, abs_of_pos ha1]
          _ = |(fR σ / fr1 σ - alphaCoeff (n + 1) / alphaCoeff n * Real.cos (fth σ)) * alphaCoeff n|
            := by
                congr 1; field_simp [ha0.ne', ha1.ne']
          _ = _ := by rw [abs_mul, abs_of_pos ha0]
      rw [div_mul_eq_mul_div, ← hpull, mul_div_assoc]
    calc C1 / Real.sin (fth σ) * (2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖ *
            ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)))
        = ((C1 / Real.sin (fth σ)) * alphaCoeff n) * (2 * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖ *
            ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ))) := by ring
      _ = _ := by rw [hC1_rew]; ring
  let G2 : ℝ → ℝ := fun φ =>
    (2 * Real.sqrt (fym σ) / fs σ) *
      ((‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * (Real.sin φ ^ 2 * Real.cos φ ^ (2 * n + 2)) +
        Real.sin φ ^ 4 * Real.cos φ ^ (2 * n))
  have hG2_cont : Continuous G2 := by
    dsimp only [G2]
    exact continuous_const.mul
      ((continuous_const.mul ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow (2 * n +
        2)))).add
        ((Real.continuous_sin.pow 4).mul (Real.continuous_cos.pow (2 * n))))
  have hpt2 : ∀ φ ∈ Set.Icc (0 : ℝ) φm, Real.sin φ ^ 2 * freal n σ φ ≤ G2 φ := by
    intro φ hφ
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hφm_lt⟩
    by_cases hφ0 : φ = 0
    · subst hφ0; dsimp only [G2]; unfold freal
      simp only [Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        mul_zero, zero_mul, zero_div, add_zero, le_rfl]
    · have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hφ.1 (Ne.symm hφ0))
          (by linarith [hφ.2, hφm_lt, Real.pi_pos])
      have hsr_gt : fs σ * fr1 σ * Real.tan φ ^ 2 < fs σ * (fr1 σ * (1 + Real.tan φ ^ 2)) - 1 := by
        have h1 := mul_lt_mul_of_pos_left (inv_fs_lt_fr1 σ) (fs_pos σ)
        rw [mul_inv_cancel₀ (fs_pos σ).ne'] at h1; linarith
      have hden_pos : 0 < fs σ * fr1 σ * Real.tan φ ^ 2 :=
        mul_pos (mul_pos (fs_pos σ) (fr1_pos σ))
          (sq_pos_of_pos (by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hc))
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
      have hF_le : freal n σ φ ≤
          (2 * Real.sqrt (fym σ) / fs σ) *
            ((‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * Real.cos φ ^ (2 * n + 2) +
              Real.sin φ ^ 2 * Real.cos φ ^ (2 * n)) := by
        unfold freal
        have hnum_le : 2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) *
            Real.sqrt (fym σ - Real.tan φ ^ 2) *
            ‖(fr1 σ * (1 + Real.tan φ ^ 2) : ℝ) - fzc σ‖ ≤
            2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) * Real.sqrt (fym σ) *
              (‖(fr1 σ : ℂ) - fzc σ‖ + fr1 σ * Real.tan φ ^ 2) := by
          have hp1 : 0 ≤ 2 * Real.sin φ ^ 2 * Real.cos φ ^ (2 * n) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hc.le _)
          have hp2 := mul_le_mul hrad_le htri (norm_nonneg _) (Real.sqrt_nonneg _)
          linarith [mul_le_mul_of_nonneg_left hp2 hp1]
        have hdiv := div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (sq_nonneg _))
          (pow_nonneg hc.le _)) (Real.sqrt_nonneg _)) (add_nonneg (norm_nonneg _) (mul_nonneg
            (fr1_pos σ).le (sq_nonneg _))))
          hnum_le hden_pos hsr_gt.le
        refine le_trans hdiv (le_of_eq ?_)
        rw [Real.tan_eq_sin_div_cos, div_pow,
          show Real.cos φ ^ (2 * n + 2) = Real.cos φ ^ (2 * n) * Real.cos φ ^ 2 by rw [← pow_add]]
        field_simp [hc.ne', hsin_pos.ne', (fs_pos σ).ne', (fr1_pos σ).ne']
      have hmul := mul_le_mul_of_nonneg_left hF_le (sq_nonneg (Real.sin φ))
      refine le_trans hmul (le_of_eq ?_); dsimp only [G2]; ring
  have hint2_le : (∫ φ in (0 : ℝ)..φm, Real.sin φ ^ 2 * freal n σ φ) ≤
      (2 * Real.sqrt (fym σ) / fs σ) * wallisW 0 n *
        (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ + 3 / (2 * ((n : ℝ) + 2))) := by
    have h1 := intervalIntegral.integral_mono_on hφm_pos.le hsinF_int
      (hG2_cont.intervalIntegrable 0 φm) hpt2
    have h2 : (∫ φ in (0 : ℝ)..φm, G2 φ) ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), G2 φ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hG2_cont.intervalIntegrable (μ := volume) 0 φm)
        (hG2_cont.intervalIntegrable (μ := volume) φm (Real.pi / 2))
      have hrem : 0 ≤ ∫ φ in φm..(Real.pi / 2), G2 φ :=
        intervalIntegral.integral_nonneg hφm_lt.le fun φ hφ => by
          dsimp only [G2]
          have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hφ.1, hφm_pos, Real.pi_pos], hφ.2⟩
          exact mul_nonneg (div_nonneg (by positivity) (fs_pos σ).le)
            (add_nonneg (mul_nonneg (div_nonneg (norm_nonneg _) (fr1_pos σ).le)
              (mul_nonneg (sq_nonneg _) (pow_nonneg hcos_nn _)))
              (mul_nonneg (pow_nonneg (sq_nonneg (Real.sin φ)) 2 |> fun h => by simpa [← pow_mul]
                using h)
                (pow_nonneg hcos_nn _)))
      linarith
    have hG2_eval : (∫ φ in (0 : ℝ)..(Real.pi / 2), G2 φ) =
        (2 * Real.sqrt (fym σ) / fs σ) *
          ((‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * wallisW 0 (n + 1) + wallisW 1 n) := by
      dsimp only [G2]
      have ha : IntervalIntegrable (fun φ : ℝ => (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) *
          (Real.sin φ ^ 2 * Real.cos φ ^ (2 * n + 2))) volume 0 (Real.pi / 2) :=
        (continuous_const.mul ((Real.continuous_sin.pow 2).mul (Real.continuous_cos.pow
          _))).intervalIntegrable _ _
      have hb : IntervalIntegrable (fun φ : ℝ => Real.sin φ ^ 4 * Real.cos φ ^ (2 * n)) volume 0
        (Real.pi / 2) :=
        ((Real.continuous_sin.pow 4).mul (Real.continuous_cos.pow _)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ha hb,
        intervalIntegral.integral_const_mul]
      rfl
    have hw1 : wallisW 0 (n + 1) ≤ wallisW 0 n := by
      have hrec := wallisW_succ_right 0 n
      simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
      nlinarith only [hrec, wallisW_pos 0 n]
    have hw2 : wallisW 1 n = (3 / (2 * ((n : ℝ) + 2))) * wallisW 0 n := by
      have hrec := wallisW_succ_left 0 n
      simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
      have hd : (2 * ((n : ℝ) + 2)) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff hd]; linarith
    refine le_trans (le_trans h1 h2) ?_
    rw [hG2_eval, hw2]
    have hinner : (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ) * wallisW 0 (n + 1) +
        3 / (2 * ((n : ℝ) + 2)) * wallisW 0 n ≤
        wallisW 0 n * (‖(fr1 σ : ℂ) - fzc σ‖ / fr1 σ + 3 / (2 * ((n : ℝ) + 2))) := by
      have hm := mul_le_mul_of_nonneg_left hw1 (div_nonneg (norm_nonneg ((fr1 σ : ℂ) - fzc σ))
        (fr1_pos σ).le)
      linarith
    have := mul_le_mul_of_nonneg_left hinner
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (fym σ))) (fs_pos σ).le)
    linarith
  have hterm2 : pre * ((fR σ / fr1 σ) * (∫ φ in (0 : ℝ)..φm, Real.sin φ ^ 2 * freal n σ φ)) ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        (((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) *
          (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ)) := by
    have hm := mul_le_mul_of_nonneg_left hint2_le
      (mul_nonneg hpre_pos.le (div_nonneg (fR_pos σ).le (fr1_pos σ).le))
    refine le_trans (by linarith : pre * ((fR σ / fr1 σ) * _) ≤ _) (le_trans hm (le_of_eq ?_))
    dsimp only [pre]; unfold alphaCoeff fKA fKB
    simp only [Nat.add_sub_cancel]
    have hpi := Real.pi_pos.ne'; have hfs := (fs_pos σ).ne'; have hfu := (fu_pos σ).ne'
    have hfg := (norm_pos_iff.mpr (fg_zc_ne_zero σ)).ne'
    have hR := (fR_pos σ).ne'; have hr1 := (fr1_pos σ).ne'; have hsin := (sin_fth_pos σ).ne'
    rw [pow_succ, div_pow, inv_pow, inv_pow]
    field_simp [hpi, hfs, hfu, hfg, hR, hr1, hsin]; ring
  have hmul := mul_le_mul_of_nonneg_left hmono hpre_pos.le
  linarith

/-- Real-cut bound for `dop` on `σ ≥ 0`, `n ≥ 2`. -/
theorem dreal_bound_pos {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) :
    |dreal n σ| ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) *
        ((max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ)))
            |Real.cos (fth σ)| / Real.sin (fth σ)) *
          ((fR σ / fr1 σ) ^ n * (fM0 σ / 2))) := by
  rw [dreal_eq_tan_integral]
  set φm : ℝ := Real.arctan (Real.sqrt (fym σ))
  have hφm_pos : 0 < φm := Real.arctan_pos.mpr (Real.sqrt_pos.mpr (fym_pos σ))
  set anr : ℝ := (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1)
  set Cpos : ℝ := max (anr * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ))) |Real.cos (fth σ)|
  set pre : ℝ := (fs σ / (2 * Real.pi * fu σ * Real.sin (fth σ))) * (fr1 σ)⁻¹ ^ n
  have hpre_pos : 0 < pre := mul_pos (div_pos (fs_pos σ) (mul_pos (mul_pos (mul_pos (by norm_num)
    Real.pi_pos) (fu_pos σ)) (sin_fth_pos σ)))
    (pow_pos (inv_pos.mpr (fr1_pos σ)) n)
  have hCpos_nn : 0 ≤ Cpos := le_trans (abs_nonneg _) (le_max_right _ _)
  rw [abs_mul, abs_of_pos hpre_pos]
  let hInt : ℝ → ℝ := fun φ =>
    ((fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos (fth σ)) *
      freal n σ φ
  have hInt_cont : ContinuousOn hInt (uIcc 0 φm) :=
    ((continuousOn_const.mul (Real.continuous_cos.pow 2).continuousOn).sub continuousOn_const).mul
      (Freal_continuousOn n σ)
  have hF_int : IntervalIntegrable (freal n σ) volume 0 φm := (Freal_continuousOn n
    σ).intervalIntegrable
  have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) φm,
      |hInt φ| ≤ ((alphaCoeff (n + 1) / alphaCoeff n) * Cpos) * freal n σ φ := by
    intro φ _
    dsimp only [hInt]
    rw [abs_mul, abs_of_nonneg (Freal_nonneg n σ)]
    refine mul_le_mul_of_nonneg_right ?_ (Freal_nonneg n σ)
    have ha_pos : 0 < alphaCoeff (n + 1) / alphaCoeff n := div_pos (alphaCoeff_pos _)
      (alphaCoeff_pos _)
    have hfac : (fR σ / fr1 σ) * Real.cos φ ^ 2 - (alphaCoeff (n + 1) / alphaCoeff n) * Real.cos
      (fth σ) =
        (alphaCoeff (n + 1) / alphaCoeff n) * (anr * (fR σ / fr1 σ) * Real.cos φ ^ 2 - Real.cos (fth
          σ)) := by
      have hinv : (alphaCoeff (n + 1) / alphaCoeff n) * anr = 1 := by
        dsimp only [anr]; rw [← alphaCoeff_inv_ratio (by lia : 1 ≤ n)]
        field_simp [(alphaCoeff_pos n).ne', (alphaCoeff_pos (n + 1)).ne']
      linear_combination (fR σ / fr1 σ) * Real.cos φ ^ 2 * hinv.symm
    rw [hfac, abs_mul, abs_of_pos ha_pos]
    refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
    have hanr_pos : 0 < anr := by
      dsimp only [anr]; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_pos (by linarith) (by linarith)
    have hterm_nn : 0 ≤ anr * (fR σ / fr1 σ) * Real.cos φ ^ 2 :=
      mul_nonneg (mul_nonneg hanr_pos.le (div_nonneg (fR_pos σ).le (fr1_pos σ).le)) (sq_nonneg _)
    have hterm_le : anr * (fR σ / fr1 σ) * Real.cos φ ^ 2 ≤ anr * (fR σ / fr1 σ) := by
      have hcs : Real.cos φ ^ 2 ≤ 1 := by
        linarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ)]
      nlinarith only [hcs, mul_nonneg hanr_pos.le (div_nonneg (fR_pos σ).le (fr1_pos σ).le)]
    rw [abs_le]; constructor
    · have h1 : -|Real.cos (fth σ)| ≤ -Real.cos (fth σ) := neg_le_neg (le_abs_self _)
      have h2 : |Real.cos (fth σ)| ≤ Cpos := le_max_right _ _
      linarith
    · have h1 : min 0 (Real.cos (fth σ)) ≤ Real.cos (fth σ) := min_le_right _ _
      have h2 : anr * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ)) ≤ Cpos := le_max_left _ _
      linarith
  have hint_le : |∫ φ in (0 : ℝ)..φm, hInt φ| ≤
      ((alphaCoeff (n + 1) / alphaCoeff n) * Cpos) * (∫ φ in (0 : ℝ)..φm, freal n σ φ) := by
    calc |∫ φ in (0 : ℝ)..φm, hInt φ|
        ≤ ∫ φ in (0 : ℝ)..φm, |hInt φ| := intervalIntegral.abs_integral_le_integral_abs hφm_pos.le
      _ ≤ ∫ φ in (0 : ℝ)..φm, ((alphaCoeff (n + 1) / alphaCoeff n) * Cpos) * freal n σ φ :=
            intervalIntegral.integral_mono_on hφm_pos.le (hInt_cont.abs.intervalIntegrable)
              (hF_int.const_mul _) hpt
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hI : pre * (((alphaCoeff (n + 1) / alphaCoeff n) * Cpos) * (∫ φ in (0 : ℝ)..φm, freal n σ φ))
    =
      ((alphaCoeff (n + 1) / alphaCoeff n) * (Cpos / Real.sin (fth σ))) * |ireal n σ| := by
    rw [abs_of_nonneg (ireal_nonneg n σ), ireal_eq_tan_sub]
    dsimp only [pre, φm]; change _ = _ * (_ * ∫ φ in (0 : ℝ)..φm, freal n σ φ)
    ring
  have hmul := mul_le_mul_of_nonneg_left hint_le hpre_pos.le
  rw [hI] at hmul
  have hbd := mul_le_mul_of_nonneg_left (ireal_bound_pos hn hσ)
    (mul_nonneg (div_nonneg (alphaCoeff_pos (n + 1)).le (alphaCoeff_pos n).le)
      (div_nonneg hCpos_nn (sin_fth_pos σ).le))
  refine le_trans hmul (le_trans hbd (le_of_eq ?_))
  have ha0 := (alphaCoeff_pos n).ne'
  field_simp [ha0]

/-- Combined two-cut normalized error bound for `dop n σ` around `dmain n σ` (`n ≥ 2`). -/
theorem dop_sub_Dmain_le_eD {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    |dop n σ - dmain n σ| ≤
      (2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖) * eD n σ := by
  rw [dop_eq_Dcpx_add_Dreal (by lia : 1 ≤ n) σ,
    show dcpx n σ + dreal n σ - dmain n σ = (dcpx n σ - dmain n σ) + dreal n σ by ring]
  refine le_trans (abs_add_le _ _) ?_
  have hc := dcpx_rem_bound hn σ
  unfold eD
  by_cases hσ : σ < 0
  · simp only [hσ, ↓reduceIte]
    linarith [dreal_bound_neg hn σ]
  · simp only [hσ, ↓reduceIte]
    linarith [dreal_bound_pos hn (le_of_not_gt hσ)]

/-! ### 3. Derivative-Free Vieta Left-Endpoint Trapping, `jbeta_5_5` & Antitone `eD` Envelopes -/

/-- Elementary Vieta identities for `∏_{i ∈ s} (X + C (f i))`. -/
private theorem prod_X_add_C_coeff_zero_one {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).coeff 0 = (∏ i ∈ s, f i) ∧
    (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).coeff 1 =
      (∏ i ∈ s, f i) * ∑ i ∈ s, (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a t ha ih =>
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa : f a ≠ 0 := (hf a (Finset.mem_insert_self a t)).ne'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set R : Polynomial ℝ := ∏ i ∈ t, (Polynomial.X + Polynomial.C (f i))
    have hc0 : ((Polynomial.X + Polynomial.C (f a)) * R).coeff 0 = f a * R.coeff 0 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add,
        Polynomial.coeff_C_mul]
    have hc1 : ((Polynomial.X + Polynomial.C (f a)) * R).coeff 1 = R.coeff 0 + f a * R.coeff 1 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    refine ⟨by rw [hc0, ih'.1], ?_⟩
    rw [hc1, ih'.1, ih'.2]
    field_simp [hfa]

/-- Vieta inverse-root sum identity for any real polynomial with simple negative roots. -/
theorem vieta_inv_root_sum {P : Polynomial ℝ} (hlc : 0 < P.leadingCoeff)
    {rf : Fin P.natDegree → ℝ} (hm : StrictMono rf)
    (hprop : ∀ i : Fin P.natDegree, rf i < 0 ∧ P.eval (rf i) = 0) :
    P.coeff 0 = P.leadingCoeff * ∏ i : Fin P.natDegree, (-rf i) ∧
    P.coeff 1 = P.coeff 0 * ∑ i : Fin P.natDegree, (-rf i)⁻¹ := by
  classical
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  let s : Finset ℝ := Finset.univ.image rf
  have hs_card : s.card = P.natDegree := by
    rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
  have hdvd : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ P := by
    refine finset_prod_X_sub_C_dvd_of_roots fun a ha => ?_
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    exact (hprop i).2
  rcases hdvd with ⟨Q, hQ⟩
  have hprod_monic : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic s _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hprod_deg : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic s _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp [hs_card]
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hQ, h0, mul_zero])
  have hdegQ : Q.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hprod_monic.ne_zero hQ0, hprod_deg] at hdeg; lia
  have hQ_eq : Q = Polynomial.C P.leadingCoeff := by
    have hQc := Polynomial.eq_C_of_natDegree_eq_zero hdegQ
    have hlc_eq := congrArg Polynomial.leadingCoeff hQ
    rw [Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul, hQc,
      Polynomial.leadingCoeff_C] at hlc_eq
    rw [hQc, ← hlc_eq]
  have hfac : P = Polynomial.C P.leadingCoeff * ∏ i : Fin P.natDegree, (Polynomial.X + Polynomial.C
    (-rf i)) := by
    conv_lhs => rw [hQ, hQ_eq, mul_comm]
    congr 1
    rw [Finset.prod_image (fun a _ b _ h => hm.injective h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sub_eq_add_neg]
  have hv := prod_X_add_C_coeff_zero_one Finset.univ (fun i => -rf i) (fun i _ => neg_pos.mpr (hprop
    i).1)
  have hc0 : P.coeff 0 = P.leadingCoeff * ∏ i : Fin P.natDegree, (-rf i) := by
    conv_lhs => rw [hfac]
    rw [Polynomial.coeff_C_mul, hv.1]
  have hc1 : P.coeff 1 = P.coeff 0 * ∑ i : Fin P.natDegree, (-rf i)⁻¹ := by
    conv_lhs => rw [hfac]
    rw [Polynomial.coeff_C_mul, hv.2, hc0]; ring
  exact ⟨hc0, hc1⟩

/-- Vieta lower bound `fu σ ≥ 24 / (n² (n + 2))` for EVERY root `-fu σ` of `b132 n` (`n ≥ 60`). -/
theorem b132_root_u_ge_vieta {n : ℕ} (hn : 60 ≤ n)
    {rf : Fin (b132 n).natDegree → ℝ} (hm : StrictMono rf) (he : ∀ i, (b132 n).eval (rf i) = 0)
    (i : Fin (b132 n).natDegree) {σ : ℝ} (hσ : rf i = -fu σ) :
    24 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) ≤ fu σ := by
  rcases b132_hasSimpleNegativeRoots_of_ge_60 hn with ⟨hlc, r0, hr0_mono, hr0_prop⟩
  have hP0 : b132 n ≠ 0 := by
    intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact lt_irrefl 0 hlc
  have hreq : rf = r0 := strictMono_roots_unique hP0 hm hr0_mono he (fun k => (hr0_prop k).2)
  have hprop : ∀ k : Fin (b132 n).natDegree, rf k < 0 ∧ (b132 n).eval (rf k) = 0 := by
    rw [hreq]; exact hr0_prop
  have hv := vieta_inv_root_sum hlc hm hprop
  have hc0 : (b132 n).coeff 0 = (n : ℝ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, b132_eval_zero n (by lia)]
  have hc1 : (b132 n).coeff 1 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 5) / 24 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by lia : 1 ≤ n)
    rw [show 1 + m = m + 1 by lia, b132_coeff_one m]
    push_cast; ring
  have hle_sum : (-rf i)⁻¹ ≤ ∑ k : Fin (b132 n).natDegree, (-rf k)⁻¹ :=
    Finset.single_le_sum (f := fun k : Fin (b132 n).natDegree => (-rf k)⁻¹)
      (fun k _ => inv_nonneg.mpr (neg_pos.mpr (hprop k).1).le) (Finset.mem_univ i)
  have hsum_eq : ∑ k : Fin (b132 n).natDegree, (-rf k)⁻¹ =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 5) / 24 := by
    have h2 := hv.2
    rw [hc0, hc1] at h2
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn_ne; linarith
  have hfu_eq : -rf i = fu σ := by linarith
  rw [hfu_eq, hsum_eq] at hle_sum
  have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoly : ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 5) / 24 ≤
      (n : ℝ) ^ 2 * ((n : ℝ) + 2) / 24 := by
    have hdiff : (n : ℝ) ^ 2 * ((n : ℝ) + 2) - ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) + 5) =
        13 * (n : ℝ) - 10 := by ring
    linarith
  have hinv_le : (fu σ)⁻¹ ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 2) / 24 := le_trans hle_sum hpoly
  have hden_pos : 0 < (n : ℝ) ^ 2 * ((n : ℝ) + 2) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hm1 := mul_le_mul_of_nonneg_left hinv_le (fu_pos σ).le
  rw [mul_inv_cancel₀ (fu_pos σ).ne'] at hm1
  nlinarith only [hm1]

/-- Derivative-free Regime L lower bound `S0 ≤ n * sin(fth σ)` at any root `-fu σ` with `σ ≤ -3`. -/
theorem b132_root_S_ge_of_le_neg_three {N1 n : ℕ} (hN1 : 60 ≤ N1) (hn : N1 ≤ n)
    {rf : Fin (b132 n).natDegree → ℝ} (hm : StrictMono rf) (he : ∀ i, (b132 n).eval (rf i) = 0)
    (i : Fin (b132 n).natDegree) {σ S0 : ℝ} (hσ : rf i = -fu σ) (hL : σ ≤ -3)
    (hS0_cube : S0 ^ 3 ≤ (245 / 100 : ℝ) * 24 / (1 + 2 / (N1 : ℝ))) :
    S0 ≤ (n : ℝ) * Real.sin (fth σ) := by
  have hu := b132_root_u_ge_vieta (by lia) hm he i hσ
  have hcube := (regimeL_bounds hL).2.2.2.2.2.2.1
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by positivity
  have hn_ge : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN1_pos hn_ge
  have h1 : (245 / 100 : ℝ) * 24 / (1 + 2 / (N1 : ℝ)) ≤ (245 / 100 : ℝ) * 24 / (1 + 2 / (n : ℝ)) :=
    by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hN1_pos hn_ge
    linarith
  have h2 : (245 / 100 : ℝ) * 24 / (1 + 2 / (n : ℝ)) =
      (n : ℝ) ^ 3 * ((245 / 100 : ℝ) * (24 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)))) := by
    field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 2 ≠ 0)]
  have h3 : (n : ℝ) ^ 3 * ((245 / 100 : ℝ) * (24 / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)))) ≤
      ((n : ℝ) * Real.sin (fth σ)) ^ 3 := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn_pos.le 3)
    nlinarith only [hu, hcube]
  have hS_pos : 0 < (n : ℝ) * Real.sin (fth σ) := mul_pos hn_pos (sin_fth_pos σ)
  have hcube_le : S0 ^ 3 ≤ ((n : ℝ) * Real.sin (fth σ)) ^ 3 := le_trans (le_trans hS0_cube h1) (h2 ▸
    h3)
  by_contra hgt; push Not at hgt
  have hsq : ((n : ℝ) * Real.sin (fth σ)) ^ 2 < S0 ^ 2 := by nlinarith only [hgt, hS_pos]
  nlinarith only [hgt, hsq, hS_pos, hcube_le]

/-- Derivative-free left-endpoint phase trapping: `0 < fPhi n σ` for EVERY root `-fu σ` of `b132 n`
(`n ≥ 60`). -/
theorem b132_root_fPhi_pos_of_ge_60 {n : ℕ} (hn : 60 ≤ n)
    {rf : Fin (b132 n).natDegree → ℝ} (hm : StrictMono rf) (he : ∀ i, (b132 n).eval (rf i) = 0)
    (i : Fin (b132 n).natDegree) {σ : ℝ} (hσ : rf i = -fu σ) :
    0 < fPhi n σ := by
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hpsi := (fpsi_mem_Ioo σ).1
  unfold fPhi
  by_cases hL : σ ≤ -3
  · have hS := b132_root_S_ge_of_le_neg_three (N1 := 60) (S0 := 384 / 100) le_rfl hn hm he i hσ hL
      (by norm_num)
    have hsin_le : Real.sin (fth σ) ≤ fth σ := Real.sin_le (fth_mem_Ioo σ).1.le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith only [hS, mul_le_mul_of_nonneg_left hsin_le hn_nn, hpi_lt, hpsi]
  · have hgt3 : -3 < σ := lt_of_not_ge hL
    have hth_gt : fth (-3) < fth σ := fth_strictMono hgt3
    have hsin3 : (865 / 10000 : ℝ) ≤ Real.sin (fth (-3)) :=
      (regimeML_bounds (σ := -3) le_rfl (by norm_num)).2.2.2.2.2.2.1
    have hth3 : Real.sin (fth (-3)) ≤ fth (-3) := Real.sin_le (fth_mem_Ioo (-3)).1.le
    have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith only [hth_gt, hsin3, hth3, hnR, hpi_lt, hpsi]

/-- Exact rational closed form for `jbeta n 5 5` (`n ≥ 2`). -/
theorem jbeta_5_5 {n : ℕ} (hn : 2 ≤ n) :
    jbeta n 5 5 = 10395 /
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) *
       (2 * (n : ℝ) + 8) * (2 * (n : ℝ) + 10)) := by
  have h := jbeta_step_k (n := n) (k := 4) (p := 4) (by lia)
  rw [jbeta_4_4 hn] at h; simp only [Nat.cast_ofNat] at h
  have hd1 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  have hd3 : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  have hd4 : (2 * (n : ℝ) + 8) ≠ 0 := by positivity
  have hd5 : (2 * (n : ℝ) + 10) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4) hd5)]
  have h1 : (2 * (n : ℝ) + 10) * jbeta n 5 5 =
      11 * (945 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) * (2 * (n : ℝ) + 8)))
        := by linarith
  have := congrArg (· * ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) * (2 * (n : ℝ) + 6) * (2 * (n : ℝ) +
    8))) h1
  field_simp [hd1, hd2, hd3, hd4] at this; linarith

theorem cos_fth_pos_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) : 0 < Real.cos (fth σ) := by
  rw [cos_fth]
  exact mul_pos (by nlinarith only [fsu_pos σ, hσ]) (fR_pos σ)

theorem Jd_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (k p : ℕ) : 0 ≤ jd n σ k p := by
  unfold jd
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 ≤ (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) :=
    div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by linarith)
  exact add_nonneg (mul_nonneg (add_nonneg h1 h2) (jbeta_pos _ _ _).le)
    (mul_nonneg (abs_nonneg _) (jbeta_pos _ _ _).le)

theorem eB_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) : 0 ≤ eB n σ := by
  unfold eB
  have hA := fA_nonneg σ; have hQ := fQ_nonneg σ
  have h1 : 0 ≤ (1 / 2 : ℝ) * (fA σ * jbeta n 1 2 + fQ σ * jbeta n 2 2 +
      (fA σ) ^ 2 * jbeta n 2 4 + 2 * fA σ * fQ σ * jbeta n 3 4 + (fQ σ) ^ 2 * jbeta n 4 4) := by
    have := (jbeta_pos n 1 2).le; have := (jbeta_pos n 2 2).le; have := (jbeta_pos n 2 4).le
    have := (jbeta_pos n 3 4).le; have := (jbeta_pos n 4 4).le; positivity
  have h2 : 0 ≤ (fR σ / fr1 σ) ^ n * (if σ < 0 then (2 * (n : ℝ) - 1) * fKA σ + fKB σ else fM0 σ /
    2) := by
    refine mul_nonneg (pow_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) n) ?_
    split_ifs
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact add_nonneg (mul_nonneg (by linarith) (fKA_nonneg σ)) (fKB_nonneg σ)
    · exact div_nonneg (fM0_nonneg σ) (by norm_num)
  linarith

theorem eD_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) : 0 ≤ eD n σ := by
  unfold eD
  have hA := fA_nonneg σ; have hQ := fQ_nonneg σ
  have h1 : 0 ≤ (1 / 2 : ℝ) * (fA σ * jd n σ 1 2 + fQ σ * jd n σ 2 2 +
      (fA σ) ^ 2 * jd n σ 2 4 + 2 * fA σ * fQ σ * jd n σ 3 4 + (fQ σ) ^ 2 * jd n σ 4 4) := by
    have := Jd_nonneg hn σ 1 2; have := Jd_nonneg hn σ 2 2; have := Jd_nonneg hn σ 2 4
    have := Jd_nonneg hn σ 3 4; have := Jd_nonneg hn σ 4 4; positivity
  have h2 : 0 ≤ if σ < 0 then
      (|((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin (fth
        σ)|) *
        ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)) +
      ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) * (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ)
    else
      (max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ)))
          |Real.cos (fth σ)| / Real.sin (fth σ)) * ((fR σ / fr1 σ) ^ n * (fM0 σ / 2)) := by
    split_ifs
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ha : 0 ≤ (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) :=
        mul_nonneg (pow_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) n)
          (add_nonneg (mul_nonneg (by linarith) (fKA_nonneg σ)) (fKB_nonneg σ))
      have hb : 0 ≤ ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) *
          (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ) :=
        mul_nonneg (div_nonneg (pow_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) _) (sin_fth_pos
          σ).le)
          (add_nonneg (fKA_nonneg σ) (mul_nonneg (by positivity) (fKB_nonneg σ)))
      exact add_nonneg (mul_nonneg (abs_nonneg _) ha) hb
    · exact mul_nonneg (div_nonneg (le_trans (abs_nonneg _) (le_max_right _ _)) (sin_fth_pos σ).le)
        (mul_nonneg (pow_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) n) (div_nonneg (fM0_nonneg
          σ) (by norm_num)))
  linarith

/-- Leak-free cancellation bound on `|((2n+2)/(2n-1) (R/r1) - cos θ) / sin θ|` for Regimes L & ML.
-/
theorem c_cancel_L_bound {n N1 : ℕ} {σ S_lo g_lo g_hi smax lo_lb c_can : ℝ}
    (hN1 : 2 ≤ N1) (hn : N1 ≤ n) (hσ : σ ≤ 0)
    (hS0 : 0 < S_lo) (hS : S_lo ≤ (n : ℝ) * Real.sin (fth σ))
    (hgl : g_lo * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ)
    (hgh : 1 - fR σ / fr1 σ ≤ g_hi * Real.sin (fth σ))
    (hsm : Real.sin (fth σ) ≤ smax)
    (hlo_lb : lo_lb ≤ 3 * (1 - g_hi * smax) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)))
    (hhi_c : 3 / ((2 - 1 / (N1 : ℝ)) * S_lo) - g_lo + smax ≤ c_can)
    (hlo_c : g_hi - lo_lb ≤ c_can) :
    |((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) /
      Real.sin (fth σ)| ≤ c_can := by
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN1_pos hnR
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
    linarith
  have hsin : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have hcos_pos : 0 < Real.cos (fth σ) := cos_fth_pos_of_nonpos hσ
  have hcos_le1 : Real.cos (fth σ) ≤ 1 := Real.cos_le_one _
  set δ : ℝ := 1 - fR σ / fr1 σ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [sub_pos, div_lt_one (fr1_pos σ)]; exact fR_lt_fr1 σ
  have hid : ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) / Real.sin
    (fth σ) =
      3 * (1 - δ) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) - δ / Real.sin (fth σ) +
        (1 - Real.cos (fth σ)) / Real.sin (fth σ) := by
    dsimp only [δ]; field_simp [h2n1.ne', hsin.ne']; ring
  rw [hid, abs_le]
  have h1mcos : (1 - Real.cos (fth σ)) / Real.sin (fth σ) ≤ Real.sin (fth σ) := by
    rw [div_le_iff₀ hsin]
    have hsc := Real.sin_sq_add_cos_sq (fth σ)
    nlinarith only [hsc, hcos_pos, hcos_le1]
  have h1mcos_nn : 0 ≤ (1 - Real.cos (fth σ)) / Real.sin (fth σ) := div_nonneg (by linarith) hsin.le
  have hdel_lo : g_lo ≤ δ / Real.sin (fth σ) := (le_div_iff₀ hsin).mpr hgl
  have hdel_hi : δ / Real.sin (fth σ) ≤ g_hi := (div_le_iff₀ hsin).mpr hgh
  constructor
  · have h1mδ : 1 - g_hi * smax ≤ 1 - δ := by
      have : g_hi * Real.sin (fth σ) ≤ g_hi * smax := by
        have hg_nn : 0 ≤ g_hi := by
          by_contra hneg; push Not at hneg; nlinarith only [hδ_pos, hgh, hsin, hneg]
        exact mul_le_mul_of_nonneg_left hsm hg_nn
      linarith
    have hterm_ge : 3 * (1 - g_hi * smax) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) ≤
        3 * (1 - δ) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos h2n1 hsin).le
    linarith
  · have hden_ge : (2 - 1 / (N1 : ℝ)) * S_lo ≤ (2 * (n : ℝ) - 1) * Real.sin (fth σ) := by
      have hfac : 2 - 1 / (N1 : ℝ) ≤ 2 - 1 / (n : ℝ) := by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hN1_pos hnR
        linarith
      have h2m_nn : 0 ≤ 2 - 1 / (N1 : ℝ) := by
        have : 1 / (N1 : ℝ) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast (by lia : 1 ≤ N1)
        linarith
      have hmul := mul_le_mul hfac hS hS0.le (by linarith)
      have heq : (2 - 1 / (n : ℝ)) * ((n : ℝ) * Real.sin (fth σ)) = (2 * (n : ℝ) - 1) * Real.sin
        (fth σ) := by
        field_simp [hn_pos.ne']
      linarith
    have hden_pos : 0 < (2 - 1 / (N1 : ℝ)) * S_lo := by
      have : 1 / (N1 : ℝ) < 2 := by rw [div_lt_iff₀ hN1_pos]; exact_mod_cast (by lia : 1 < 2 * N1)
      exact mul_pos (by linarith) hS0
    have hterm_le : 3 * (1 - δ) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) ≤
        3 / ((2 - 1 / (N1 : ℝ)) * S_lo) := by
      have h1 : 3 * (1 - δ) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) ≤
          3 / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos h2n1 hsin).le
      exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge)
    linarith

/-- Reusable antitone `eD` envelope on Regimes L & ML (`σ < 0`, `S = n sin θ ≥ S_lo`). -/
theorem eD_le_antitone_L {n N1 : ℕ}
    {σ S_lo A_c Q2_c Q1_c KA_c KB_c g_lo c_can J12 J24 C23 C33 C34 C44 C55 : ℝ}
    (hN1 : 2 ≤ N1) (hn : N1 ≤ n) (hσ : σ < 0)
    (hS0 : 0 < S_lo) (hS : S_lo ≤ (n : ℝ) * Real.sin (fth σ))
    (hA : fA σ ≤ A_c) (hQ : fQ σ ≤ Q2_c / (Real.sin (fth σ)) ^ 2 + Q1_c / Real.sin (fth σ))
    (hKA : fKA σ ≤ KA_c * Real.sin (fth σ)) (hKB : fKB σ ≤ KB_c)
    (hg : g_lo * Real.sin (fth σ) ≤ 1 - fR σ / fr1 σ)
    (hc_can : |((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) /
      Real.sin (fth σ)| ≤ c_can)
    (hAc : 0 ≤ A_c) (hQ2 : 0 ≤ Q2_c) (hQ1 : 0 ≤ Q1_c) (hKAc : 0 ≤ KA_c) (hKBc : 0 ≤ KB_c)
    (hg_nn : 0 ≤ g_lo)
    (hJ12 : jbeta n 1 2 ≤ J12) (hJ24 : jbeta n 2 4 ≤ J24)
    (hC23 : (n : ℝ) ^ 2 * jbeta n 2 3 ≤ C23) (hC33 : (n : ℝ) ^ 3 * jbeta n 3 3 ≤ C33)
    (hC34 : (n : ℝ) ^ 3 * jbeta n 3 4 ≤ C34) (hC44 : (n : ℝ) ^ 4 * jbeta n 4 4 ≤ C44)
    (hC55 : (n : ℝ) ^ 5 * jbeta n 5 5 ≤ C55)
    (hexp_cond : 2 * KA_c ≤ g_lo * (2 * KA_c * S_lo + KB_c)) :
    let qh : ℝ := Q2_c / S_lo ^ 2 + Q1_c / ((N1 : ℝ) * S_lo)
    let c0 : ℝ := (2 * ((N1 : ℝ) + 1)) / (2 * (N1 : ℝ) - 1) + 3 / ((2 - 1 / (N1 : ℝ)) * S_lo)
    eD n σ ≤
      (1 / 2 : ℝ) *
        (A_c * (c0 * J12 + C23 / (S_lo * (N1 : ℝ))) +
         (c0 * C23 + C33 / S_lo) * qh +
         A_c ^ 2 * (c0 * J24 + C34 / (S_lo * (N1 : ℝ) ^ 2)) +
         2 * A_c * (c0 * C34 + C44 / S_lo) * qh / (N1 : ℝ) +
         (c0 * C44 + C55 / S_lo) * qh ^ 2) +
      c_can * (Real.exp (-g_lo * S_lo) * (2 * KA_c * S_lo + KB_c)) +
      Real.exp (-g_lo * S_lo) * (KA_c + (3 / (2 * S_lo)) * KB_c) := by
  intro qh c0
  unfold eD; simp only [hσ, ↓reduceIte]
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_ge2 : (2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN1_pos hnR
  have hsin : 0 < Real.sin (fth σ) := sin_fth_pos σ
  set S : ℝ := (n : ℝ) * Real.sin (fth σ)
  have hS_pos : 0 < S := lt_of_lt_of_le hS0 hS
  have hqh_nn : 0 ≤ qh := add_nonneg (div_nonneg hQ2 (sq_nonneg _)) (div_nonneg hQ1 (by positivity))
  have hcot_le : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ (Real.sin (fth σ))⁻¹ := by
    rw [abs_div, abs_of_pos hsin, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hsin.le) (Real.abs_cos_le_one _)
  have hc0_le : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) +
      3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤ c0 := by
    dsimp only [c0]
    have ha : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) ≤ (2 * ((N1 : ℝ) + 1)) / (2 * (N1 : ℝ) - 1) :=
      by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hnR]
    have hb : 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤
        3 / ((2 - 1 / (N1 : ℝ)) * S_lo) := by
      have h1 : 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤
          3 / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) := by
        have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcot_le (by norm_num : (0 :
          ℝ) ≤ 3))
          (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ) - 1)
        refine le_trans hm (le_of_eq ?_); field_simp [hsin.ne', (by linarith : 2 * (n : ℝ) - 1 ≠ 0)]
      have hden_ge : (2 - 1 / (N1 : ℝ)) * S_lo ≤ (2 * (n : ℝ) - 1) * Real.sin (fth σ) := by
        have hfac : 2 - 1 / (N1 : ℝ) ≤ 2 - 1 / (n : ℝ) := by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hN1_pos hnR; linarith
        have hmul := mul_le_mul hfac hS hS0.le (by
          have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
          linarith)
        have heq : (2 - 1 / (n : ℝ)) * S = (2 * (n : ℝ) - 1) * Real.sin (fth σ) := by
          dsimp only [S]; field_simp [hn_pos.ne']
        linarith
      have hden_pos : 0 < (2 - 1 / (N1 : ℝ)) * S_lo := by
        have : 1 / (N1 : ℝ) < 2 := by rw [div_lt_iff₀ hN1_pos]; linarith
        exact mul_pos (by linarith) hS0
      exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge)
    linarith
  have hc0_nn : 0 ≤ c0 := le_trans (add_nonneg (div_nonneg (by linarith) (by linarith))
    (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by linarith))) hc0_le
  have hQ_div : fQ σ / (n : ℝ) ^ 2 ≤ qh := by
    have h1 : fQ σ / (n : ℝ) ^ 2 ≤ Q2_c / S ^ 2 + Q1_c / ((n : ℝ) * S) := by
      have hdiv := div_le_div_of_nonneg_right hQ (sq_nonneg (n : ℝ))
      refine le_trans hdiv (le_of_eq ?_); dsimp only [S]; field_simp [hn_pos.ne', hsin.ne']
    have h2 : Q2_c / S ^ 2 ≤ Q2_c / S_lo ^ 2 :=
      div_le_div_of_nonneg_left hQ2 (sq_pos_of_pos hS0) (by nlinarith only [hS0, hS])
    have h3 : Q1_c / ((n : ℝ) * S) ≤ Q1_c / ((N1 : ℝ) * S_lo) :=
      div_le_div_of_nonneg_left hQ1 (mul_pos hN1_pos hS0) (mul_le_mul hnR hS hS0.le hn_pos.le)
    linarith
  have hJd_p : ∀ {k p : ℕ} {Jkp Ck1 : ℝ}, k + 1 ≤ n + p →
      jbeta n k (p + 1) ≤ Jkp → (n : ℝ) ^ (k + 1) * jbeta n (k + 1) (p + 1) ≤ Ck1 →
      jd n σ k p ≤ c0 * Jkp + Ck1 / (S_lo * (N1 : ℝ) ^ k) := by
    intro k p Jkp Ck1 _ hJ hC
    unfold jd
    have h1 := mul_le_mul hc0_le hJ (jbeta_pos _ _ _).le hc0_nn
    have h2 : |Real.cos (fth σ) / Real.sin (fth σ)| * jbeta n (k + 1) (p + 1) ≤
        Ck1 / (S_lo * (N1 : ℝ) ^ k) := by
      have ha := mul_le_mul_of_nonneg_right hcot_le (jbeta_pos n (k + 1) (p + 1)).le
      have hrew : (Real.sin (fth σ))⁻¹ * jbeta n (k + 1) (p + 1) =
          ((n : ℝ) ^ (k + 1) * jbeta n (k + 1) (p + 1)) / (S * (n : ℝ) ^ k) := by
        dsimp only [S]; rw [pow_succ']; field_simp [hn_pos.ne', hsin.ne']
      rw [hrew] at ha
      have hC_nn : 0 ≤ Ck1 := le_trans (mul_nonneg (pow_nonneg hn_pos.le _) (jbeta_pos _ _ _).le) hC
      have hden_le : S_lo * (N1 : ℝ) ^ k ≤ S * (n : ℝ) ^ k :=
        mul_le_mul hS (pow_le_pow_left₀ hN1_pos.le hnR k) (pow_nonneg hN1_pos.le k) hS_pos.le
      exact le_trans ha (div_le_div₀ hC_nn hC (mul_pos hS0 (pow_pos hN1_pos k)) hden_le)
    linarith
  have hJd_q : ∀ {k p : ℕ} {Ck Ck1 : ℝ},
      (n : ℝ) ^ k * jbeta n k (p + 1) ≤ Ck → (n : ℝ) ^ (k + 1) * jbeta n (k + 1) (p + 1) ≤ Ck1 →
      (n : ℝ) ^ k * jd n σ k p ≤ c0 * Ck + Ck1 / S_lo := by
    intro k p Ck Ck1 hCk hCk1
    unfold jd
    rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ k), mul_assoc, ← mul_assoc, mul_comm ((n : ℝ) ^
      k), mul_assoc]
    have h1 := mul_le_mul hc0_le hCk (mul_nonneg (pow_nonneg hn_pos.le k) (jbeta_pos _ _ _).le)
      hc0_nn
    have h2 : |Real.cos (fth σ) / Real.sin (fth σ)| * ((n : ℝ) ^ k * jbeta n (k + 1) (p + 1)) ≤ Ck1
      / S_lo := by
      have ha := mul_le_mul_of_nonneg_right hcot_le (mul_nonneg (pow_nonneg hn_pos.le k) (jbeta_pos
        n (k + 1) (p + 1)).le)
      have hrew : (Real.sin (fth σ))⁻¹ * ((n : ℝ) ^ k * jbeta n (k + 1) (p + 1)) =
          ((n : ℝ) ^ (k + 1) * jbeta n (k + 1) (p + 1)) / S := by
        dsimp only [S]; rw [pow_succ']; field_simp [hn_pos.ne', hsin.ne']
      rw [hrew] at ha
      have hC_nn : 0 ≤ Ck1 := le_trans (mul_nonneg (pow_nonneg hn_pos.le _) (jbeta_pos _ _ _).le)
        hCk1
      exact le_trans ha (div_le_div₀ hC_nn hCk1 hS0 hS)
    linarith
  have hJ13 : jbeta n 1 3 ≤ J12 := le_trans (jbeta_anti_p (by lia) (by lia : 2 ≤ 3)) hJ12
  have hJ25 : jbeta n 2 5 ≤ J24 := le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ24
  have hC35 : (n : ℝ) ^ 3 * jbeta n 3 5 ≤ C34 :=
    le_trans (mul_le_mul_of_nonneg_left (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) (pow_nonneg
      hn_pos.le 3)) hC34
  have hC45 : (n : ℝ) ^ 4 * jbeta n 4 5 ≤ C44 :=
    le_trans (mul_le_mul_of_nonneg_left (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) (pow_nonneg
      hn_pos.le 4)) hC44
  have ht1 : fA σ * jd n σ 1 2 ≤ A_c * (c0 * J12 + C23 / (S_lo * (N1 : ℝ))) := by
    have h := hJd_p (k := 1) (p := 2) (by lia) hJ13 hC23
    rw [pow_one] at h
    exact mul_le_mul hA h (Jd_nonneg (by lia) σ 1 2) hAc
  have ht2 : fQ σ * jd n σ 2 2 ≤ (c0 * C23 + C33 / S_lo) * qh := by
    have hrew : fQ σ * jd n σ 2 2 = ((n : ℝ) ^ 2 * jd n σ 2 2) * (fQ σ / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne']
    rw [hrew]
    have h := hJd_q (k := 2) (p := 2) hC23 hC33
    exact mul_le_mul h hQ_div (div_nonneg (fQ_nonneg σ) (sq_nonneg _))
      (le_trans (mul_nonneg (sq_nonneg _) (Jd_nonneg (by lia) σ 2 2)) h)
  have ht3 : (fA σ) ^ 2 * jd n σ 2 4 ≤ A_c ^ 2 * (c0 * J24 + C34 / (S_lo * (N1 : ℝ) ^ 2)) :=
    mul_le_mul (by nlinarith only [hA, fA_nonneg σ, hAc]) (hJd_p (k := 2) (p := 4) (by lia) hJ25
      hC35)
      (Jd_nonneg (by lia) σ 2 4) (sq_nonneg _)
  have ht4 : 2 * fA σ * fQ σ * jd n σ 3 4 ≤ 2 * A_c * (c0 * C34 + C44 / S_lo) * qh / (N1 : ℝ) := by
    have hrew : 2 * fA σ * fQ σ * jd n σ 3 4 =
        2 * fA σ * ((n : ℝ) ^ 3 * jd n σ 3 4) * ((fQ σ / (n : ℝ) ^ 2) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [hrew]
    have h := hJd_q (k := 3) (p := 4) hC35 hC45
    have hnn := le_trans (mul_nonneg (pow_nonneg hn_pos.le 3) (Jd_nonneg (by lia) σ 3 4)) h
    have hA_mul := mul_le_mul (by linarith : 2 * fA σ ≤ 2 * A_c) h
      (mul_nonneg (pow_nonneg hn_pos.le 3) (Jd_nonneg (by lia) σ 3 4)) (by linarith)
    have hqn : (fQ σ / (n : ℝ) ^ 2) / (n : ℝ) ≤ qh / (N1 : ℝ) := div_le_div₀ hqh_nn hQ_div hN1_pos
      hnR
    have hprod := mul_le_mul hA_mul hqn (div_nonneg (div_nonneg (fQ_nonneg σ) (sq_nonneg _))
      hn_pos.le) (by positivity)
    linarith [mul_div_assoc (2 * A_c * (c0 * C34 + C44 / S_lo)) qh (N1 : ℝ)]
  have ht5 : (fQ σ) ^ 2 * jd n σ 4 4 ≤ (c0 * C44 + C55 / S_lo) * qh ^ 2 := by
    have hrew : (fQ σ) ^ 2 * jd n σ 4 4 = ((n : ℝ) ^ 4 * jd n σ 4 4) * (fQ σ / (n : ℝ) ^ 2) ^ 2 :=
      by
      field_simp [hn_pos.ne']
    rw [hrew]
    have h := hJd_q (k := 4) (p := 4) hC45 hC55
    have hnn := le_trans (mul_nonneg (pow_nonneg hn_pos.le 4) (Jd_nonneg (by lia) σ 4 4)) h
    have hq2 : (fQ σ / (n : ℝ) ^ 2) ^ 2 ≤ qh ^ 2 := by
      have := div_nonneg (fQ_nonneg σ) (sq_nonneg (n : ℝ))
      nlinarith only [hQ_div, this, hqh_nn]
    exact mul_le_mul h hq2 (sq_nonneg _) hnn
  -- Real-cut terms
  have hrr : fR σ / fr1 σ ≤ 1 - g_lo * Real.sin (fth σ) := by linarith
  have hrr_nn : 0 ≤ fR σ / fr1 σ := div_nonneg (fR_pos σ).le (fr1_pos σ).le
  have hpow : (fR σ / fr1 σ) ^ n ≤ Real.exp (-g_lo * S) := by
    have h1 := pow_le_pow_left₀ hrr_nn hrr n
    have h2 := one_sub_pow_le_exp (by linarith : g_lo * Real.sin (fth σ) ≤ 1) n
    have harg : -(n : ℝ) * (g_lo * Real.sin (fth σ)) = -g_lo * S := by dsimp only [S]; ring
    rw [harg] at h2; exact le_trans h1 h2
  have hreal1 : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤
      Real.exp (-g_lo * S_lo) * (2 * KA_c * S_lo + KB_c) := by
    have h2n : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
    have hlin : (2 * (n : ℝ) - 1) * fKA σ + fKB σ ≤ 2 * KA_c * S + KB_c := by
      have h1 : (2 * (n : ℝ) - 1) * fKA σ ≤ (2 * (n : ℝ)) * (KA_c * Real.sin (fth σ)) :=
        le_trans (mul_le_mul_of_nonneg_left hKA h2n)
          (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hKAc hsin.le))
      dsimp only [S]; linarith
    exact le_trans (mul_le_mul hpow hlin (add_nonneg (mul_nonneg h2n (fKA_nonneg σ)) (fKB_nonneg σ))
      (Real.exp_pos _).le) (exp_mul_lin_anti (by positivity) hS hexp_cond)
  have hreal1_c : (|((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) /
      Real.sin (fth σ)|) * ((fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ)) ≤
      c_can * (Real.exp (-g_lo * S_lo) * (2 * KA_c * S_lo + KB_c)) := by
    have hnn : 0 ≤ (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) :=
      mul_nonneg (pow_nonneg hrr_nn n) (add_nonneg (mul_nonneg (by linarith) (fKA_nonneg σ))
        (fKB_nonneg σ))
    exact mul_le_mul hc_can hreal1 hnn (le_trans (abs_nonneg _) hc_can)
  have hreal2 : ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) *
      (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ) ≤
      Real.exp (-g_lo * S_lo) * (KA_c + (3 / (2 * S_lo)) * KB_c) := by
    have hpow1 : (fR σ / fr1 σ) ^ (n + 1) ≤ Real.exp (-g_lo * S_lo) := by
      have hlt1 : fR σ / fr1 σ ≤ 1 := (div_le_one (fr1_pos σ)).mpr (fR_lt_fr1 σ).le
      have hp1 : (fR σ / fr1 σ) ^ (n + 1) ≤ (fR σ / fr1 σ) ^ n := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hrr_nn n) hlt1
      exact le_trans (le_trans hp1 hpow) (Real.exp_le_exp.mpr (by nlinarith only [hg_nn, hS]))
    have hfac : (fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ) / Real.sin (fth σ) ≤
        KA_c + (3 / (2 * S_lo)) * KB_c := by
      rw [add_div]
      have ha : fKA σ / Real.sin (fth σ) ≤ KA_c := (div_le_iff₀ hsin).mpr hKA
      have hb : (3 / (2 * ((n : ℝ) + 2))) * fKB σ / Real.sin (fth σ) ≤ (3 / (2 * S_lo)) * KB_c := by
        have h1 : 3 / (2 * ((n : ℝ) + 2)) / Real.sin (fth σ) ≤ 3 / (2 * S_lo) := by
          rw [div_div]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
            dsimp only [S] at hS
            nlinarith only [hS, hsin])
        have hrew : (3 / (2 * ((n : ℝ) + 2))) * fKB σ / Real.sin (fth σ) =
            (3 / (2 * ((n : ℝ) + 2)) / Real.sin (fth σ)) * fKB σ := by ring
        rw [hrew]
        exact mul_le_mul h1 hKB (fKB_nonneg σ) (by positivity)
      linarith
    have hrew : ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) * (fKA σ + (3 / (2 * ((n : ℝ) + 2))) *
      fKB σ) =
        (fR σ / fr1 σ) ^ (n + 1) * ((fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ) / Real.sin (fth σ))
          := by ring
    rw [hrew]
    exact mul_le_mul hpow1 hfac
      (div_nonneg (add_nonneg (fKA_nonneg σ) (mul_nonneg (by positivity) (fKB_nonneg σ))) hsin.le)
      (Real.exp_pos _).le
  linarith

/-- Reusable constant-box `eD` envelope (`σ < 0`, `M1..M2`, `n ≥ N1`). -/
theorem eD_le_cbox_neg {n N1 : ℕ}
    {σ A_c Q_c KA_c KB_c R_lo R_ub S_lb cot_ub c_lo c_hi J12 J23 J24 J33 J34 J44 J55 eRb eRpow : ℝ}
    (hN1 : 2 ≤ N1) (hn : N1 ≤ n) (hσ : σ < 0)
    (hA : fA σ ≤ A_c) (hQ : fQ σ ≤ Q_c) (hKA : fKA σ ≤ KA_c) (hKB : fKB σ ≤ KB_c)
    (hRlo : R_lo ≤ fR σ / fr1 σ) (hRub : fR σ / fr1 σ ≤ R_ub)
    (hSlb : S_lb ≤ Real.sin (fth σ)) (hSlb_pos : 0 < S_lb)
    (hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ cot_ub)
    (hcl : c_lo ≤ Real.cos (fth σ)) (hch : Real.cos (fth σ) ≤ c_hi)
    (hAc : 0 ≤ A_c) (hQc : 0 ≤ Q_c) (hcot_nn : 0 ≤ cot_ub)
    (hJ12 : jbeta n 1 2 ≤ J12) (hJ23 : jbeta n 2 3 ≤ J23)
    (hJ24 : jbeta n 2 4 ≤ J24) (hJ33 : jbeta n 3 3 ≤ J33) (hJ34 : jbeta n 3 4 ≤ J34)
    (hJ44 : jbeta n 4 4 ≤ J44) (hJ55 : jbeta n 5 5 ≤ J55)
    (heRb : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤ eRb)
    (heRpow : (fR σ / fr1 σ) ^ n ≤ eRpow) :
    let anr : ℝ := (2 * ((N1 : ℝ) + 1)) / (2 * (N1 : ℝ) - 1)
    let c0 : ℝ := anr + 3 * cot_ub / (2 * (N1 : ℝ) - 1)
    let c_can : ℝ := max |anr * R_ub - c_lo| |R_lo - c_hi| / S_lb
    eD n σ ≤
      (1 / 2 : ℝ) *
        (A_c * (c0 * J12 + cot_ub * J23) + Q_c * (c0 * J23 + cot_ub * J33) +
         A_c ^ 2 * (c0 * J24 + cot_ub * J34) + 2 * A_c * Q_c * (c0 * J34 + cot_ub * J44) +
         Q_c ^ 2 * (c0 * J44 + cot_ub * J55)) +
      c_can * eRb + (eRpow * R_ub / S_lb) * (KA_c + (3 / (2 * ((N1 : ℝ) + 2))) * KB_c) := by
  intro anr c0 c_can
  unfold eD; simp only [hσ, ↓reduceIte]
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_ge2 : (2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
  have hsin : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have hanr_le : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) ≤ anr := by
    dsimp only [anr]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hnR]
  have hanr_ge1 : 1 ≤ (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) := by
    rw [one_le_div (by linarith)]; linarith
  have hc0_le : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) +
      3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤ c0 := by
    dsimp only [c0]
    have hb : 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤
        3 * cot_ub / (2 * (N1 : ℝ) - 1) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hc0_nn : 0 ≤ c0 := le_trans (add_nonneg (by linarith) (div_nonneg (mul_nonneg (by norm_num)
    (abs_nonneg _)) (by linarith))) hc0_le
  have hJd_bd : ∀ {k p : ℕ} {J1 J2 : ℝ}, jbeta n k (p + 1) ≤ J1 → jbeta n (k + 1) (p + 1) ≤ J2 →
      jd n σ k p ≤ c0 * J1 + cot_ub * J2 := fun h1 h2 => by
    unfold jd
    exact add_le_add (mul_le_mul hc0_le h1 (jbeta_pos _ _ _).le hc0_nn)
      (mul_le_mul hcot h2 (jbeta_pos _ _ _).le hcot_nn)
  have h1 := mul_le_mul hA (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 2 ≤ 3)) hJ12) hJ23)
    (Jd_nonneg (by lia) σ 1 2) hAc
  have h2 := mul_le_mul hQ (hJd_bd hJ23 hJ33) (Jd_nonneg (by lia) σ 2 2) hQc
  have h3 := mul_le_mul (show (fA σ) ^ 2 ≤ A_c ^ 2 by nlinarith only [hA, fA_nonneg σ, hAc])
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ24)
      (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ34))
    (Jd_nonneg (by lia) σ 2 4) (sq_nonneg _)
  have h4 := mul_le_mul (mul_le_mul (by linarith : 2 * fA σ ≤ 2 * A_c) hQ (fQ_nonneg σ) (by
    linarith))
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ34)
      (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ44))
    (Jd_nonneg (by lia) σ 3 4) (by positivity)
  have h5 := mul_le_mul (show (fQ σ) ^ 2 ≤ Q_c ^ 2 by nlinarith only [hQ, fQ_nonneg σ, hQc])
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ44) hJ55)
    (Jd_nonneg (by lia) σ 4 4) (sq_nonneg _)
  have hrr_nn : 0 ≤ fR σ / fr1 σ := div_nonneg (fR_pos σ).le (fr1_pos σ).le
  have hccan_le : |((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)) /
      Real.sin (fth σ)| ≤ c_can := by
    rw [abs_div, abs_of_pos hsin]
    have hnum : |(2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ)| ≤
        max |anr * R_ub - c_lo| |R_lo - c_hi| := by
      have hub : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos (fth σ) ≤ anr *
        R_ub - c_lo := by
        have hm := mul_le_mul hanr_le hRub hrr_nn (by linarith)
        linarith
      have hlb : R_lo - c_hi ≤ (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - Real.cos
        (fth σ) := by
        have hm : fR σ / fr1 σ ≤ (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) :=
          le_mul_of_one_le_left hrr_nn hanr_ge1
        linarith
      rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_right _ _)) (le_trans (neg_abs_le _) hlb),
             le_trans hub (le_trans (le_abs_self _) (le_max_left _ _))⟩
    exact div_le_div₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hnum hSlb_pos hSlb
  have hrb_nn : 0 ≤ (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) :=
    mul_nonneg (pow_nonneg hrr_nn n) (add_nonneg (mul_nonneg (by linarith) (fKA_nonneg σ))
      (fKB_nonneg σ))
  have hr1 := mul_le_mul hccan_le heRb hrb_nn (div_nonneg (le_trans (abs_nonneg _) (le_max_left _
    _)) hSlb_pos.le)
  have hr2 : ((fR σ / fr1 σ) ^ (n + 1) / Real.sin (fth σ)) * (fKA σ + (3 / (2 * ((n : ℝ) + 2))) *
    fKB σ) ≤
      (eRpow * R_ub / S_lb) * (KA_c + (3 / (2 * ((N1 : ℝ) + 2))) * KB_c) := by
    have hp1 : (fR σ / fr1 σ) ^ (n + 1) ≤ eRpow * R_ub := by
      rw [pow_succ]; exact mul_le_mul heRpow hRub hrr_nn (le_trans (pow_nonneg hrr_nn n) heRpow)
    have hdiv := div_le_div₀ (mul_nonneg (le_trans (pow_nonneg hrr_nn n) heRpow) (le_trans hrr_nn
      hRub)) hp1 hSlb_pos hSlb
    have hfac : fKA σ + (3 / (2 * ((n : ℝ) + 2))) * fKB σ ≤ KA_c + (3 / (2 * ((N1 : ℝ) + 2))) * KB_c
      := by
      have hf1 : 3 / (2 * ((n : ℝ) + 2)) ≤ 3 / (2 * ((N1 : ℝ) + 2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have := mul_le_mul hf1 hKB (fKB_nonneg σ) (by positivity)
      linarith
    exact mul_le_mul hdiv hfac (add_nonneg (fKA_nonneg σ) (mul_nonneg (by positivity) (fKB_nonneg
      σ)))
      (div_nonneg (mul_nonneg (le_trans (pow_nonneg hrr_nn n) heRpow) (le_trans hrr_nn hRub))
        hSlb_pos.le)
  linarith

/-- Reusable constant-box `eD` envelope (`σ ≥ 0`, `M3..M4` & `Regime R`, `n ≥ N1`). -/
theorem eD_le_cbox_pos {n N1 : ℕ}
    {σ A_c Q_c S_lb cot_ub c_can J12 J23 J24 J33 J34 J44 J55 eRb : ℝ}
    (hN1 : 2 ≤ N1) (hn : N1 ≤ n) (hσ : 0 ≤ σ)
    (hA : fA σ ≤ A_c) (hQ : fQ σ ≤ Q_c)
    (hSlb : S_lb ≤ Real.sin (fth σ)) (hSlb_pos : 0 < S_lb)
    (hcot : |Real.cos (fth σ) / Real.sin (fth σ)| ≤ cot_ub)
    (hccan : max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth σ)))
        |Real.cos (fth σ)| ≤ c_can)
    (hAc : 0 ≤ A_c) (hQc : 0 ≤ Q_c) (hcot_nn : 0 ≤ cot_ub)
    (hJ12 : jbeta n 1 2 ≤ J12) (hJ23 : jbeta n 2 3 ≤ J23)
    (hJ24 : jbeta n 2 4 ≤ J24) (hJ33 : jbeta n 3 3 ≤ J33) (hJ34 : jbeta n 3 4 ≤ J34)
    (hJ44 : jbeta n 4 4 ≤ J44) (hJ55 : jbeta n 5 5 ≤ J55)
    (heRb : (fR σ / fr1 σ) ^ n * (fM0 σ / 2) ≤ eRb) :
    let anr : ℝ := (2 * ((N1 : ℝ) + 1)) / (2 * (N1 : ℝ) - 1)
    let c0 : ℝ := anr + 3 * cot_ub / (2 * (N1 : ℝ) - 1)
    eD n σ ≤
      (1 / 2 : ℝ) *
        (A_c * (c0 * J12 + cot_ub * J23) + Q_c * (c0 * J23 + cot_ub * J33) +
         A_c ^ 2 * (c0 * J24 + cot_ub * J34) + 2 * A_c * Q_c * (c0 * J34 + cot_ub * J44) +
         Q_c ^ 2 * (c0 * J44 + cot_ub * J55)) +
      (c_can / S_lb) * eRb := by
  intro anr c0
  unfold eD; simp only [show ¬(σ < 0) by linarith, ↓reduceIte]
  have hnR : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1_ge2 : (2 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hN1
  have hsin : 0 < Real.sin (fth σ) := sin_fth_pos σ
  have hanr_le : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) ≤ anr := by
    dsimp only [anr]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hnR]
  have hc0_le : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) +
      3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤ c0 := by
    dsimp only [c0]
    have hb : 3 * |Real.cos (fth σ) / Real.sin (fth σ)| / (2 * (n : ℝ) - 1) ≤
        3 * cot_ub / (2 * (N1 : ℝ) - 1) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have hc0_nn : 0 ≤ c0 := le_trans (add_nonneg (div_nonneg (by linarith) (by linarith))
    (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (by linarith))) hc0_le
  have hJd_bd : ∀ {k p : ℕ} {J1 J2 : ℝ}, jbeta n k (p + 1) ≤ J1 → jbeta n (k + 1) (p + 1) ≤ J2 →
      jd n σ k p ≤ c0 * J1 + cot_ub * J2 := fun h1 h2 => by
    unfold jd
    exact add_le_add (mul_le_mul hc0_le h1 (jbeta_pos _ _ _).le hc0_nn)
      (mul_le_mul hcot h2 (jbeta_pos _ _ _).le hcot_nn)
  have h1 := mul_le_mul hA (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 2 ≤ 3)) hJ12) hJ23)
    (Jd_nonneg (by lia) σ 1 2) hAc
  have h2 := mul_le_mul hQ (hJd_bd hJ23 hJ33) (Jd_nonneg (by lia) σ 2 2) hQc
  have h3 := mul_le_mul (show (fA σ) ^ 2 ≤ A_c ^ 2 by nlinarith only [hA, fA_nonneg σ, hAc])
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ24)
      (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ34))
    (Jd_nonneg (by lia) σ 2 4) (sq_nonneg _)
  have h4 := mul_le_mul (mul_le_mul (by linarith : 2 * fA σ ≤ 2 * A_c) hQ (fQ_nonneg σ) (by
    linarith))
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ34)
      (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ44))
    (Jd_nonneg (by lia) σ 3 4) (by positivity)
  have h5 := mul_le_mul (show (fQ σ) ^ 2 ≤ Q_c ^ 2 by nlinarith only [hQ, fQ_nonneg σ, hQc])
    (hJd_bd (le_trans (jbeta_anti_p (by lia) (by lia : 4 ≤ 5)) hJ44) hJ55)
    (Jd_nonneg (by lia) σ 4 4) (sq_nonneg _)
  have hccan_nn : 0 ≤ c_can := le_trans (le_trans (abs_nonneg _) (le_max_right _ _)) hccan
  have hdiv : max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth
    σ)))
      |Real.cos (fth σ)| / Real.sin (fth σ) ≤ c_can / S_lb :=
    div_le_div₀ hccan_nn hccan hSlb_pos hSlb
  have hrb_nn : 0 ≤ (fR σ / fr1 σ) ^ n * (fM0 σ / 2) :=
    mul_nonneg (pow_nonneg (div_nonneg (fR_pos σ).le (fr1_pos σ).le) n) (div_nonneg (fM0_nonneg σ)
      (by norm_num))
  have hr := mul_le_mul hdiv heRb hrb_nn (div_nonneg hccan_nn hSlb_pos.le)
  linarith

/-! ### 4. Two-Range One-Shot Closure (`eB² + eD² < 1`) & Main Theorem 1B (`n ≥ 60`) -/

private theorem jbeta_ge60_all_caps {n : ℕ} (hn : 60 ≤ n) :
    jbeta n 1 2 ≤ 24 / 1000 ∧ jbeta n 2 2 ≤ 1 / 1000 ∧ jbeta n 2 3 ≤ 1 / 1000 ∧
    jbeta n 2 4 ≤ 1 / 1000 ∧ jbeta n 3 3 ≤ 6 / 100000 ∧ jbeta n 3 4 ≤ 6 / 100000 ∧
    jbeta n 4 4 ≤ 4 / 1000000 ∧ jbeta n 5 5 ≤ 4 / 10000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_1_2 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_2 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_3 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_4 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_3_3 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_3_4 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_4_4 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 60) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_5_5 (by lia)]; norm_num

private theorem jbeta_le74_pow_caps {n : ℕ} (hn1 : 60 ≤ n) (hn2 : n ≤ 74) :
    (n : ℝ) ^ 2 * jbeta n 2 2 ≤ 361 / 100 ∧ (n : ℝ) ^ 2 * jbeta n 2 3 ≤ 345 / 100 ∧
    (n : ℝ) ^ 3 * jbeta n 3 3 ≤ 1215 / 100 ∧ (n : ℝ) ^ 3 * jbeta n 3 4 ≤ 1150 / 100 ∧
    (n : ℝ) ^ 4 * jbeta n 4 4 ≤ 5210 / 100 ∧ (n : ℝ) ^ 5 * jbeta n 5 5 ≤ 27200 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_2_2 (by lia)]; norm_num
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_2_3 (by lia)]; norm_num
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_3_3 (by lia)]; norm_num
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_3_4 (by lia)]; norm_num
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_4_4 (by lia)]; norm_num
  · refine le_trans (pow_mul_Jbeta_mono_n (N2 := 74) (by lia) hn2 (by lia) (by lia)) ?_
    rw [jbeta_5_5 (by lia)]; norm_num

private theorem jbeta_ge75_caps {n : ℕ} (hn : 75 ≤ n) :
    jbeta n 1 2 ≤ 20 / 1000 ∧ jbeta n 2 4 ≤ 7 / 10000 := by
  refine ⟨?_, ?_⟩
  · refine le_trans (jbeta_anti_n (N1 := 75) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_1_2 (by lia)]; norm_num
  · refine le_trans (jbeta_anti_n (N1 := 75) (by lia) hn (by lia) (by lia)) ?_
    rw [jbeta_2_4 (by lia)]; norm_num

private theorem exp_interlacing_caps :
    Real.exp (-(535 / 1000 : ℝ) * (3846 / 1000)) ≤ 128 / 1000 ∧
    Real.exp (-(535 / 1000 : ℝ) * (3854 / 1000)) ≤ 1275 / 10000 ∧
    Real.exp (-(535 / 1000 : ℝ) * (48 / 10)) ≤ 80 / 1000 ∧
    Real.exp (-(500 / 1000 : ℝ) * (519 / 100)) ≤ 78 / 1000 ∧
    Real.exp (-(132 / 100 : ℝ) * (9 / 10)) ≤ 31 / 100 ∧
    Real.exp (-7 : ℝ) ≤ 1 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -(535 / 1000 : ℝ) * (3846 / 1000) = -((535 / 1000 : ℝ) * (3846 / 1000)) by ring]
    refine le_trans (exp_neg_le_of_sum (by norm_num) (m := 10) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [show -(535 / 1000 : ℝ) * (3854 / 1000) = -((535 / 1000 : ℝ) * (3854 / 1000)) by ring]
    refine le_trans (exp_neg_le_of_sum (by norm_num) (m := 10) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [show -(535 / 1000 : ℝ) * (48 / 10) = -((535 / 1000 : ℝ) * (48 / 10)) by ring]
    refine le_trans (exp_neg_le_of_sum (by norm_num) (m := 10) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [show -(500 / 1000 : ℝ) * (519 / 100) = -((500 / 1000 : ℝ) * (519 / 100)) by ring]
    refine le_trans (exp_neg_le_of_sum (by norm_num) (m := 10) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [show -(132 / 100 : ℝ) * (9 / 10) = -((132 / 100 : ℝ) * (9 / 10)) by ring]
    refine le_trans (exp_neg_le_of_sum (by norm_num) (m := 8) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine le_trans (exp_neg_le_of_sum (by norm_num : (0 : ℝ) ≤ 7) (m := 6) (by lia)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem sq_add_sq_lt_one_of_le {a b A B : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ A) (hb : b ≤ B) (hsq : A ^ 2 + B ^ 2 < 1) :
    a ^ 2 + b ^ 2 < 1 := by
  have h1 : a ^ 2 ≤ A ^ 2 := by nlinarith only [ha0, ha]
  have h2 : b ^ 2 ≤ B ^ 2 := by nlinarith only [hb0, hb]
  linarith

/-- Constant-box closure `(eB n σ)² + (eD n σ)² < 1` on `[-3/2, 2]` for ALL `n ≥ 60`. -/
private theorem eB_sq_add_eD_sq_lt_one_cboxes {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (h1 : -(3 / 2 : ℝ) ≤ σ) (h2 : σ ≤ 2) :
    (eB n σ) ^ 2 + (eD n σ) ^ 2 < 1 := by
  rcases jbeta_ge60_all_caps hn with ⟨hJ12, hJ22, hJ23, hJ24, hJ33, hJ34, hJ44, hJ55⟩
  have hexp7 := exp_interlacing_caps.2.2.2.2.2
  have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_cap : ∀ (r : ℝ), r ≤ 878 / 1000 → 0 ≤ r → r ^ n ≤ Real.exp (-(1 - r) * (n : ℝ)) := fun r
    hr _ => by
    have h := one_sub_pow_le_exp (x := 1 - r) (by linarith) n
    have heq1 : (1 - (1 - r)) = r := by ring
    have heq2 : -(n : ℝ) * (1 - r) = -(1 - r) * (n : ℝ) := by ring
    rwa [heq1, heq2] at h
  have hrr_nn : 0 ≤ fR σ / fr1 σ := div_nonneg (fR_pos σ).le (fr1_pos σ).le
  have h2n_nn : 0 ≤ 2 * (n : ℝ) - 1 := by linarith
  by_cases hM1 : σ ≤ -(1 / 2 : ℝ)
  · rcases boxM1_bounds h1 hM1 with ⟨hA, hQ, hKA, hKB, hrl, hrh, hsl, hcot, hcl, hch⟩
    have hσ0 : σ < 0 := by linarith
    have hrpow : (fR σ / fr1 σ) ^ n ≤ 1 / 100 := by
      have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n) (hpow_cap (868 / 1000) (by norm_num) (by
        norm_num))
      exact le_trans hp (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp7)
    have hrb_lin : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤ 26 / 100 := by
      have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n) (hpow_cap (868 / 1000) (by norm_num) (by
        norm_num))
      have hlin : (2 * (n : ℝ) - 1) * fKA σ + fKB σ ≤ (42 / 100 : ℝ) * (n : ℝ) + 31 / 100 := by
        nlinarith only [hKA, hKB, h2n_nn, fKA_nonneg σ]
      have h3 := mul_le_mul hp hlin (add_nonneg (mul_nonneg h2n_nn (fKA_nonneg σ)) (fKB_nonneg σ))
        (Real.exp_pos _).le
      have h4 := exp_mul_lin_anti (g := 1 - 868 / 1000) (a := 42 / 100) (b := 31 / 100) (S0 := 60)
        (by norm_num) hnR (by norm_num)
      have h5 : Real.exp (-(1 - 868 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr (by
        norm_num)) hexp7
      have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (42 / 100 : ℝ) * 60 + 31 /
        100)
      linarith
    have heb : eB n σ ≤ 32 / 100 := by
      have h := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
        hJ34 hJ44
        (Rb := (2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100)
        (by simp only [hσ0, ↓reduceIte]; nlinarith only [hKA, hKB, hnR])
      have hrb2 : (868 / 1000 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100) ≤ 26 / 100
        := by
        have hp := hpow_cap (868 / 1000) (by norm_num) (by norm_num)
        have h3 := mul_le_mul hp (by linarith : (2 * (n : ℝ) - 1) * (21 / 100 : ℝ) + 31 / 100 ≤ (42
          / 100 : ℝ) * (n : ℝ) + 31 / 100)
          (by linarith) (Real.exp_pos _).le
        have h4 := exp_mul_lin_anti (g := 1 - 868 / 1000) (a := 42 / 100) (b := 31 / 100) (S0 := 60)
          (by norm_num) hnR (by norm_num)
        have h5 : Real.exp (-(1 - 868 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr
          (by norm_num)) hexp7
        have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (42 / 100 : ℝ) * 60 + 31 /
          100)
        linarith
      norm_num at h hrb2 ⊢; linarith
    have hed : eD n σ ≤ 45 / 100 := by
      have h := eD_le_cbox_neg (N1 := 60) (by lia) hn hσ0 hA hQ hKA hKB hrl hrh hsl (by norm_num)
        hcot hcl hch
        (by norm_num) (by norm_num) (by norm_num) hJ12 hJ23 hJ24 hJ33 hJ34 hJ44 hJ55 hrb_lin hrpow
      norm_num at h ⊢; linarith
    exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb hed (by norm_num)
  · by_cases hM2 : σ < 0
    · rcases boxM2_bounds (le_of_not_ge hM1) hM2.le with ⟨hA, hQ, hKA, hKB, hrl, hrh, hsl, hcot,
      hcl, hch⟩
      have hrpow : (fR σ / fr1 σ) ^ n ≤ 1 / 100 := by
        have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n) (hpow_cap (702 / 1000) (by norm_num) (by
          norm_num))
        exact le_trans hp (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp7)
      have hrb_lin : (fR σ / fr1 σ) ^ n * ((2 * (n : ℝ) - 1) * fKA σ + fKB σ) ≤ 37 / 100 := by
        have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n) (hpow_cap (702 / 1000) (by norm_num) (by
          norm_num))
        have hlin : (2 * (n : ℝ) - 1) * fKA σ + fKB σ ≤ (60 / 100 : ℝ) * (n : ℝ) + 31 / 100 := by
          nlinarith only [hKA, hKB, h2n_nn, fKA_nonneg σ]
        have h3 := mul_le_mul hp hlin (add_nonneg (mul_nonneg h2n_nn (fKA_nonneg σ)) (fKB_nonneg σ))
          (Real.exp_pos _).le
        have h4 := exp_mul_lin_anti (g := 1 - 702 / 1000) (a := 60 / 100) (b := 31 / 100) (S0 := 60)
          (by norm_num) hnR (by norm_num)
        have h5 : Real.exp (-(1 - 702 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr
          (by norm_num)) hexp7
        have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (60 / 100 : ℝ) * 60 + 31 /
          100)
        linarith
      have heb : eB n σ ≤ 45 / 100 := by
        have h := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
          hJ34 hJ44
          (Rb := (2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100)
          (by simp only [hM2, ↓reduceIte]; nlinarith only [hKA, hKB, hnR])
        have hrb2 : (702 / 1000 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100) ≤ 37 /
          100 := by
          have hp := hpow_cap (702 / 1000) (by norm_num) (by norm_num)
          have h3 := mul_le_mul hp (by linarith : (2 * (n : ℝ) - 1) * (30 / 100 : ℝ) + 31 / 100 ≤
            (60 / 100 : ℝ) * (n : ℝ) + 31 / 100)
            (by linarith) (Real.exp_pos _).le
          have h4 := exp_mul_lin_anti (g := 1 - 702 / 1000) (a := 60 / 100) (b := 31 / 100) (S0 :=
            60) (by norm_num) hnR (by norm_num)
          have h5 : Real.exp (-(1 - 702 / 1000 : ℝ) * 60) ≤ 1 / 100 := le_trans (Real.exp_le_exp.mpr
            (by norm_num)) hexp7
          have h6 := mul_le_mul_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ (60 / 100 : ℝ) * 60 + 31
            / 100)
          linarith
        norm_num at h hrb2 ⊢; linarith
      have hed : eD n σ ≤ 35 / 100 := by
        have h := eD_le_cbox_neg (N1 := 60) (by lia) hn hM2 hA hQ hKA hKB hrl hrh hsl (by norm_num)
          hcot hcl hch
          (by norm_num) (by norm_num) (by norm_num) hJ12 hJ23 hJ24 hJ33 hJ34 hJ44 hJ55 hrb_lin hrpow
        norm_num at h ⊢; linarith
      exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb hed (by
        norm_num)
    · have hσ0 : 0 ≤ σ := le_of_not_gt hM2
      have hanr : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) ≤ 122 / 119 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      by_cases hM3 : σ ≤ 1
      · rcases boxM3_bounds hσ0 hM3 with ⟨hA, hQ, hM0, _, hrh, hsl, hcot, hcl, hch⟩
        have hrb : (fR σ / fr1 σ) ^ n * (fM0 σ / 2) ≤ 2 / 100 := by
          have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n)
            (le_trans (hpow_cap (750 / 1000) (by norm_num) (by norm_num)) (le_trans
              (Real.exp_le_exp.mpr (by linarith)) hexp7))
          have hm := mul_le_mul hp hM0 (div_nonneg (fM0_nonneg σ) (by norm_num)) (by norm_num)
          norm_num at hm ⊢; linarith
        have heb : eB n σ ≤ 10 / 100 := by
          have h := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
            hJ34 hJ44
            (Rb := 185 / 100) (by simp only [hM2, ↓reduceIte]; exact hM0)
          have hp := le_trans (hpow_cap (750 / 1000) (by norm_num) (by norm_num)) (le_trans
            (Real.exp_le_exp.mpr (by linarith)) hexp7)
          norm_num at h hp ⊢; linarith
        have hccan : max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos
          (fth σ)))
            |Real.cos (fth σ)| ≤ 122 / 119 * (750 / 1000) + 40 / 100 := by
          apply max_le
          · have hm := mul_le_mul hanr hrh hrr_nn (by norm_num)
            have hmin : -(40 / 100 : ℝ) ≤ min 0 (Real.cos (fth σ)) := le_min (by norm_num) hcl
            linarith
          · have : |Real.cos (fth σ)| ≤ 40 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
            norm_num at this ⊢; linarith
        have hed : eD n σ ≤ 15 / 100 := by
          have h := eD_le_cbox_pos (N1 := 60) (by lia) hn hσ0 hA hQ hsl (by norm_num) hcot hccan
            (by norm_num) (by norm_num) (by norm_num) hJ12 hJ23 hJ24 hJ33 hJ34 hJ44 hJ55 hrb
          norm_num at h ⊢; linarith
        exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb hed (by
          norm_num)
      · rcases boxM4_bounds (le_of_not_ge hM3) h2 with ⟨hA, hQ, hM0, _, hrh, hsl, hcot, hcl, hch⟩
        have hrb : (fR σ / fr1 σ) ^ n * (fM0 σ / 2) ≤ 1 / 100 := by
          have hp := le_trans (pow_le_pow_left₀ hrr_nn hrh n)
            (le_trans (hpow_cap (878 / 1000) le_rfl (by norm_num)) (le_trans (Real.exp_le_exp.mpr
              (by linarith)) hexp7))
          have hm := mul_le_mul hp hM0 (div_nonneg (fM0_nonneg σ) (by norm_num)) (by norm_num)
          norm_num at hm ⊢; linarith
        have heb : eB n σ ≤ 10 / 100 := by
          have h := eB_le_cbox (by lia : 1 ≤ n) hA hQ hrh (by norm_num) (by norm_num) hJ12 hJ22 hJ24
            hJ34 hJ44
            (Rb := 70 / 100) (by simp only [hM2, ↓reduceIte]; exact hM0)
          have hp := le_trans (hpow_cap (878 / 1000) le_rfl (by norm_num)) (le_trans
            (Real.exp_le_exp.mpr (by linarith)) hexp7)
          norm_num at h hp ⊢; linarith
        have hccan : max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos
          (fth σ)))
            |Real.cos (fth σ)| ≤ 122 / 119 * (878 / 1000) + 44 / 100 := by
          apply max_le
          · have hm := mul_le_mul hanr hrh hrr_nn (by norm_num)
            have hmin : -(44 / 100 : ℝ) ≤ min 0 (Real.cos (fth σ)) := le_min (by norm_num) hcl
            linarith
          · have : |Real.cos (fth σ)| ≤ 44 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
            norm_num at this ⊢; linarith
        have hed : eD n σ ≤ 15 / 100 := by
          have h := eD_le_cbox_pos (N1 := 60) (by lia) hn hσ0 hA hQ hsl (by norm_num) hcot hccan
            (by norm_num) (by norm_num) (by norm_num) hJ12 hJ23 hJ24 hJ33 hJ34 hJ44 hJ55 hrb
          norm_num at h ⊢; linarith
        exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb hed (by
          norm_num)

/-- Regime R closure `(eB n σ)² + (eD n σ)² < 1` on `σ ≥ 2` with `fPhi n σ ≤ (deg132 n - 3/10) π`
(`n ≥ 60`). -/
private theorem eB_sq_add_eD_sq_lt_one_regimeR {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (hσ2 : 2 ≤ σ) (hhi : fPhi n σ ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi) :
    (eB n σ) ^ 2 + (eD n σ) ^ 2 < 1 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  rcases jbeta_ge60_all_caps hn with ⟨hJ12, hJ22, hJ23, hJ24, hJ33, hJ34, hJ44, hJ55⟩
  have hexpR := exp_interlacing_caps.2.2.2.2.1
  rcases regimeR_bounds hσ2 with ⟨hA, hQ, hM0, hgap, hsl, hcot, hcos⟩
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
    · have h1 := mul_le_mul_of_nonneg_left (sin_ge_98 hdel_pos.le hsmall) (by positivity : (0 : ℝ) ≤
      (n : ℝ))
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
          linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [(fth_mem_Ioo σ).1, Real.pi_pos], hle⟩]
        linarith
      have hsin32 : (3 / 10 : ℝ) ≤ Real.sin (2 * Real.pi / 3 - fth σ) := by
        have h1 := sin_ge_98 (by norm_num : (0 : ℝ) ≤ 32 / 100) le_rfl
        have hmono := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hdel_pos, Real.pi_pos], hdel_lt_pi2⟩ (le_of_not_ge hsmall)
        linarith
      have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hnR, hsin32]
  have hrr_pos : 0 < fR σ / fr1 σ := div_pos (fR_pos σ) (fr1_pos σ)
  have hrr_pow : (fR σ / fr1 σ) ^ n ≤ 31 / 100 := by
    have hrr : fR σ / fr1 σ ≤ 1 - (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ) := by
      linarith
    have h1 := pow_le_pow_left₀ hrr_pos.le hrr n
    have h2 := one_sub_pow_le_exp (by linarith : (132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth
      σ) ≤ 1) n
    have h3 : -(n : ℝ) * ((132 / 100 : ℝ) * Real.sin (2 * Real.pi / 3 - fth σ)) ≤ -(132 / 100 : ℝ) *
      (9 / 10) := by
      nlinarith only [hSd]
    exact le_trans (le_trans h1 h2) (le_trans (Real.exp_le_exp.mpr h3) hexpR)
  have hrb : (fR σ / fr1 σ) ^ n * (fM0 σ / 2) ≤ (31 / 100 : ℝ) * (58 / 100) :=
    mul_le_mul hrr_pow hM0 (div_nonneg (fM0_nonneg σ) (by norm_num)) (by norm_num)
  have heb : eB n σ ≤ 25 / 100 := by
    unfold eB; simp only [show ¬(σ < 0) by linarith, ↓reduceIte]
    have h1 := mul_le_mul hA hJ12 (jbeta_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 315 / 100)
    have h2 := mul_le_mul hQ hJ22 (jbeta_pos _ _ _).le (by norm_num : (0 : ℝ) ≤ 920 / 100)
    have h3 := mul_le_mul (show (fA σ) ^ 2 ≤ (315 / 100 : ℝ) ^ 2 by
        nlinarith only [hA, fA_nonneg σ])
      hJ24 (jbeta_pos _ _ _).le (by norm_num)
    have h4 := mul_le_mul (mul_le_mul (by linarith : 2 * fA σ ≤ 2 * (315 / 100 : ℝ)) hQ (fQ_nonneg
      σ) (by norm_num))
      hJ34 (jbeta_pos _ _ _).le (by norm_num)
    have h5 := mul_le_mul (show (fQ σ) ^ 2 ≤ (920 / 100 : ℝ) ^ 2 by
        nlinarith only [hQ, fQ_nonneg σ])
      hJ44 (jbeta_pos _ _ _).le (by norm_num)
    norm_num at h1 h2 h3 h4 h5 hrb ⊢; linarith
  have hccan : max ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) * (fR σ / fr1 σ) - min 0 (Real.cos (fth
    σ)))
      |Real.cos (fth σ)| ≤ 122 / 119 + 1 / 2 := by
    have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hanr : (2 * (n : ℝ) + 2) / (2 * (n : ℝ) - 1) ≤ 122 / 119 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hrr1 : fR σ / fr1 σ ≤ 1 := (div_le_one (fr1_pos σ)).mpr (fR_lt_fr1 σ).le
    apply max_le
    · have hm := mul_le_mul hanr hrr1 hrr_pos.le (by norm_num)
      have hmin : -(1 / 2 : ℝ) ≤ min 0 (Real.cos (fth σ)) := le_min (by norm_num) (abs_le.mp hcos).1
      linarith
    · norm_num at hcos ⊢; linarith
  have hed : eD n σ ≤ 40 / 100 := by
    have h := eD_le_cbox_pos (N1 := 60) (by lia) hn (by linarith) hA hQ hsl (by norm_num) hcot hccan
      (by norm_num) (by norm_num) (by norm_num) hJ12 hJ23 hJ24 hJ33 hJ34 hJ44 hJ55 hrb
    norm_num at h ⊢; linarith
  exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb hed (by norm_num)

/-- Regime ML & Regime Lb closure `(eB n σ)² + (eD n σ)² < 1` for ALL `n ≥ 60` via `C_KP`. -/
private theorem eB_sq_add_eD_sq_lt_one_ML_Lb {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (hcase : (-3 ≤ σ ∧ σ ≤ -(3 / 2 : ℝ)) ∨ (σ ≤ -3 ∧ (48 / 10 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ))) :
    (eB n σ) ^ 2 + (eD n σ) ^ 2 < 1 := by
  rcases jbeta_ge60_all_caps hn with ⟨hJ12, _, _, hJ24, _, _, _, _⟩
  rcases exp_interlacing_caps with ⟨_, _, hexpLb, hexpML, _, _⟩
  have hC22 := pow_mul_Jbeta_le_C2 (n := n) (p := 2) (by lia) le_rfl
  have hC23 := pow_mul_Jbeta_le_C2 (n := n) (p := 3) (by lia) (by lia)
  have hC33 := pow_mul_Jbeta_le_C3 (n := n) (p := 3) (by lia) le_rfl
  have hC34 := pow_mul_Jbeta_le_C3 (n := n) (p := 4) (by lia) (by lia)
  have hC44 := pow_mul_Jbeta_le_C4 (n := n) (p := 4) (by lia) le_rfl
  have hC55 := pow_mul_Jbeta_le_C5 (n := n) (p := 5) (by lia) le_rfl
  have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases hcase with ⟨hML1, hML2⟩ | ⟨hL, hS⟩
  · rcases regimeML_bounds hML1 hML2 with ⟨hA, hQ, hKA, hKB, hgl, hgh, hslo, hshi⟩
    have hS : (519 / 100 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ) := by nlinarith only [hnR, hslo]
    have hc_can := c_cancel_L_bound (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) <
      519 / 100) hS
      hgl hgh hshi (lo_lb := 0) (c_can := 605 / 1000)
      (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sin_fth_pos σ).le)) (by norm_num) (by
        norm_num)
    have heb := eB_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 519 /
      100) hS
      hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hJ12 hJ24 hC22 hC34 hC44 (by norm_num)
    have hed := eD_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 519 /
      100) hS
      hA hQ hKA hKB hgl hc_can (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      hJ12 hJ24 hC23 hC33 hC34 hC44 hC55 (by norm_num)
    have heb' : eB n σ ≤ 48 / 100 := by
      have hm := mul_le_mul_of_nonneg_right hexpML (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (519 / 100) + 31 / 100)
      norm_num at heb hm ⊢; linarith
    have hed' : eD n σ ≤ 58 / 100 := by
      have hm1 := mul_le_mul_of_nonneg_right hexpML (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (519 / 100) + 31 / 100)
      have hm2 := mul_le_mul_of_nonneg_right hexpML (by norm_num : (0 : ℝ) ≤ (35 / 100 : ℝ) + 3 / (2
        * (519 / 100)) * (31 / 100))
      dsimp only at hed; norm_num at hed hm1 hm2 ⊢; linarith
    exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb' hed' (by
      norm_num)
  · rcases regimeL_bounds hL with ⟨hA, hQ, hKA, hKB, hgl, hgh, _, hshi⟩
    have hc_can := c_cancel_L_bound (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 48
      / 10) hS
      hgl hgh hshi (lo_lb := 0) (c_can := 605 / 1000)
      (div_nonneg (by norm_num) (mul_nonneg (by linarith) (sin_fth_pos σ).le)) (by norm_num) (by
        norm_num)
    have heb := eB_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 48 /
      10) hS
      hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hJ12 hJ24 hC22 hC34 hC44 (by norm_num)
    have hed := eD_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 48 /
      10) hS
      hA hQ hKA hKB hgl hc_can (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      hJ12 hJ24 hC23 hC33 hC34 hC44 hC55 (by norm_num)
    have heb' : eB n σ ≤ 47 / 100 := by
      have hm := mul_le_mul_of_nonneg_right hexpLb (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) * (48
        / 10) + 31 / 100)
      norm_num at heb hm ⊢; linarith
    have hed' : eD n σ ≤ 58 / 100 := by
      have hm1 := mul_le_mul_of_nonneg_right hexpLb (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (48 / 10) + 31 / 100)
      have hm2 := mul_le_mul_of_nonneg_right hexpLb (by norm_num : (0 : ℝ) ≤ (35 / 100 : ℝ) + 3 / (2
        * (48 / 10)) * (31 / 100))
      dsimp only at hed; norm_num at hed hm1 hm2 ⊢; linarith
    exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb' hed' (by
      norm_num)

/-- Regime La two-range closure (`[60, 74]` & `[75, ∞)`) for `σ ≤ -3`, `S ≤ 48/10`. -/
private theorem eB_sq_add_eD_sq_lt_one_La {n : ℕ} (hn : 60 ≤ n) {σ : ℝ}
    (hL : σ ≤ -3) (hShi : (n : ℝ) * Real.sin (fth σ) ≤ 48 / 10)
    (hSlo1 : n ≤ 74 → (3846 / 1000 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ))
    (hSlo2 : 75 ≤ n → (3854 / 1000 : ℝ) ≤ (n : ℝ) * Real.sin (fth σ)) :
    (eB n σ) ^ 2 + (eD n σ) ^ 2 < 1 := by
  rcases regimeL_bounds hL with ⟨hA, hQ, hKA, hKB, hgl, hgh, _, hshi⟩
  rcases exp_interlacing_caps with ⟨hexp1, hexp2, _, _, _, _⟩
  have hlo_lb_common : 3 * (1 - (605 / 1000 : ℝ) * (92 / 1000)) / (2 * (48 / 10)) ≤
      3 * (1 - (605 / 1000 : ℝ) * (92 / 1000)) / ((2 * (n : ℝ) - 1) * Real.sin (fth σ)) := by
    have hnR : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden_pos : 0 < (2 * (n : ℝ) - 1) * Real.sin (fth σ) := mul_pos (by linarith) (sin_fth_pos
      σ)
    have hden_le : (2 * (n : ℝ) - 1) * Real.sin (fth σ) ≤ 2 * (48 / 10) := by
      have h1 : (2 * (n : ℝ) - 1) * Real.sin (fth σ) ≤ 2 * ((n : ℝ) * Real.sin (fth σ)) := by
        nlinarith only [sin_fth_pos σ]
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  by_cases hn74 : n ≤ 74
  · have hS := hSlo1 hn74
    rcases jbeta_ge60_all_caps hn with ⟨hJ12, _, _, hJ24, _, _, _, _⟩
    rcases jbeta_le74_pow_caps hn hn74 with ⟨hC22, hC23, hC33, hC34, hC44, hC55⟩
    have hc_can := c_cancel_L_bound (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) <
      3846 / 1000) hS
      hgl hgh hshi hlo_lb_common (c_can := 31 / 100) (by norm_num) (by norm_num)
    have heb := eB_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 3846
      / 1000) hS
      hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hJ12 hJ24 hC22 hC34 hC44 (by norm_num)
    have hed := eD_le_antitone_L (N1 := 60) (by lia) hn (by linarith) (by norm_num : (0 : ℝ) < 3846
      / 1000) hS
      hA hQ hKA hKB hgl hc_can (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      hJ12 hJ24 hC23 hC33 hC34 hC44 hC55 (by norm_num)
    have heb' : eB n σ ≤ 627 / 1000 := by
      have hm := mul_le_mul_of_nonneg_right hexp1 (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (3846 / 1000) + 31 / 100)
      norm_num at heb hm ⊢; linarith
    have hed' : eD n σ ≤ 770 / 1000 := by
      have hm1 := mul_le_mul_of_nonneg_right hexp1 (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (3846 / 1000) + 31 / 100)
      have hm2 := mul_le_mul_of_nonneg_right hexp1 (by norm_num : (0 : ℝ) ≤ (35 / 100 : ℝ) + 3 / (2
        * (3846 / 1000)) * (31 / 100))
      dsimp only at hed; norm_num at hed hm1 hm2 ⊢; linarith
    exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb' hed' (by
      norm_num)
  · have hn75 : 75 ≤ n := by lia
    have hS := hSlo2 hn75
    rcases jbeta_ge75_caps hn75 with ⟨hJ12, hJ24⟩
    have hC22 := pow_mul_Jbeta_le_C2 (n := n) (p := 2) (by lia) le_rfl
    have hC23 := pow_mul_Jbeta_le_C2 (n := n) (p := 3) (by lia) (by lia)
    have hC33 := pow_mul_Jbeta_le_C3 (n := n) (p := 3) (by lia) le_rfl
    have hC34 := pow_mul_Jbeta_le_C3 (n := n) (p := 4) (by lia) (by lia)
    have hC44 := pow_mul_Jbeta_le_C4 (n := n) (p := 4) (by lia) le_rfl
    have hC55 := pow_mul_Jbeta_le_C5 (n := n) (p := 5) (by lia) le_rfl
    have hc_can := c_cancel_L_bound (N1 := 75) (by lia) hn75 (by linarith) (by norm_num : (0 : ℝ) <
      3854 / 1000) hS
      hgl hgh hshi hlo_lb_common (c_can := 31 / 100) (by norm_num) (by norm_num)
    have heb := eB_le_antitone_L (N1 := 75) (by lia) hn75 (by linarith) (by norm_num : (0 : ℝ) <
      3854 / 1000) hS
      hA hQ hKA hKB hgl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hJ12 hJ24 hC22 hC34 hC44 (by norm_num)
    have hed := eD_le_antitone_L (N1 := 75) (by lia) hn75 (by linarith) (by norm_num : (0 : ℝ) <
      3854 / 1000) hS
      hA hQ hKA hKB hgl hc_can (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      hJ12 hJ24 hC23 hC33 hC34 hC44 hC55 (by norm_num)
    have heb' : eB n σ ≤ 616 / 1000 := by
      have hm := mul_le_mul_of_nonneg_right hexp2 (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (3854 / 1000) + 31 / 100)
      norm_num at heb hm ⊢; linarith
    have hed' : eD n σ ≤ 762 / 1000 := by
      have hm1 := mul_le_mul_of_nonneg_right hexp2 (by norm_num : (0 : ℝ) ≤ 2 * (35 / 100 : ℝ) *
        (3854 / 1000) + 31 / 100)
      have hm2 := mul_le_mul_of_nonneg_right hexp2 (by norm_num : (0 : ℝ) ≤ (35 / 100 : ℝ) + 3 / (2
        * (3854 / 1000)) * (31 / 100))
      dsimp only at hed; norm_num at hed hm1 hm2 ⊢; linarith
    exact sq_add_sq_lt_one_of_le (eB_nonneg (by lia) σ) (eD_nonneg (by lia) σ) heb' hed' (by
      norm_num)

/-- **Main Theorem 1B for `n ≥ 60` (`Π = {132}`):**
    Strict consecutive interlacing `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` for ALL `n ≥ 60`. -/
theorem b132_strictInterlaces_of_ge_60 {n : ℕ} (hn : 60 ≤ n) :
    StrictInterlaces (b132 n) (b132 (n + 1)) := by
  have htrap := b132_roots_phase_trap_of_ge_60 hn
  have hdeg_n : (b132 n).natDegree = deg132 n := b132_natDegree n
  have hdeg_n1 : (b132 (n + 1)).natDegree = deg132 (n + 1) := b132_natDegree (n + 1)
  refine (strictInterlaces_and_simpleNeg_of_root_signs htrap.1 (b132_leadingCoeff_pos (n + 1)) ?_ ?_
    ?_).2
  · rw [b132_eval_zero (n + 1) (by lia)]; positivity
  · rw [hdeg_n, hdeg_n1]; unfold deg132; lia
  · intro rf hrf_mono hrf_eval i
    rcases htrap.2 rf hrf_mono hrf_eval i with ⟨σ, hσ, hphase, hhi⟩
    rw [hσ]
    have hBr : (b132 n).eval (-fu σ) = 0 := by rw [← hσ]; exact hrf_eval i
    have hhi_d : fPhi n σ ≤ ((deg132 n : ℝ) - 3 / 10) * Real.pi := by
      rw [hdeg_n] at hhi; exact hhi.le
    set j : ℕ := (b132 n).natDegree - i.val
    have hj1 : 1 ≤ j := by have := i.isLt; dsimp only [j]; lia
    -- Full phase bracket `(j - 1) π < fPhi n σ < j π` (combining interior trap + Vieta `0 < fPhi n
    -- σ`)
    have hPhi_Ioo : ((j - 1 : ℕ) : ℝ) * Real.pi < fPhi n σ ∧ fPhi n σ < (j : ℝ) * Real.pi := by
      by_cases hlast : i.val + 1 = (b132 n).natDegree
      · simp only [hlast, ↓reduceIte] at hphase
        have hj_eq : j = 1 := by dsimp only [j]; lia
        rw [hj_eq]; simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
        exact ⟨b132_root_fPhi_pos_of_ge_60 hn hrf_mono hrf_eval i hσ, hphase⟩
      · simp only [hlast, ↓reduceIte] at hphase
        exact hphase
    -- Strict sign `(-1)^(j - 1) * sin (fPhi n σ) > 0`
    have hsin_sign : 0 < (-1 : ℝ) ^ (j - 1) * Real.sin (fPhi n σ) := by
      have hsub : (j : ℝ) * Real.pi - ((j - 1 : ℕ) : ℝ) * Real.pi = Real.pi := by
        rw [Nat.cast_sub hj1]; push_cast; ring
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := fPhi n σ - ((j - 1 : ℕ) : ℝ) * Real.pi)
        (by linarith [hPhi_Ioo.1]) (by linarith [hPhi_Ioo.2, hsub])
      have hsin_eq : Real.sin (fPhi n σ - ((j - 1 : ℕ) : ℝ) * Real.pi) =
          (-1 : ℝ) ^ (j - 1) * Real.sin (fPhi n σ) := by
        rw [Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]
      rwa [hsin_eq] at hs
    -- Bound `|cos (fPhi n σ)| ≤ eB n σ` at the root `b132 n (-fu σ) = 0`
    set AmpB : ℝ := 2 * alphaCoeff n * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖
    have hAmpB : 0 < AmpB := mul_pos (mul_pos (mul_pos (by norm_num) (alphaCoeff_pos n))
      (pow_pos (inv_pos.mpr (fR_pos σ)) n)) (norm_pos_iff.mpr (fg_zc_ne_zero σ))
    have hcos_le : |Real.cos (fPhi n σ)| ≤ eB n σ := by
      have h1 := b132_sub_Mmain_le_eB (by lia : 2 ≤ n) σ
      rw [hBr, zero_sub, abs_neg] at h1
      have hM : |mmain n σ| = AmpB * |Real.cos (fPhi n σ)| := by
        unfold mmain; change |AmpB * Real.cos (fPhi n σ)| = _; rw [abs_mul, abs_of_pos hAmpB]
      rw [hM] at h1
      exact le_of_mul_le_mul_left h1 hAmpB
    -- Unified `eB² + eD² < 1` across all regimes
    have hsq_lt : (eB n σ) ^ 2 + (eD n σ) ^ 2 < 1 := by
      by_cases hL : σ ≤ -3
      · by_cases hLa : (n : ℝ) * Real.sin (fth σ) ≤ 48 / 10
        · refine eB_sq_add_eD_sq_lt_one_La hn hL hLa ?_ ?_
          · intro _
            exact b132_root_S_ge_of_le_neg_three (N1 := 60) (S0 := 3846 / 1000) le_rfl hn hrf_mono
              hrf_eval i hσ hL
              (by norm_num)
          · intro hn75
            exact b132_root_S_ge_of_le_neg_three (N1 := 75) (S0 := 3854 / 1000) (by lia) hn75
              hrf_mono hrf_eval i hσ hL
              (by norm_num)
        · exact eB_sq_add_eD_sq_lt_one_ML_Lb hn (Or.inr ⟨hL, le_of_not_ge hLa⟩)
      · by_cases hML : σ ≤ -(3 / 2 : ℝ)
        · exact eB_sq_add_eD_sq_lt_one_ML_Lb hn (Or.inl ⟨le_of_not_ge hL, hML⟩)
        · by_cases hM : σ ≤ 2
          · exact eB_sq_add_eD_sq_lt_one_cboxes hn (le_of_not_ge hML) hM
          · exact eB_sq_add_eD_sq_lt_one_regimeR hn (le_of_not_ge hM) hhi_d
    -- Deduce `eD n σ < (-1)^(j - 1) * sin (fPhi n σ)` and hence `0 < (-1)^j * b132 (n + 1) (-fu σ)`
    have hsin_sq : 1 - (eB n σ) ^ 2 ≤ ((-1 : ℝ) ^ (j - 1) * Real.sin (fPhi n σ)) ^ 2 := by
      rw [mul_pow, show ((-1 : ℝ) ^ (j - 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        one_mul]
      have hcs : (Real.cos (fPhi n σ)) ^ 2 ≤ (eB n σ) ^ 2 := by
        rw [← sq_abs (Real.cos (fPhi n σ))]
        nlinarith only [hcos_le, abs_nonneg (Real.cos (fPhi n σ))]
      linarith [Real.sin_sq_add_cos_sq (fPhi n σ)]
    have heD_lt : eD n σ < (-1 : ℝ) ^ (j - 1) * Real.sin (fPhi n σ) := by
      have heD_nn := eD_nonneg (by lia : 2 ≤ n) σ
      nlinarith only [hsq_lt, hsin_sq, heD_nn, hsin_sign]
    set AmpD : ℝ := 2 * alphaCoeff (n + 1) * (fR σ)⁻¹ ^ n * ‖fg σ (fzc σ)‖
    have hAmpD : 0 < AmpD := mul_pos (mul_pos (mul_pos (by norm_num) (alphaCoeff_pos (n + 1)))
      (pow_pos (inv_pos.mpr (fR_pos σ)) n)) (norm_pos_iff.mpr (fg_zc_ne_zero σ))
    have herrD := dop_sub_Dmain_le_eD (by lia : 2 ≤ n) σ
    have hpow_j : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
      have : j = (j - 1) + 1 := by lia
      conv_lhs => rw [this, pow_succ]
      ring
    have hDmain_mul : (-1 : ℝ) ^ j * dmain n σ = AmpD * ((-1 : ℝ) ^ (j - 1) * Real.sin (fPhi n σ))
      := by
      unfold dmain; change (-1 : ℝ) ^ j * (-AmpD * Real.sin (fPhi n σ)) = _
      rw [hpow_j]; ring
    have hDop_pos : 0 < (-1 : ℝ) ^ j * dop n σ := by
      have habs : |(-1 : ℝ) ^ j * dop n σ - (-1 : ℝ) ^ j * dmain n σ| ≤ AmpD * eD n σ := by
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact herrD
      have hlb := (abs_le.mp habs).1
      rw [hDmain_mul] at hlb
      nlinarith only [hlb, heD_lt, hAmpD]
    have hDop_eq : dop n σ = (fR σ / Real.sin (fth σ)) * (b132 (n + 1)).eval (-fu σ) := by
      unfold dop; rw [hBr, mul_zero, sub_zero]; ring
    rw [hDop_eq, show (-1 : ℝ) ^ j * ((fR σ / Real.sin (fth σ)) * (b132 (n + 1)).eval (-fu σ)) =
      (fR σ / Real.sin (fth σ)) * ((-1 : ℝ) ^ j * (b132 (n + 1)).eval (-fu σ)) by ring] at hDop_pos
    exact pos_of_mul_pos_right hDop_pos (div_pos (fR_pos σ) (sin_fth_pos σ)).le


end RealRooted.BigDescents132.Lee
