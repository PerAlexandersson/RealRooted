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
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import RealRooted.CombinatorialExamples.BigDescents132.Coefficients
public import RealRooted.CombinatorialExamples.BigDescents132.Phase

/-!
# Branches for big-descents polynomials

Analytic generating-function branches and boundary values on the cuts.

Adapted from Yoon-Jong Lee, big-descents-real-rooted (MIT License,
Copyright (c) 2026 Yoon-Jong Lee), https://github.com/kpcpark/big-descents-real-rooted.
-/

@[expose] public section

namespace RealRooted.BigDescents132.Lee

open Complex Real Filter Topology MeasureTheory Set

/-! ### 1. Wallis / Beta Integrals (`wallisW`, `alphaCoeff`, `jbeta`) & `Ioi 0` Equivalence -/

/-- Wallis integral `W(k, m) = ∫_0^{π/2} sin^{2k+2}(φ) cos^{2m}(φ) dφ`. -/
noncomputable def wallisW (k m : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ ^ (2 * k + 2) * Real.cos φ ^ (2 * m)

/-- Main-term Beta prefactor `α_n = (2 / π) W(0, n - 1)` (`n ≥ 1`, `α_1 = 1/2`). -/
noncomputable def alphaCoeff (n : ℕ) : ℝ :=
  (2 / Real.pi) * wallisW 0 (n - 1)

/-- Normalized Beta ratio `J_β(n, k, p) = W(k, n + p - k - 1) / W(0, n - 1)`. -/
noncomputable def jbeta (n k p : ℕ) : ℝ :=
  wallisW k (n + p - k - 1) / wallisW 0 (n - 1)

theorem wallisW_zero_zero : wallisW 0 0 = Real.pi / 4 := by
  unfold wallisW
  simp only [Nat.mul_zero, zero_add, pow_zero, mul_one]
  let F : ℝ → ℝ := fun φ => φ / 2 - Real.sin (2 * φ) / 4
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (Real.sin φ ^ 2) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) φ := (hasDerivAt_id φ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * φ) * 2 / 4) φ := by
      have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
        simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
      exact (Real.hasDerivAt_sin (2 * φ) |>.comp φ h2x).div_const 4
    have hsub := h1.sub h2
    have htrig : 1 / 2 - Real.cos (2 * φ) * 2 / 4 = Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul', Real.sin_sq]; ring
    rwa [htrig] at hsub
  have hint : IntervalIntegrable (fun φ => Real.sin φ ^ 2) volume 0 (Real.pi / 2) :=
    (Real.continuous_sin.pow 2).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero, Real.sin_zero]
  ring

theorem wallisW_pos (k m : ℕ) : 0 < wallisW k m := by
  unfold wallisW
  refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) ?_ ?_ ?_
  · exact ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).continuousOn
  · intro φ hφ
    have h1 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le (by linarith [hφ.2,
      Real.pi_pos])
    have h2 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    exact mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _)
  · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hs : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hc : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    exact mul_pos (pow_pos hs _) (pow_pos hc _)

private theorem wallisW_ibp_zero (k m : ℕ) :
    (2 * (k : ℝ) + 3) * wallisW k (m + 1) = (2 * (m : ℝ) + 1) * wallisW (k + 1) m := by
  let F : ℝ → ℝ := fun φ => Real.sin φ ^ (2 * k + 3) * Real.cos φ ^ (2 * m + 1)
  let f1 : ℝ → ℝ := fun φ => Real.sin φ ^ (2 * k + 2) * Real.cos φ ^ (2 * m + 2)
  let f2 : ℝ → ℝ := fun φ => Real.sin φ ^ (2 * k + 4) * Real.cos φ ^ (2 * m)
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F ((2 * (k : ℝ) + 3) * f1 φ - (2 * (m : ℝ) + 1) * f2 φ) φ := by
    intro φ _
    have hs := (hasDerivAt_pow (2 * k + 3) (Real.sin φ)).comp φ (Real.hasDerivAt_sin φ)
    have hc := (hasDerivAt_pow (2 * m + 1) (Real.cos φ)).comp φ (Real.hasDerivAt_cos φ)
    have hmul := hs.mul hc
    have hEq : ((2 * k + 3 : ℕ) : ℝ) * Real.sin φ ^ (2 * k + 3 - 1) * Real.cos φ *
          Real.cos φ ^ (2 * m + 1) +
        Real.sin φ ^ (2 * k + 3) * (((2 * m + 1 : ℕ) : ℝ) * Real.cos φ ^ (2 * m + 1 - 1) *
          (-Real.sin φ)) =
        (2 * (k : ℝ) + 3) * f1 φ - (2 * (m : ℝ) + 1) * f2 φ := by
      dsimp only [f1, f2]; simp only [Nat.add_sub_cancel]; push_cast; ring
    exact hmul.congr_deriv hEq
  have hint1 : IntervalIntegrable f1 volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable f2 volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable 0 (Real.pi / 2)
  have hzero : ∫ φ in (0 : ℝ)..(Real.pi / 2),
      ((2 * (k : ℝ) + 3) * f1 φ - (2 * (m : ℝ) + 1) * f2 φ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hint1.const_mul _).sub
      (hint2.const_mul _))]
    dsimp only [F]; rw [Real.cos_pi_div_two, Real.sin_zero]; simp
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_eq_zero] at hzero
  have h1 : (∫ φ in (0 : ℝ)..(Real.pi / 2), f1 φ) = wallisW k (m + 1) := by
    unfold wallisW; dsimp only [f1]; congr 1
  have h2 : (∫ φ in (0 : ℝ)..(Real.pi / 2), f2 φ) = wallisW (k + 1) m := by
    unfold wallisW; dsimp only [f2]; congr 1
  rw [h1, h2] at hzero; exact hzero

theorem wallisW_add_succ (k m : ℕ) : wallisW (k + 1) m + wallisW k (m + 1) = wallisW k m := by
  unfold wallisW
  have hint1 : IntervalIntegrable
      (fun φ => Real.sin φ ^ (2 * (k + 1) + 2) * Real.cos φ ^ (2 * m)) volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable 0 (Real.pi / 2)
  have hint2 : IntervalIntegrable
      (fun φ => Real.sin φ ^ (2 * k + 2) * Real.cos φ ^ (2 * (m + 1))) volume 0 (Real.pi / 2) :=
    ((Real.continuous_sin.pow _).mul (Real.continuous_cos.pow _)).intervalIntegrable 0 (Real.pi / 2)
  rw [← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  have hsc := Real.sin_sq_add_cos_sq φ
  have h1 : Real.sin φ ^ (2 * (k + 1) + 2) = Real.sin φ ^ (2 * k + 2) * Real.sin φ ^ 2 := by
    rw [← pow_add, show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by lia]
  have h2 : Real.cos φ ^ (2 * (m + 1)) = Real.cos φ ^ (2 * m) * Real.cos φ ^ 2 := by
    rw [← pow_add, show 2 * (m + 1) = 2 * m + 2 by lia]
  rw [h1, h2]; linear_combination Real.sin φ ^ (2 * k + 2) * Real.cos φ ^ (2 * m) * hsc

theorem wallisW_succ_left (k m : ℕ) :
    (2 * (k : ℝ) + 2 * (m : ℝ) + 4) * wallisW (k + 1) m = (2 * (k : ℝ) + 3) * wallisW k m := by
  have hibp := wallisW_ibp_zero k m
  have hadd := wallisW_add_succ k m
  linear_combination -hibp + (2 * (k : ℝ) + 3) * hadd

theorem wallisW_succ_right (k m : ℕ) :
    (2 * (k : ℝ) + 2 * (m : ℝ) + 4) * wallisW k (m + 1) = (2 * (m : ℝ) + 1) * wallisW k m := by
  have hibp := wallisW_ibp_zero k m
  have hadd := wallisW_add_succ k m
  linear_combination hibp + (2 * (m : ℝ) + 1) * hadd

theorem alphaCoeff_one : alphaCoeff 1 = 1 / 2 := by
  unfold alphaCoeff; rw [Nat.sub_self, wallisW_zero_zero]
  have := Real.pi_pos.ne'; field_simp; ring

theorem alphaCoeff_pos (n : ℕ) : 0 < alphaCoeff n := by
  unfold alphaCoeff; exact mul_pos (div_pos (by norm_num) Real.pi_pos) (wallisW_pos 0 (n - 1))

theorem alphaCoeff_succ {n : ℕ} (hn : 1 ≤ n) :
    (2 * (n : ℝ) + 2) * alphaCoeff (n + 1) = (2 * (n : ℝ) - 1) * alphaCoeff n := by
  unfold alphaCoeff
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  rw [show 1 + m = m + 1 by lia, Nat.add_sub_cancel]
  have hrec := wallisW_succ_right 0 m
  simp only [Nat.cast_zero, mul_zero, zero_add] at hrec
  have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 2) * (2 / Real.pi * wallisW 0 (m + 1)) =
      (2 / Real.pi) * ((2 * (m : ℝ) + 4) * wallisW 0 (m + 1)) := by push_cast; ring
  have h2 : (2 * ((m + 1 : ℕ) : ℝ) - 1) * (2 / Real.pi * wallisW 0 m) =
      (2 / Real.pi) * ((2 * (m : ℝ) + 1) * wallisW 0 m) := by push_cast; ring
  rw [h1, h2, hrec]

theorem jbeta_pos (n k p : ℕ) : 0 < jbeta n k p :=
  div_pos (wallisW_pos _ _) (wallisW_pos _ _)

theorem jbeta_zero_zero (n : ℕ) : jbeta n 0 0 = 1 := by
  unfold jbeta; simp only [add_zero, Nat.sub_zero]
  exact div_self (wallisW_pos 0 (n - 1)).ne'

theorem jbeta_step_k {n k p : ℕ} (hnp : k + 1 ≤ n + p) :
    (2 * (n : ℝ) + 2 * (p : ℝ) + 2) * jbeta n (k + 1) (p + 1) = (2 * (k : ℝ) + 3) * jbeta n k p :=
      by
  unfold jbeta
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnp
  have h1 : n + (p + 1) - (k + 1) - 1 = m := by lia
  have h2 : n + p - k - 1 = m := by lia
  have hR : (2 * (n : ℝ) + 2 * (p : ℝ) + 2) = 2 * (k : ℝ) + 2 * (m : ℝ) + 4 := by
    have : (n : ℝ) + (p : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [h1, h2, hR, mul_div_assoc', mul_div_assoc', wallisW_succ_left k m]

theorem jbeta_step_p {n k p : ℕ} (hnp : k + 1 ≤ n + p) :
    (2 * (n : ℝ) + 2 * (p : ℝ) + 2) * jbeta n k (p + 1) =
      (2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * jbeta n k p := by
  unfold jbeta
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnp
  have h1 : n + (p + 1) - k - 1 = m + 1 := by lia
  have h2 : n + p - k - 1 = m := by lia
  have hR1 : (2 * (n : ℝ) + 2 * (p : ℝ) + 2) = 2 * (k : ℝ) + 2 * (m : ℝ) + 4 := by
    have : (n : ℝ) + (p : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    linarith
  have hR2 : (2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) = 2 * (m : ℝ) + 1 := by
    have : (n : ℝ) + (p : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [h1, h2, hR1, hR2, mul_div_assoc', mul_div_assoc', wallisW_succ_right k m]

theorem jbeta_succ_n {n k p : ℕ} (hn : 1 ≤ n) (hnp : k + 1 ≤ n + p) :
    jbeta (n + 1) k p =
      jbeta n k p * (((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ) + 2)) /
        ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1))) := by
  unfold jbeta
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hnp
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + r + 1 + p - k - 1 = m + 1 := by lia
  have h2 : 1 + r + p - k - 1 = m := by lia
  have h3 : 1 + r + 1 - 1 = r + 1 := by lia
  have h4 : 1 + r - 1 = r := by lia
  rw [h1, h2, h3, h4]
  have hrec1 := wallisW_succ_right k m
  have hrec2 := wallisW_succ_right 0 r
  simp only [Nat.cast_zero, mul_zero, zero_add] at hrec2
  have hw0 := (wallisW_pos 0 r).ne'
  have hw1 := (wallisW_pos 0 (r + 1)).ne'
  have hR1 : (2 * ((1 + r : ℕ) : ℝ) + 2 * (p : ℝ) + 2) = 2 * (k : ℝ) + 2 * (m : ℝ) + 4 := by
    have : ((1 + r : ℕ) : ℝ) + (p : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    linarith
  have hR2 : (2 * ((1 + r : ℕ) : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) = 2 * (m : ℝ) + 1 := by
    have : ((1 + r : ℕ) : ℝ) + (p : ℝ) = (k : ℝ) + 1 + (m : ℝ) := by exact_mod_cast hm
    linarith
  have hR3 : 2 * ((1 + r : ℕ) : ℝ) + 2 = 2 * (r : ℝ) + 4 := by push_cast; ring
  have hR4 : 2 * ((1 + r : ℕ) : ℝ) - 1 = 2 * (r : ℝ) + 1 := by push_cast; ring
  rw [hR1, hR2, hR3, hR4]
  have hd1 : (2 * (k : ℝ) + 2 * (m : ℝ) + 4) ≠ 0 := by positivity
  have hd2 : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_iff hw1]
  have hmul : wallisW k m / wallisW 0 r *
      ((2 * (m : ℝ) + 1) * (2 * (r : ℝ) + 4) /
        ((2 * (k : ℝ) + 2 * (m : ℝ) + 4) * (2 * (r : ℝ) + 1))) * wallisW 0 (r + 1) =
      ((2 * (m : ℝ) + 1) * wallisW k m) * ((2 * (r : ℝ) + 4) * wallisW 0 (r + 1)) /
      (((2 * (k : ℝ) + 2 * (m : ℝ) + 4) * ((2 * (r : ℝ) + 1) * wallisW 0 r))) := by
    field_simp [hw0, hd1, hd2]
  rw [hmul, ← hrec1, hrec2]
  field_simp [hw0, hd1, hd2]

theorem jbeta_succ_lt {n k p : ℕ} (hn : 1 ≤ n) (hnp : k + 1 ≤ n + p)
    (hcond : 3 * p < 2 * k * (n + 1)) : jbeta (n + 1) k p < jbeta n k p := by
  rw [jbeta_succ_n hn hnp]
  have hpos := jbeta_pos n k p
  have hden : 0 < (2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by positivity) (by linarith)
  have hlt1 : ((2 * (n : ℝ) + 2 * (p : ℝ) - 2 * (k : ℝ) - 1) * (2 * (n : ℝ) + 2)) /
      ((2 * (n : ℝ) + 2 * (p : ℝ) + 2) * (2 * (n : ℝ) - 1)) < 1 := by
    rw [div_lt_one hden]
    have hc : 3 * (p : ℝ) < 2 * (k : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hcond
    nlinarith
  nlinarith

theorem integrableOn_inv_one_add_mul_sqrt :
    IntegrableOn (fun x : ℝ => ((1 + x) * Real.sqrt (1 + x))⁻¹) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun x => -2 * (1 + x) ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (((1 + x) * Real.sqrt (1 + x))⁻¹) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hr := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp
      x h1
    have hm := hr.const_mul (-2 : ℝ)
    have hEq : (-2 : ℝ) * (-(1 / 2 : ℝ) * (1 + x) ^ (-(1 / 2 : ℝ) - 1) * 1) =
        ((1 + x) * Real.sqrt (1 + x))⁻¹ := by
      have hpow : (1 + x) ^ (-(1 / 2 : ℝ) - 1) = ((1 + x) * Real.sqrt (1 + x))⁻¹ := by
        rw [show -(1 / 2 : ℝ) - 1 = -((1 : ℝ) + (1 / 2 : ℝ)) by ring, Real.rpow_neg hpos.le,
          Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]; ring
    exact hm.congr_deriv hEq
  have hg : Tendsto g atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.sqrt (1 + x)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h2 := tendsto_const_nhds (x := (-2 : ℝ)).div_atTop h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hpos : 0 < 1 + x := by linarith
    dsimp only [g]
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun x hx => inv_nonneg.mpr (mul_nonneg (by linarith [Set.mem_Ioi.mp hx]) (Real.sqrt_nonneg _)))
      hg

theorem integrableOn_beta_Ioi {n k p : ℕ} (hnp : k + 1 ≤ n + p) :
    IntegrableOn (fun x : ℝ => x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1)) (Ioi (0 : ℝ)) := by
  refine integrableOn_inv_one_add_mul_sqrt.mono' ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1)) (Ioi (0 :
    ℝ)) := by
      have hden : ContinuousOn (fun x : ℝ => (1 + x) ^ (n + p + 1)) (Ioi (0 : ℝ)) :=
        ((continuous_const.add continuous_id).pow (n + p + 1)).continuousOn
      refine ContinuousOn.div ((continuous_pow k).continuousOn.mul
        Real.continuous_sqrt.continuousOn)
        hden fun x hx => ?_
      have hx0 : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      exact (pow_pos hx0 (n + p + 1)).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have h1x : 1 ≤ 1 + x := by linarith
    have h1xp : 0 < 1 + x := by linarith
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx0.le _) (Real.sqrt_nonneg _))
      (pow_nonneg h1xp.le _))]
    have hxk : x ^ k ≤ (1 + x) ^ k := pow_le_pow_left₀ hx0.le (by linarith) k
    have hsq : Real.sqrt x ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
    have hpow : (1 + x) ^ (k + 2) ≤ (1 + x) ^ (n + p + 1) := pow_le_pow_right₀ h1x (by lia)
    rw [div_le_iff₀ (pow_pos h1xp _), ← div_eq_inv_mul, le_div_iff₀ (mul_pos h1xp (Real.sqrt_pos.mpr
      h1xp))]
    have hsplit : (1 + x) ^ (k + 2) = (1 + x) ^ k * (1 + x) * (1 + x) := by ring
    have hsq2 : Real.sqrt x * Real.sqrt (1 + x) ≤ 1 + x := by
      calc Real.sqrt x * Real.sqrt (1 + x) ≤ Real.sqrt (1 + x) * Real.sqrt (1 + x) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = 1 + x := Real.mul_self_sqrt h1xp.le
    calc x ^ k * Real.sqrt x * ((1 + x) * Real.sqrt (1 + x))
        = x ^ k * (Real.sqrt x * Real.sqrt (1 + x)) * (1 + x) := by ring
      _ ≤ (1 + x) ^ k * (1 + x) * (1 + x) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hxk hsq2 (mul_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) (pow_nonneg h1xp.le _)) h1xp.le
      _ = (1 + x) ^ (k + 2) := hsplit.symm
      _ ≤ (1 + x) ^ (n + p + 1) := hpow

theorem integral_Ioi_beta_eq_wallisW {n k p : ℕ} (hnp : k + 1 ≤ n + p) :
    ∫ x in Ioi (0 : ℝ), x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1) =
      2 * wallisW k (n + p - k - 1) := by
  let g : ℝ → ℝ := fun x => x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1)
  let h : ℝ → ℝ := fun φ => 2 * Real.sin φ ^ (2 * k + 2) * Real.cos φ ^ (2 * (n + p - k - 1))
  have hsub : ∀ b : ℝ, 0 < b → b < Real.pi / 2 →
      ∫ φ in (0 : ℝ)..b, h φ = ∫ x in (0 : ℝ)..(Real.tan b ^ 2), g x := by
    intro b hb0 hb_lt
    let f : ℝ → ℝ := fun φ => Real.tan φ ^ 2
    let f' : ℝ → ℝ := fun φ => 2 * Real.tan φ / Real.cos φ ^ 2
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) b, HasDerivAt f (f' φ) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le hb0.le] at hφ
      have hcos : Real.cos φ ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hb_lt⟩).ne'
      have ht := (hasDerivAt_pow 2 (Real.tan φ)).comp φ (Real.hasDerivAt_tan hcos)
      have hEq : ((2 : ℕ) : ℝ) * Real.tan φ ^ (2 - 1) * (1 / Real.cos φ ^ 2) = f' φ := by
        dsimp only [f']; push_cast; ring
      exact ht.congr_deriv hEq
    have hf'_cont : ContinuousOn f' (uIcc 0 b) := by
      rw [Set.uIcc_of_le hb0.le]
      refine ContinuousOn.div (continuousOn_const.mul ?_) (Real.continuous_cos.continuousOn.pow 2)
        fun φ hφ => ?_
      · exact Real.continuousOn_tan.mono fun φ hφ => by
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2
            hb_lt⟩).ne'
      · exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos],
        lt_of_le_of_lt hφ.2 hb_lt⟩).ne'
    have hg_cont : ContinuousOn g (f '' uIcc 0 b) := by
      have hden : ContinuousOn (fun x : ℝ => (1 + x) ^ (n + p + 1)) (f '' uIcc 0 b) :=
        ((continuous_const.add continuous_id).pow (n + p + 1)).continuousOn
      refine ContinuousOn.div ((continuous_pow k).continuousOn.mul
        Real.continuous_sqrt.continuousOn)
        hden fun x hx => ?_
      rcases hx with ⟨φ, _, rfl⟩
      have hpos : (0 : ℝ) < 1 + f φ := by dsimp only [f]; linarith [sq_nonneg (Real.tan φ)]
      exact (pow_pos hpos (n + p + 1)).ne'
    have hchange := intervalIntegral.integral_comp_mul_deriv' hderiv hf'_cont hg_cont
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hchange
    rw [← hchange]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [Set.uIcc_of_le hb0.le] at hφ
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], lt_of_le_of_lt hφ.2 hb_lt⟩
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2,
      Real.pi_pos])
    have htan_nn : 0 ≤ Real.tan φ := by
      rw [Real.tan_eq_sin_div_cos]; exact div_nonneg hsin_nn hcos_pos.le
    have h1tan : 1 + Real.tan φ ^ 2 = (Real.cos φ ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'),
        add_comm, Real.sin_sq_add_cos_sq, one_div]
    dsimp only [Function.comp_apply, g, f, f', h]
    rw [Real.sqrt_sq htan_nn, h1tan, inv_pow, div_inv_eq_mul, Real.tan_eq_sin_div_cos]
    have hcne := hcos_pos.ne'
    have hpow_split : Real.cos φ ^ (2 * (n + p + 1)) =
        Real.cos φ ^ (2 * k + 2) * Real.cos φ ^ (2 * (n + p - k - 1)) * Real.cos φ ^ 2 := by
      rw [← pow_add, ← pow_add]; congr 1; lia
    have hpow_sq : ((Real.sin φ / Real.cos φ) ^ 2) ^ k = Real.sin φ ^ (2 * k) / Real.cos φ ^ (2 * k)
      := by
      rw [← pow_mul, div_pow]
    have hsin_add : Real.sin φ ^ (2 * k + 2) = Real.sin φ ^ (2 * k) * Real.sin φ ^ 2 := by
      rw [← pow_add]
    have hcos_add : Real.cos φ ^ (2 * k + 2) = Real.cos φ ^ (2 * k) * Real.cos φ ^ 2 := by
      rw [← pow_add]
    rw [hpow_sq, show (Real.cos φ ^ 2) ^ (n + p + 1) = Real.cos φ ^ (2 * (n + p + 1)) by rw [←
      pow_mul],
      hpow_split, hsin_add, hcos_add]
    field_simp [hcne]
  have hlim_L : Tendsto (fun b => ∫ φ in (0 : ℝ)..b, h φ) (𝓝[<] (Real.pi / 2)) (nhds (2 * wallisW k
    (n + p - k - 1))) := by
    have hcont : Continuous (fun b => ∫ φ in (0 : ℝ)..b, h φ) :=
      intervalIntegral.continuous_primitive (fun a b => ((continuous_const.mul
        (Real.continuous_sin.pow _)).mul
        (Real.continuous_cos.pow _)).intervalIntegrable a b) 0
    have hval : (∫ φ in (0 : ℝ)..(Real.pi / 2), h φ) = 2 * wallisW k (n + p - k - 1) := by
      unfold wallisW; dsimp only [h]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => by ring
    rw [← hval]
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun b => ∫ x in (0 : ℝ)..(Real.tan b ^ 2), g x) (𝓝[<] (Real.pi / 2))
      (nhds (∫ x in Ioi (0 : ℝ), g x)) := by
    have htan2 : Tendsto (fun b => Real.tan b ^ 2) (𝓝[<] (Real.pi / 2)) atTop :=
      (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp Real.tendsto_tan_pi_div_two
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_beta_Ioi hnp) htan2
  have hev : (fun b => ∫ φ in (0 : ℝ)..b, h φ) =ᶠ[𝓝[<] (Real.pi / 2)]
      (fun b => ∫ x in (0 : ℝ)..(Real.tan b ^ 2), g x) := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])] with b hb
    exact hsub b hb.1 hb.2
  exact tendsto_nhds_unique hlim_R (hlim_L.congr' hev)

theorem integral_Ioi_beta_div_alpha {n k p : ℕ} (hnp : k + 1 ≤ n + p) :
    (∫ x in Ioi (0 : ℝ), x ^ k * Real.sqrt x / (1 + x) ^ (n + p + 1)) /
      (Real.pi * alphaCoeff n) = jbeta n k p := by
  rw [integral_Ioi_beta_eq_wallisW hnp]
  unfold alphaCoeff jbeta
  have hpi := Real.pi_pos.ne'
  have hw := (wallisW_pos 0 (n - 1)).ne'
  field_simp

/-! ### 2. Half-Plane Rotated Square Roots (`sqrtUpper`, `sqrtLower`) & 4-Branch `S_Δ` -/

/-- Upper-half-plane continuous square root: `e^{iπ/4} (-i w)^{1/2}`, continuous on `{w | 0 ≤
w.im}`. -/
noncomputable def sqrtUpper (w : ℂ) : ℂ :=
  Complex.exp (((Real.pi : ℂ) / 4) * Complex.I) * ((-Complex.I) * w) ^ ((1 : ℂ) / 2)

/-- Lower-half-plane continuous square root: `e^{-iπ/4} (i w)^{1/2}`, continuous on `{w | w.im ≤
0}`. -/
noncomputable def sqrtLower (w : ℂ) : ℂ :=
  Complex.exp (-(((Real.pi : ℂ) / 4) * Complex.I)) * (Complex.I * w) ^ ((1 : ℂ) / 2)

theorem sqrtUpper_sq (w : ℂ) : (sqrtUpper w) ^ 2 = w := by
  unfold sqrtUpper
  rw [mul_pow, cpow_half_sq, ← Complex.exp_nat_mul]
  have hpi2 : ((2 : ℕ) : ℂ) * (((Real.pi : ℂ) / 4) * Complex.I) = ((Real.pi : ℂ) / 2) * Complex.I :=
    by
    push_cast; ring
  rw [hpi2, Complex.exp_pi_div_two_mul_I]
  linear_combination -w * Complex.I_sq

theorem sqrtLower_sq (w : ℂ) : (sqrtLower w) ^ 2 = w := by
  unfold sqrtLower
  rw [mul_pow, cpow_half_sq, ← Complex.exp_nat_mul]
  have hpi2 : ((2 : ℕ) : ℂ) * (-(((Real.pi : ℂ) / 4) * Complex.I)) = -(((Real.pi : ℂ) / 2) *
    Complex.I) := by
    push_cast; ring
  rw [hpi2, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  linear_combination -w * Complex.I_sq

theorem norm_sqrtUpper (w : ℂ) : ‖sqrtUpper w‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖sqrtUpper w‖ ^ 2 = (Real.sqrt ‖w‖) ^ 2 := by
    rw [← norm_pow, sqrtUpper_sq, Real.sq_sqrt (norm_nonneg w)]
  nlinarith [norm_nonneg (sqrtUpper w), Real.sqrt_nonneg ‖w‖]

theorem norm_sqrtLower (w : ℂ) : ‖sqrtLower w‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖sqrtLower w‖ ^ 2 = (Real.sqrt ‖w‖) ^ 2 := by
    rw [← norm_pow, sqrtLower_sq, Real.sq_sqrt (norm_nonneg w)]
  nlinarith [norm_nonneg (sqrtLower w), Real.sqrt_nonneg ‖w‖]

theorem continuousAt_sqrtUpper {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt sqrtUpper w := by
  unfold sqrtUpper
  refine continuousAt_const.mul ?_
  have hre : 0 ≤ ((-Complex.I) * w).re := by simp [hw]
  have hcpow : ContinuousAt (fun z : ℂ => z ^ ((1 : ℂ) / 2)) ((-Complex.I) * w) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by norm_num)
  exact hcpow.comp (continuousAt_const.mul continuousAt_id)

theorem continuousAt_sqrtLower {w : ℂ} (hw : w.im ≤ 0) : ContinuousAt sqrtLower w := by
  unfold sqrtLower
  refine continuousAt_const.mul ?_
  have hre : 0 ≤ (Complex.I * w).re := by simp [hw]
  have hcpow : ContinuousAt (fun z : ℂ => z ^ ((1 : ℂ) / 2)) (Complex.I * w) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre) (by norm_num)
  exact hcpow.comp (continuousAt_const.mul continuousAt_id)

theorem differentiableAt_sqrtUpper {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ sqrtUpper w := by
  unfold sqrtUpper
  refine (differentiableAt_const _).mul ?_
  have hslit : (-Complex.I) * w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hw]))
  exact ((differentiableAt_const _).mul differentiableAt_id).cpow_const hslit

theorem differentiableAt_sqrtLower {w : ℂ} (hw : w.im < 0) : DifferentiableAt ℂ sqrtLower w := by
  unfold sqrtLower
  refine (differentiableAt_const _).mul ?_
  have hslit : Complex.I * w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hw]))
  exact ((differentiableAt_const _).mul differentiableAt_id).cpow_const hslit

theorem sqrtUpper_eq_cpow_of_arg {w : ℂ} (hw : w ≠ 0) (harg : -(Real.pi / 2) < w.arg) :
    sqrtUpper w = w ^ ((1 : ℂ) / 2) := by
  have hne : (-Complex.I) * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw
  have hnegI : (-Complex.I).arg = -(Real.pi / 2) := by
    rw [Complex.arg_neg_I]
  have harg_mul : ((-Complex.I) * w).arg = w.arg - Real.pi / 2 := by
    have hmem : (-Complex.I).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [hnegI]; exact ⟨by linarith, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩
    rw [Complex.arg_mul (neg_ne_zero.mpr Complex.I_ne_zero) hw hmem, hnegI]; ring
  have hlog : Complex.log ((-Complex.I) * w) = Complex.log w - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
    := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.I_re, Complex.I_im, norm_mul, norm_neg, Complex.norm_I, one_mul]
      ring
    · simp only [Complex.log_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.I_re, Complex.I_im, harg_mul]
      ring
  unfold sqrtUpper
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hw, hlog, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem sqrtLower_eq_cpow_of_arg {w : ℂ} (hw : w ≠ 0) (harg : w.arg ≤ Real.pi / 2) :
    sqrtLower w = w ^ ((1 : ℂ) / 2) := by
  have hne : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
  have harg_mul : (Complex.I * w).arg = w.arg + Real.pi / 2 := by
    have hmem : Complex.I.arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_I]; exact ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith⟩
    rw [Complex.arg_mul Complex.I_ne_zero hw hmem, Complex.arg_I]; ring
  have hlog : Complex.log (Complex.I * w) = Complex.log w + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I :=
    by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.I_re, Complex.I_im, norm_mul, Complex.norm_I, one_mul]
      ring
    · simp only [Complex.log_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im,
        Complex.I_re, Complex.I_im, harg_mul]
      ring
  unfold sqrtLower
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hw, hlog, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem sqrtUpper_eq_cpow_of_im_pos {w : ℂ} (hw : 0 < w.im) : sqrtUpper w = w ^ ((1 : ℂ) / 2) := by
  have hne : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  exact sqrtUpper_eq_cpow_of_arg hne (by linarith [Complex.arg_nonneg_iff.mpr hw.le, Real.pi_pos])

theorem sqrtLower_eq_cpow_of_im_neg {w : ℂ} (hw : w.im < 0) : sqrtLower w = w ^ ((1 : ℂ) / 2) := by
  have hne : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  exact sqrtLower_eq_cpow_of_arg hne (by linarith [Complex.arg_neg_iff.mpr hw, Real.pi_pos])

theorem sqrtUpper_eq_cpow_of_re_pos {w : ℂ} (hw : 0 < w.re) : sqrtUpper w = w ^ ((1 : ℂ) / 2) := by
  have hne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact sqrtUpper_eq_cpow_of_arg hne hmem.1

theorem sqrtLower_eq_cpow_of_re_pos {w : ℂ} (hw : 0 < w.re) : sqrtLower w = w ^ ((1 : ℂ) / 2) := by
  have hne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  have hmem := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact sqrtLower_eq_cpow_of_arg hne hmem.2.le

theorem sqrtUpper_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : sqrtUpper (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [sqrtUpper]
  · rw [sqrtUpper_eq_cpow_of_re_pos (by simp [hpos]),
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos.le,
      Real.sqrt_eq_rpow]

theorem sqrtLower_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : sqrtLower (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [sqrtLower]
  · rw [sqrtLower_eq_cpow_of_re_pos (by simp [hpos]),
      show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpos.le,
      Real.sqrt_eq_rpow]

theorem sqrtUpper_ofReal_nonpos {r : ℝ} (hr : r ≤ 0) :
    sqrtUpper (r : ℂ) = (Real.sqrt (-r) : ℂ) * Complex.I := by
  rcases eq_or_lt_of_le hr with rfl | hneg
  · simp [sqrtUpper]
  · have hpos : 0 < -r := by linarith
    have hmul : (-Complex.I) * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hlog : Complex.log (((-r : ℝ) : ℂ) * Complex.I) =
        ((Real.log (-r) : ℝ) : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I := by
      have harg : (((-r : ℝ) : ℂ) * Complex.I).arg = Real.pi / 2 := by
        rw [Complex.arg_real_mul _ hpos, Complex.arg_I]
      have hnorm : ‖((-r : ℝ) : ℂ) * Complex.I‖ = -r := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      apply Complex.ext
      · rw [Complex.log_re, hnorm]; simp
      · rw [Complex.log_im, harg]; simp
    have hne : ((-r : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') Complex.I_ne_zero
    unfold sqrtUpper
    rw [hmul, Complex.cpow_def_of_ne_zero hne, hlog, ← Complex.exp_add]
    have hexp_eq : ((Real.pi : ℂ) / 4) * Complex.I +
        (((Real.log (-r) : ℝ) : ℂ) + ((Real.pi : ℂ) / 2) * Complex.I) * ((1 : ℂ) / 2) =
        (((Real.log (-r) / 2 : ℝ) : ℂ)) + ((Real.pi : ℂ) / 2) * Complex.I := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; congr 2; ring

theorem sqrtLower_ofReal_nonpos {r : ℝ} (hr : r ≤ 0) :
    sqrtLower (r : ℂ) = -((Real.sqrt (-r) : ℂ) * Complex.I) := by
  rcases eq_or_lt_of_le hr with rfl | hneg
  · simp [sqrtLower]
  · have hpos : 0 < -r := by linarith
    have hmul : Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    have hlog : Complex.log (((-r : ℝ) : ℂ) * (-Complex.I)) =
        ((Real.log (-r) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) * Complex.I := by
      have harg : (((-r : ℝ) : ℂ) * (-Complex.I)).arg = -(Real.pi / 2) := by
        rw [Complex.arg_real_mul _ hpos, Complex.arg_neg_I]
      have hnorm : ‖((-r : ℝ) : ℂ) * (-Complex.I)‖ = -r := by
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
      apply Complex.ext
      · rw [Complex.log_re, hnorm]; simp
      · rw [Complex.log_im, harg]; simp
    have hne : ((-r : ℝ) : ℂ) * (-Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (neg_ne_zero.mpr Complex.I_ne_zero)
    unfold sqrtLower
    rw [hmul, Complex.cpow_def_of_ne_zero hne, hlog, ← Complex.exp_add]
    have hexp_eq : -(((Real.pi : ℂ) / 4) * Complex.I) +
        (((Real.log (-r) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) * Complex.I) * ((1 : ℂ) / 2) =
        (((Real.log (-r) / 2 : ℝ) : ℂ)) + (-(((Real.pi : ℂ) / 2) * Complex.I)) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I,
      ← Complex.ofReal_exp, mul_neg]
    congr 2
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; congr 2; ring

theorem sqrtUpper_conj {w : ℂ} (hw : 0 ≤ w.im) :
    starRingEnd ℂ (sqrtUpper w) = sqrtLower (starRingEnd ℂ w) := by
  by_cases h0 : w = 0
  · subst h0; simp [sqrtUpper, sqrtLower]
  · set z := Complex.I * starRingEnd ℂ w
    have harg_ne : z.arg ≠ Real.pi := by
      have hre : 0 ≤ z.re := by simp [z, hw]
      rcases eq_or_lt_of_le hre with heq | hpos
      · have him_ne : z.im ≠ 0 := by
          intro h; apply h0; apply Complex.ext
          · simp only [z, Complex.I_mul_im, Complex.conj_re] at h; exact h
          · simp [z] at heq; exact heq.symm
        intro hpi; have hs := Complex.sin_arg z
        rw [hpi, Real.sin_pi] at hs
        have hne : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by simp [h0])
        exact him_ne ((div_eq_zero_iff.mp hs.symm).resolve_right (norm_ne_zero_iff.mpr hne))
      · have := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
        linarith [Real.pi_pos]
    have hcc := Complex.cpow_conj z ((1 : ℂ) / 2) harg_ne
    have hcz : starRingEnd ℂ z = (-Complex.I) * w := by simp [z]
    have hc12 : starRingEnd ℂ ((1 : ℂ) / 2) = ((1 : ℂ) / 2) := by
      rw [map_div₀, map_one, map_ofNat]
    rw [hcz, hc12] at hcc
    unfold sqrtUpper sqrtLower
    rw [map_mul, ← Complex.exp_conj, ← hcc]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, mul_neg, z]

theorem sqrtLower_conj {w : ℂ} (hw : w.im ≤ 0) :
    starRingEnd ℂ (sqrtLower w) = sqrtUpper (starRingEnd ℂ w) := by
  have h1 := sqrtUpper_conj (w := starRingEnd ℂ w) (by simp [hw])
  have h2 := congrArg (starRingEnd ℂ) h1
  simpa using h2.symm

/-! ### 3. The Four Closed-Rectangle Branches `sD1..sD4` and Rationalized `brect` -/

/-- Branch of `√Δ(z, s)` continuous on closed Rectangle 1 (`v ∈ [-π, -θ]`). -/
noncomputable def sD1 (σ : ℝ) (z : ℂ) : ℂ :=
  (1 - z / fzc σ) ^ ((1 : ℂ) / 2) *
  sqrtUpper (1 - z / starRingEnd ℂ (fzc σ)) *
  sqrtUpper (1 - z / (fr1 σ : ℂ)) *
  sqrtUpper (1 - z / (fr2 σ : ℂ))

/-- Branch of `√Δ(z, s)` continuous on closed Rectangle 2 (`v ∈ [-θ, 0]`). -/
noncomputable def sD2 (σ : ℝ) (z : ℂ) : ℂ :=
  (1 - z / fzc σ) ^ ((1 : ℂ) / 2) *
  sqrtLower (1 - z / starRingEnd ℂ (fzc σ)) *
  sqrtUpper (1 - z / (fr1 σ : ℂ)) *
  sqrtUpper (1 - z / (fr2 σ : ℂ))

/-- Branch of `√Δ(z, s)` continuous on closed Rectangle 3 (`v ∈ [0, θ]`). -/
noncomputable def sD3 (σ : ℝ) (z : ℂ) : ℂ :=
  sqrtUpper (1 - z / fzc σ) *
  (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) *
  sqrtLower (1 - z / (fr1 σ : ℂ)) *
  sqrtLower (1 - z / (fr2 σ : ℂ))

/-- Branch of `√Δ(z, s)` continuous on closed Rectangle 4 (`v ∈ [θ, π]`). -/
noncomputable def sD4 (σ : ℝ) (z : ℂ) : ℂ :=
  sqrtLower (1 - z / fzc σ) *
  (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) *
  sqrtLower (1 - z / (fr1 σ : ℂ)) *
  sqrtLower (1 - z / (fr2 σ : ℂ))

/-- Analytic continuation of `B(-u(σ), z)` with removable singularity filled at `z = 1/s`. -/
noncomputable def brect (SD : ℂ → ℂ) (σ : ℝ) (z : ℂ) : ℂ :=
  if z = (((fs σ)⁻¹ : ℝ) : ℂ) then (fs σ : ℂ) / (fu σ : ℂ)
  else (SD z - plin z (fs σ)) / (2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z))

theorem Delta_eq_four_div (σ : ℝ) (z : ℂ) :
    delta z (fs σ) =
      (1 - z / fzc σ) * (1 - z / starRingEnd ℂ (fzc σ)) *
      (1 - z / (fr1 σ : ℂ)) * (1 - z / (fr2 σ : ℂ)) := by
  unfold delta
  rw [Delta_eq_prod_inv σ z]
  have h1 : z / fzc σ = z * fzcInv σ := by unfold fzc; rw [div_eq_mul_inv, inv_inv]
  have h2 : z / starRingEnd ℂ (fzc σ) = z * starRingEnd ℂ (fzcInv σ) := by
    unfold fzc; rw [div_eq_mul_inv, map_inv₀, inv_inv]
  have h3 : z / (fr1 σ : ℂ) = z * ((1 + fsu σ * (σ + fdr σ) : ℝ) : ℂ) := by
    unfold fr1; rw [div_eq_mul_inv, Complex.ofReal_inv, inv_inv]
  have h4 : z / (fr2 σ : ℂ) = z * ((1 + fsu σ * (σ - fdr σ) : ℝ) : ℂ) := by
    unfold fr2; rw [div_eq_mul_inv, Complex.ofReal_inv, inv_inv]
  rw [h1, h2, h3, h4]

theorem SD1_sq (σ : ℝ) (z : ℂ) : (sD1 σ z) ^ 2 = delta z (fs σ) := by
  unfold sD1; rw [mul_pow, mul_pow, mul_pow, cpow_half_sq, sqrtUpper_sq, sqrtUpper_sq, sqrtUpper_sq,
    Delta_eq_four_div]

theorem SD2_sq (σ : ℝ) (z : ℂ) : (sD2 σ z) ^ 2 = delta z (fs σ) := by
  unfold sD2; rw [mul_pow, mul_pow, mul_pow, cpow_half_sq, sqrtLower_sq, sqrtUpper_sq, sqrtUpper_sq,
    Delta_eq_four_div]

theorem SD3_sq (σ : ℝ) (z : ℂ) : (sD3 σ z) ^ 2 = delta z (fs σ) := by
  unfold sD3; rw [mul_pow, mul_pow, mul_pow, sqrtUpper_sq, cpow_half_sq, sqrtLower_sq, sqrtLower_sq,
    Delta_eq_four_div]

theorem SD4_sq (σ : ℝ) (z : ℂ) : (sD4 σ z) ^ 2 = delta z (fs σ) := by
  unfold sD4; rw [mul_pow, mul_pow, mul_pow, sqrtLower_sq, cpow_half_sq, sqrtLower_sq, sqrtLower_sq,
    Delta_eq_four_div]

/-! ### 4. Small-Disk Agreement with `b132GF` & Inner-Circle Fourier Extraction -/

/-- Principal product `sD0` on the open disk `‖z‖ < fR σ`. -/
noncomputable def sD0 (σ : ℝ) (z : ℂ) : ℂ :=
  (1 - z / fzc σ) ^ ((1 : ℂ) / 2) *
  (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2) *
  (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2) *
  (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2)

theorem one_sub_div_re_pos {z a : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    0 < (1 - z / a).re := by
  have h1 : ‖z / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]; exact hz
  have h2 : (z / a).re ≤ ‖z / a‖ := Complex.re_le_norm (z / a)
  simp only [Complex.sub_re, Complex.one_re]; linarith

theorem SD_eq_SD0_of_norm_lt {σ : ℝ} {z : ℂ} (hz : ‖z‖ < fR σ) :
    sD1 σ z = sD0 σ z ∧ sD2 σ z = sD0 σ z ∧ sD3 σ z = sD0 σ z ∧ sD4 σ z = sD0 σ z := by
  have hR1 : fR σ < fr1 σ := fR_lt_fr1 σ
  have hR2 : fR σ < fr2 σ := lt_trans hR1 (fr1_lt_fr2 σ)
  have hp : 0 < (1 - z / fzc σ).re := one_sub_div_re_pos (fzc_ne_zero σ) hz
  have hm : 0 < (1 - z / starRingEnd ℂ (fzc σ)).re := by
    refine one_sub_div_re_pos (by simp [fzc_ne_zero σ]) ?_
    simpa [fR] using hz
  have h1 : 0 < (1 - z / (fr1 σ : ℂ)).re := by
    refine one_sub_div_re_pos (Complex.ofReal_ne_zero.mpr (fr1_pos σ).ne') ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fr1_pos σ)]; linarith
  have h2 : 0 < (1 - z / (fr2 σ : ℂ)).re := by
    refine one_sub_div_re_pos (Complex.ofReal_ne_zero.mpr (fr2_pos σ).ne') ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fr2_pos σ)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sD1 sD0
    rw [sqrtUpper_eq_cpow_of_re_pos hm, sqrtUpper_eq_cpow_of_re_pos h1, sqrtUpper_eq_cpow_of_re_pos
      h2]
  · unfold sD2 sD0
    rw [sqrtLower_eq_cpow_of_re_pos hm, sqrtUpper_eq_cpow_of_re_pos h1, sqrtUpper_eq_cpow_of_re_pos
      h2]
  · unfold sD3 sD0
    rw [sqrtUpper_eq_cpow_of_re_pos hp, sqrtLower_eq_cpow_of_re_pos h1, sqrtLower_eq_cpow_of_re_pos
      h2]
  · unfold sD4 sD0
    rw [sqrtLower_eq_cpow_of_re_pos hp, sqrtLower_eq_cpow_of_re_pos h1, sqrtLower_eq_cpow_of_re_pos
      h2]

theorem exists_Brect_eq_B132GF (σ : ℝ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < fR σ ∧ r₁ < (4 * fs σ)⁻¹ ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r₁ →
        brect (sD1 σ) σ z = b132GF (fu σ) z ∧
        brect (sD2 σ) σ z = b132GF (fu σ) z ∧
        brect (sD3 σ) σ z = b132GF (fu σ) z ∧
        brect (sD4 σ) σ z = b132GF (fu σ) z := by
  have hcont_SD0 : ContinuousAt (sD0 σ) 0 := by
    unfold sD0
    have hc1 : ContinuousAt (fun z : ℂ => (1 - z / fzc σ) ^ ((1 : ℂ) / 2)) 0 :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)).comp
        (continuousAt_const.sub (continuousAt_id.div_const _))
    have hc2 : ContinuousAt (fun z : ℂ => (1 - z / starRingEnd ℂ (fzc σ)) ^ ((1 : ℂ) / 2)) 0 :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)).comp
        (continuousAt_const.sub (continuousAt_id.div_const _))
    have hc3 : ContinuousAt (fun z : ℂ => (1 - z / (fr1 σ : ℂ)) ^ ((1 : ℂ) / 2)) 0 :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)).comp
        (continuousAt_const.sub (continuousAt_id.div_const _))
    have hc4 : ContinuousAt (fun z : ℂ => (1 - z / (fr2 σ : ℂ)) ^ ((1 : ℂ) / 2)) 0 :=
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)).comp
        (continuousAt_const.sub (continuousAt_id.div_const _))
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have hSD0_0 : sD0 σ 0 = 1 := by unfold sD0; simp
  rcases Metric.continuousAt_iff.mp hcont_SD0 (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
  set K : ℝ := 8 * fu σ + 4 * fs σ + fs σ * (2 * fs σ - 1) + 1
  have hK1 : 1 ≤ K := by have := fs_gt_one σ; have := fu_pos σ; dsimp only [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  set r₁ := min (min (fR σ / 2) ((8 * fs σ)⁻¹)) (min δ (1 / (4 * K)))
  have hr₁_pos : 0 < r₁ := by
    refine lt_min (lt_min (div_pos (fR_pos σ) (by norm_num)) (inv_pos.mpr (by linarith [fs_pos σ])))
      (lt_min hδ_pos (div_pos one_pos (by linarith)))
  have hr₁_R : r₁ < fR σ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by
    linarith [fR_pos σ])
  have hr₁_4s : r₁ < (4 * fs σ)⁻¹ := by
    have h1 : r₁ ≤ (8 * fs σ)⁻¹ := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 : (8 * fs σ)⁻¹ < (4 * fs σ)⁻¹ :=
      inv_strictAnti₀ (by linarith [fs_pos σ]) (by linarith [fs_pos σ])
    exact lt_of_le_of_lt h1 h2
  refine ⟨r₁, hr₁_pos, hr₁_R, hr₁_4s, fun z hz0 hz => ?_⟩
  have hz_R : ‖z‖ < fR σ := lt_trans hz hr₁_R
  have hz_4s : ‖z‖ < (4 * (1 + fu σ))⁻¹ := by
    have : fs σ = 1 + fu σ := rfl; rw [← this]; exact lt_trans hz hr₁_4s
  have hz_8s : ‖z‖ ≤ (8 * fs σ)⁻¹ := le_trans hz.le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hz_δ : ‖z‖ < δ := lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_left _ _))
  have hz_K : ‖z‖ < 1 / (4 * K) := lt_of_lt_of_le hz (le_trans (min_le_right _ _) (min_le_right _
    _))
  have hz_lt1 : ‖z‖ < 1 := lt_trans hz_K (by rw [div_lt_one (by linarith)]; linarith)
  have hSD_all := SD_eq_SD0_of_norm_lt hz_R
  have hB_norm_le : ‖b132GF (fu σ) z‖ ≤ 2 := by
    unfold b132GF
    have hsum := b132GF_summable_norm (fu_pos σ) hz_4s
    have hle_geo : ∀ n : ℕ, ‖b132C (fu σ) n * z ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      rw [b132C, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_B132_eval_neg_le (fu_pos σ) n
      have h2 : (4 * (1 + fu σ)) * ‖z‖ ≤ 1 / 2 := by
        have hs : fs σ = 1 + fu σ := rfl; rw [← hs]
        have hmul := mul_le_mul_of_nonneg_left hz_8s (by linarith [fs_pos σ] : 0 ≤ 4 * fs σ)
        have hEq : 4 * fs σ * (8 * fs σ)⁻¹ = 1 / 2 := by have := (fs_pos σ).ne'; field_simp; ring
        linarith
      calc |(b132 n).eval (-fu σ)| * ‖z‖ ^ n ≤ (4 * (1 + fu σ)) ^ n * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) n)
        _ = (4 * (1 + fu σ) * ‖z‖) ^ n := (mul_pow _ _ n).symm
        _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith [fu_pos σ]) (norm_nonneg
          z)) h2 n
    have htsum_le := (hsum.tsum_le_tsum hle_geo (summable_geometric_of_lt_one (by norm_num) (by
      norm_num)))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum_le
    calc ‖∑' n, b132C (fu σ) n * z ^ n‖ ≤ ∑' n, ‖b132C (fu σ) n * z ^ n‖ :=
        norm_tsum_le_tsum_norm hsum
      _ ≤ (1 - 1 / 2 : ℝ)⁻¹ := htsum_le
      _ = 2 := by norm_num
  set L : ℂ := 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * b132GF (fu σ) z + plin z (fs σ)
  have hL_sq : L ^ 2 = (sD0 σ z) ^ 2 := by
    have hq := b132GF_quadratic (fu_pos σ) hz_4s
    dsimp only at hq
    have hfsC : (1 : ℂ) + (fu σ : ℂ) = (fs σ : ℂ) := by unfold fs; push_cast; rfl
    rw [hfsC] at hq
    have hD := delta_sub_plin_sq z (fs σ)
    have hsm1 : (fs σ : ℂ) - 1 = (fu σ : ℂ) := by unfold fs; push_cast; ring
    rw [hsm1] at hD
    rw [← hSD_all.1, SD1_sq]
    dsimp only [L]
    linear_combination 4 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * hq - hD
  have hSD0_near : ‖sD0 σ z - 1‖ < 1 / 2 := by
    have h1 := hδ (by simpa [dist_zero_right] using hz_δ)
    rwa [hSD0_0, Complex.dist_eq] at h1
  have hL_near : ‖L - 1‖ < 1 / 2 := by
    have h1sz : ‖1 - (fs σ : ℂ) * z‖ ≤ 2 := by
      have hsz : ‖(fs σ : ℂ) * z‖ ≤ 1 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fs_pos σ)]
        have hmul := mul_le_mul_of_nonneg_left hz_8s (fs_pos σ).le
        have hEq : fs σ * (8 * fs σ)⁻¹ = 1 / 8 := by have := (fs_pos σ).ne'; field_simp
        linarith
      calc ‖1 - (fs σ : ℂ) * z‖ ≤ ‖(1 : ℂ)‖ + ‖(fs σ : ℂ) * z‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 8 := by rw [norm_one]; linarith
        _ ≤ 2 := by norm_num
    have hPsub : ‖plin z (fs σ) - 1‖ ≤ (2 * fs σ + fs σ * (2 * fs σ - 1)) * ‖z‖ := by
      have hEq : plin z (fs σ) - 1 = (-2 * (fs σ : ℂ) + (fs σ : ℂ) * (2 * (fs σ : ℂ) - 1) * z) * z
        := by
        unfold plin; ring
      rw [hEq, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      have h2s : 0 < 2 * fs σ - 1 := by linarith [fs_gt_one σ]
      have hcoeff : ‖(fs σ : ℂ) * (2 * (fs σ : ℂ) - 1)‖ = fs σ * (2 * fs σ - 1) := by
        have : (fs σ : ℂ) * (2 * (fs σ : ℂ) - 1) = ((fs σ * (2 * fs σ - 1) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (fs_pos σ) h2s)]
      calc ‖-2 * (fs σ : ℂ) + (fs σ : ℂ) * (2 * (fs σ : ℂ) - 1) * z‖
          ≤ ‖-2 * (fs σ : ℂ)‖ + ‖(fs σ : ℂ) * (2 * (fs σ : ℂ) - 1) * z‖ := norm_add_le _ _
        _ = 2 * fs σ + fs σ * (2 * fs σ - 1) * ‖z‖ := by
            rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (fs_pos σ), norm_mul, hcoeff]
        _ ≤ 2 * fs σ + fs σ * (2 * fs σ - 1) := by nlinarith [mul_pos (fs_pos σ) h2s]
    have hterm1 : ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * b132GF (fu σ) z‖ ≤ 8 * fu σ * ‖z‖ :=
      by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (fu_pos σ)]
      have hnn1 : 0 ≤ 2 * fu σ * ‖z‖ := mul_nonneg (by linarith [fu_pos σ]) (norm_nonneg z)
      have h1 : 2 * fu σ * ‖z‖ * ‖1 - (fs σ : ℂ) * z‖ * ‖b132GF (fu σ) z‖ ≤
          2 * fu σ * ‖z‖ * 2 * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1sz hnn1) hB_norm_le (norm_nonneg _)
          (mul_nonneg hnn1 (by norm_num))
      linarith
    have hLsub : L - 1 = 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * b132GF (fu σ) z + (plin z (fs
      σ) - 1) := by
      dsimp only [L]; ring
    rw [hLsub]
    calc ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * b132GF (fu σ) z + (plin z (fs σ) - 1)‖
        ≤ ‖2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) * b132GF (fu σ) z‖ + ‖plin z (fs σ) - 1‖ :=
          norm_add_le _ _
      _ ≤ (8 * fu σ + (2 * fs σ + fs σ * (2 * fs σ - 1))) * ‖z‖ := by linarith
      _ ≤ K * ‖z‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
          dsimp only [K]; linarith [fs_pos σ]
      _ < K * (1 / (4 * K)) := mul_lt_mul_of_pos_left hz_K hK_pos
      _ = 1 / 4 := by field_simp [hK_pos.ne']
      _ < 1 / 2 := by norm_num
  have hL_eq : L = sD0 σ z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hL_sq with h | h
    · exact h
    · exfalso
      have h2 : (2 : ℝ) ≤ ‖L - 1‖ + ‖sD0 σ z - 1‖ := by
        have hEq : (2 : ℂ) = -(L - 1) - (sD0 σ z - 1) := by rw [h]; ring
        have hn2 : (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
        rw [hn2, hEq]
        calc ‖-(L - 1) - (sD0 σ z - 1)‖ ≤ ‖-(L - 1)‖ + ‖sD0 σ z - 1‖ := norm_sub_le _ _
          _ = ‖L - 1‖ + ‖sD0 σ z - 1‖ := by rw [norm_neg]
      linarith
  have hz_ne_invs : z ≠ (((fs σ)⁻¹ : ℝ) : ℂ) := by
    intro h
    rw [h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (fs_pos σ))] at hz_8s
    have hmul := mul_le_mul_of_nonneg_left hz_8s (fs_pos σ).le
    have h1 : fs σ * (fs σ)⁻¹ = 1 := mul_inv_cancel₀ (fs_pos σ).ne'
    have h2 : fs σ * (8 * fs σ)⁻¹ = 1 / 8 := by have := (fs_pos σ).ne'; field_simp
    linarith
  have hden_ne : 2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z) ≠ 0 := by
    have h1 : z ≠ 0 := norm_pos_iff.mp hz0
    have h2 : 1 - (fs σ : ℂ) * z ≠ 0 := by
      intro h; apply hz_ne_invs
      have hsC : (fs σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fs_pos σ).ne'
      rw [Complex.ofReal_inv]
      have : (fs σ : ℂ) * z = 1 := sub_eq_zero.mp h |>.symm
      calc z = (fs σ : ℂ)⁻¹ * ((fs σ : ℂ) * z) := by rw [← mul_assoc, inv_mul_cancel₀ hsC, one_mul]
        _ = (fs σ : ℂ)⁻¹ := by rw [this, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (fu_pos
      σ).ne')) h1) h2
  have hmain : (sD0 σ z - plin z (fs σ)) / (2 * (fu σ : ℂ) * z * (1 - (fs σ : ℂ) * z)) = b132GF (fu
    σ) z := by
    rw [div_eq_iff hden_ne]; dsimp only [L] at hL_eq; linear_combination -hL_eq
  unfold brect
  simp only [hz_ne_invs, ↓reduceIte, hSD_all.1, hSD_all.2.1, hSD_all.2.2.1, hSD_all.2.2.2, hmain,
    and_self]

private theorem integral_exp_int_mul_I (m : ℤ) :
    ∫ v in (-Real.pi)..Real.pi, Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, mul_one, Complex.real_smul]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    have hmI : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun v => Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv : ∀ v ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I)) v := by
      intro v _
      have hlin : HasDerivAt (fun x : ℝ => ((m : ℂ) * (x : ℂ)) * Complex.I) ((m : ℂ) * Complex.I) v
        := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul (m : ℂ)).mul_const Complex.I
        simpa using h2
      have hexp := (Complex.hasDerivAt_exp _).comp v hlin
      have hdiv := hexp.div_const ((m : ℂ) * Complex.I)
      have hEq : Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I) * ((m : ℂ) * Complex.I) /
          ((m : ℂ) * Complex.I) = Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I) :=
        mul_div_cancel_right₀ _ hmI
      exact hdiv.congr_deriv hEq
    have hint : IntervalIntegrable (fun v : ℝ => Complex.exp (((m : ℂ) * (v : ℂ)) * Complex.I))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hper : Complex.exp (((m : ℂ) * (Real.pi : ℂ)) * Complex.I) =
        Complex.exp (((m : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I) := by
      have hdiff : ((m : ℂ) * (Real.pi : ℂ)) * Complex.I =
          ((m : ℂ) * ((-Real.pi : ℝ) : ℂ)) * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

theorem inner_circle_integral (σ : ℝ) (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < (4 * fs σ)⁻¹) :
    ∫ v in (-Real.pi)..Real.pi,
      b132GF (fu σ) (Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) *
        Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * b132C (fu σ) n := by
  let F : ℕ → ℝ → ℂ := fun k v =>
    b132C (fu σ) k * (Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) ^ k *
      Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I))
  let bound : ℕ → ℝ → ℝ := fun k _ => (4 * fs σ * ε) ^ k * ε ^ (-(n : ℤ))
  have hnorm_z : ∀ v : ℝ, ‖Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)‖ = ε := by
    intro v
    have hre : ((Real.log ε : ℂ) + (v : ℂ) * Complex.I).re = Real.log ε := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [Complex.norm_exp, hre, Real.exp_log hε0]
  have hnorm_en : ∀ v : ℝ, ‖Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I))‖ =
      ε ^ (-(n : ℤ)) := by
    intro v
    rw [Complex.norm_exp]
    have hre : (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)).re = -(n : ℝ) * Real.log ε :=
      by
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
        Complex.natCast_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
      ring
    rw [hre, show -(n : ℝ) * Real.log ε = Real.log ε * (((-(n : ℤ) : ℤ) : ℝ)) by push_cast; ring,
      ← Real.rpow_def_of_pos hε0, Real.rpow_intCast]
  have hlt1 : 4 * fs σ * ε < 1 := by
    have hpos : 0 < 4 * fs σ := by linarith [fs_pos σ]
    have := mul_lt_mul_of_pos_left hε hpos
    rwa [mul_inv_cancel₀ hpos.ne'] at this
  have hsum_bound : Summable (fun k : ℕ => (4 * fs σ * ε) ^ k * ε ^ (-(n : ℤ))) :=
    (summable_geometric_of_lt_one (mul_nonneg (by linarith [fs_pos σ]) hε0.le) hlt1).mul_right _
  have hhas : HasSum (fun k => ∫ v in (-Real.pi)..Real.pi, F k v)
      (∫ v in (-Real.pi)..Real.pi,
        b132GF (fu σ) (Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) *
          Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_ ?_
    · intro k
      have hc : Continuous (F k) := by
        dsimp only [F]
        have he : Continuous (fun v : ℝ => Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (continuous_const.add (Complex.continuous_ofReal.mul
            continuous_const))
        have he2 : Continuous (fun v : ℝ => Complex.exp (-(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) *
          Complex.I))) :=
          Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)))
        exact (continuous_const.mul (he.pow k)).mul he2
      exact hc.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun v _ => ?_
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, norm_pow, hnorm_z v, hnorm_en v, b132C, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      have hle := abs_B132_eval_neg_le (fu_pos σ) k
      have hs : fs σ = 1 + fu σ := rfl
      rw [← hs] at hle
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (pow_nonneg hε0.le k)) (zpow_nonneg hε0.le _)
    · exact Filter.Eventually.of_forall fun _ _ => hsum_bound
    · exact (continuous_const : Continuous (fun _ : ℝ => ∑' k, (4 * fs σ * ε) ^ k * ε ^ (-(n :
      ℤ)))).intervalIntegrable (-Real.pi) Real.pi
    · refine Filter.Eventually.of_forall fun v _ => ?_
      have hz_lt : ‖Complex.exp ((Real.log ε : ℂ) + (v : ℂ) * Complex.I)‖ < (4 * (1 + fu σ))⁻¹ := by
        rw [hnorm_z v]; exact hε
      have hsum := (b132GF_summable_norm (fu_pos σ) hz_lt).of_norm.hasSum
      exact hsum.mul_right _
  have hterm : ∀ k : ℕ, ∫ v in (-Real.pi)..Real.pi, F k v =
      if k = n then ((2 * Real.pi : ℝ) : ℂ) * b132C (fu σ) n else 0 := by
    intro k
    have hF_eq : ∀ v : ℝ, F k v =
        (b132C (fu σ) k * ((ε ^ ((k : ℤ) - (n : ℤ)) : ℝ) : ℂ)) *
          Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (v : ℂ) * Complex.I) := by
      intro v
      dsimp only [F]
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      have harg : (k : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I) +
          -(n : ℂ) * ((Real.log ε : ℂ) + (v : ℂ) * Complex.I) =
          (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (Real.log ε : ℂ) +
            (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (v : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, ← mul_assoc]
      congr 2
      have hzpow : Complex.exp ((((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (Real.log ε : ℂ)) =
          ((ε ^ ((k : ℤ) - (n : ℤ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
        congr 1; rw [mul_comm, ← Real.rpow_def_of_pos hε0, Real.rpow_intCast]
      rw [hzpow]
    simp_rw [hF_eq]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I ((k : ℤ) - (n : ℤ))]
    by_cases hkn : k = n
    · subst hkn; simp; ring
    · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by lia
      simp [hkn, hne]
  have hsum_single : HasSum (fun k => ∫ v in (-Real.pi)..Real.pi, F k v)
      (((2 * Real.pi : ℝ) : ℂ) * b132C (fu σ) n) := by
    simp_rw [hterm]
    exact hasSum_ite_eq n (((2 * Real.pi : ℝ) : ℂ) * b132C (fu σ) n)
  exact hhas.unique hsum_single

end RealRooted.BigDescents132.Lee
