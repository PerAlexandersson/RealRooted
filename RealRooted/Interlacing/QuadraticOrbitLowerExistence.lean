/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitLowerSolution
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import all RealRooted.Interlacing.QuadraticOrbitDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of the lower-half-plane solution of `φ(u) = t`

For `ρ > 2` let `φ = quadraticOrbitComplexInverse ρ` be the complex analytic inverse
`φ(u) = q(u) H(u)` of the moment series of the quadratic differential orbit (RealRooted issue
#2114, §3), `q(u) = 1 - ρ u + u²`, `H(u) = (log (1 - u / r₊) - log (1 - u / r₋)) / κ`,
`κ = √(ρ² - 4)`, `r_± = (ρ ± κ) / 2`.  `QuadraticOrbitLowerSolution` shows that `φ(u) = t` has at
most one solution with `Im u < 0` for every `t > 0`, and obtains its existence for `t > 1 / b(ρ)`
from a weak limit of the empirical root measures.  This file proves the existence directly,
without any measure:

* `exists_quadraticOrbitComplexInverse_eq`: for `t > 1 / b(ρ)` there is `u` with `Im u < 0` and
  `φ(u) = t`;
* `quadraticOrbitLowerRoot_spec_of_lt`, `quadraticOrbitLowerRoot_inv_spec`: hence the lower root
  `u(t) = quadraticOrbitLowerRoot ρ t` satisfies `Im u(t) < 0` and `φ(u(t)) = t` for all
  `t > 1 / b(ρ)`, in particular for `t = 1 / y`, `0 < y < b(ρ)`, unconditionally.  So the
  boundary value `G(y + i0) = u(1 / y)` of the Cauchy transform and the density
  `-(1 / π) Im u(1 / y)` on `(0, b(ρ))` are canonical functions of `ρ` alone.

## Proof

Write `K = r₊²`, so that `r₋² = 1 / K`.  By the computation of `QuadraticOrbitLowerSolution` the
lower solutions correspond to the solutions `(α, m)`, `0 < m < π`, of
`κ m = t (K e^α - e^{-α} / K) sin m` and `κ α = t ((K e^α + e^{-α} / K) cos m - 2)`, through
`ζ = α - i m`, `S = e^ζ`, `u = (1 - κ / (r₊ S - r₋)) / r₊` (`exists_of_system`).  The first
equation determines `α` from `m`: with `D(m) = κ / (t sinc m)` and `E = (D + √(D² + 4)) / 2`
(so `E - 1 / E = D`) put `α = log (E / K)`.  The second equation becomes `f(m) = 0` with
`f(m) = t ((E + 1 / E) cos m - 2) - κ log (E / K)`, a continuous function on `[0, π)`.

* As `m → π`, `D → ∞` and `cos m → -1`, so `f(m) → -∞`; explicitly `f(π - s) < 0` for
  `s = κ / (|C| + κ)` with `C = -2 t - κ log (κ / (t K))`.
* At `m = 0`, `D = κ / t`.  With `w' = (E + 1) / (E - 1)` one finds `t = κ (w'² - 1) / (4 w')`
  and `f(0) = 2 κ (arcosh (ρ / 2) - F(w'))`, `F(v) = arccoth v - 1 / (2 v)`.  Since
  `1 / b(ρ) = κ (w² - 1) / (4 w)` with `F(w) = arcosh (ρ / 2)`, `t > 1 / b(ρ)` gives `w' > w`, and
  `F` is strictly decreasing, so `f(0) > 0`.

The intermediate value theorem gives `m ∈ (0, π)` with `f(m) = 0`.  The real facts on `w`, `F` and
the logarithmic primitive are the private API of `QuadraticOrbitEndpoint`,
`QuadraticOrbitFullSupport` and `QuadraticOrbitDensity`, imported with `import all`.
-/

public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace RealRooted

/-! ### From a solution of the real system to a lower solution -/

/-- **A solution of the real system gives a lower solution of `φ(u) = t`.**  Given `α` and
`0 < m < π` with `κ α = t ((r₊² e^α + r₋² e^{-α}) cos m - 2)` and
`κ m = t (r₊² e^α - r₋² e^{-α}) sin m`, the point `u = (1 - κ / (r₊ S - r₋)) / r₊`,
`S = e^{α - i m}`, has `Im u < 0` and `q(u) log ((1 - u / r₊) / (1 - u / r₋)) / κ = t`. -/
private lemma system_algebra {κ rp rm t α m : ℝ} (hκ : κ = rp - rm) (hpm : rm * rp = 1)
    (hrp : 0 < rp) (hκ0 : 0 < κ) (hm : m ∈ Ioo 0 π)
    (hre : κ * α = t * ((rp ^ 2 * Real.exp α + rm ^ 2 * Real.exp (-α)) * Real.cos m - 2))
    (him : κ * m = t * ((rp ^ 2 * Real.exp α - rm ^ 2 * Real.exp (-α)) * Real.sin m)) :
    ∃ u : ℂ, u.im < 0 ∧ (1 - ((rp + rm : ℝ) : ℂ) * u + u ^ 2) *
      (log ((1 - u / (rp : ℂ)) / (1 - u / (rm : ℂ))) / (κ : ℂ)) = t := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = (α : ℂ) - (m : ℂ) * I := ⟨_, rfl⟩
  have hζre : ζ.re = α := by simp [hζ]
  have hζim : ζ.im = -m := by simp [hζ]
  obtain ⟨S, hS⟩ : ∃ S, S = exp ζ := ⟨_, rfl⟩
  have hS0 : S ≠ 0 := hS ▸ exp_ne_zero ζ
  have hSim : S.im < 0 := by
    rw [hS, exp_im, hζre, hζim, Real.sin_neg]
    exact mul_neg_of_pos_of_neg (Real.exp_pos α) (neg_neg_of_pos hsin)
  obtain ⟨W, hW⟩ : ∃ W : ℂ, W = (rp : ℂ) * S - rm := ⟨_, rfl⟩
  have hWim : W.im < 0 := by
    rw [hW, sub_im, im_ofReal_mul, ofReal_im, sub_zero]
    exact mul_neg_of_pos_of_neg hrp hSim
  have hW0 : W ≠ 0 := fun h => by rw [h, zero_im] at hWim; exact lt_irrefl _ hWim
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = (κ : ℂ) / W := ⟨_, rfl⟩
  have hBim : 0 < B.im := by
    rw [hB, div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub]
    exact neg_pos.2 (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ0 hWim)
      (normSq_pos.2 hW0))
  have hB0 : B ≠ 0 := fun h => by rw [h, zero_im] at hBim; exact lt_irrefl _ hBim
  have hrpC : (rp : ℂ) ≠ 0 := ofReal_ne_zero.2 hrp.ne'
  have hrmC : (rm : ℂ) ≠ 0 := ofReal_ne_zero.2 (fun h => by rw [h, zero_mul] at hpm; simp at hpm)
  have hpmC : (rm : ℂ) * rp = 1 := by exact_mod_cast hpm
  have hκC : (κ : ℂ) = rp - rm := by exact_mod_cast hκ
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (1 - B) / rp := ⟨_, rfl⟩
  have hurp : u * rp = 1 - B := by rw [hu, div_mul_cancel₀ _ hrpC]
  refine ⟨u, ?_, ?_⟩
  · rw [hu, div_ofReal_im, sub_im, one_im, zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hBim) hrp
  have hBW : B * W = κ := by rw [hB, div_mul_cancel₀ _ hW0]
  have hrpinv : (rp : ℂ)⁻¹ = rm := inv_eq_of_mul_eq_one_left hpmC
  have hrminv : (rm : ℂ)⁻¹ = rp := inv_eq_of_mul_eq_one_right hpmC
  -- `1 - u / r₋ = B` and `1 - u / r₊ = S B`
  have h2 : 1 - u / (rm : ℂ) = B := by rw [div_eq_mul_inv, hrminv, hurp]; ring
  have h1 : 1 - u / (rp : ℂ) = S * B := by
    rw [div_eq_mul_inv, hrpinv]
    have key : (1 - u * rm - S * B) * W = 0 := by
      rw [hW] at hBW ⊢
      linear_combination (rm ^ 2 - S) * hBW + (rm ^ 2 - S) * hκC + (rm - rm * S) * hpmC +
        (u * rm * (rp * S - rm)) * hpmC - rm ^ 2 * (rp * S - rm) * hurp
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hW0)
  have hlog : log ((1 - u / (rp : ℂ)) / (1 - u / (rm : ℂ))) = ζ := by
    rw [h1, h2, mul_div_cancel_right₀ _ hB0, hS]
    exact log_exp (by rw [hζim]; linarith [hm.2]) (by rw [hζim]; linarith [hm.1, Real.pi_pos])
  have hq : 1 - ((rp + rm : ℝ) : ℂ) * u + u ^ 2 = S * B * B := by
    rw [← h1, ← h2, div_eq_mul_inv, div_eq_mul_inv, hrpinv, hrminv]
    push_cast
    linear_combination (-u ^ 2) * hpmC
  -- `κ ζ = t (r₊² S - 2 + r₋² / S)`
  have hκζ' : (κ : ℂ) * ζ = (t : ℂ) * (((rp ^ 2 : ℝ) : ℂ) * S - 2 + ((rm ^ 2 : ℝ) : ℂ) * S⁻¹) := by
    rw [hS, ← exp_neg]
    apply Complex.ext
    · simp only [re_ofReal_mul, sub_re, add_re, exp_re, neg_re, neg_im, hζre, hζim,
        Real.cos_neg, re_ofNat]
      linear_combination hre
    · simp only [im_ofReal_mul, sub_im, add_im, exp_im, neg_re, neg_im, hζre, hζim,
        Real.sin_neg, im_ofNat]
      linear_combination -him
  have hκζ : (κ : ℂ) * ζ = t * (rp ^ 2 * S - 2 + rm ^ 2 * S⁻¹) := by
    rw [hκζ']
    push_cast
    ring
  have hSW : S * κ * ζ = t * W ^ 2 := by
    have hinv : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0
    rw [hW]
    linear_combination S * hκζ + t * rm ^ 2 * hinv + 2 * t * S * hpmC
  have hκC0 : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ0.ne'
  rw [hq, hlog, hB]
  field_simp
  linear_combination hSW


/-! ### The real system -/

/-- The positive root `E = (D + √(D² + 4)) / 2` of `E² - D E - 1 = 0`. -/
private def posRoot (D : ℝ) : ℝ := (D + √(D ^ 2 + 4)) / 2

private lemma continuous_posRoot : Continuous posRoot := by
  unfold posRoot
  fun_prop

private lemma posRoot_facts (D : ℝ) :
    0 < posRoot D ∧ posRoot D ^ 2 - D * posRoot D - 1 = 0 ∧ D ≤ posRoot D := by
  have hs : √(D ^ 2 + 4) ^ 2 = D ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hD : |D| < √(D ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  unfold posRoot
  refine ⟨?_, ?_, ?_⟩
  · linarith [neg_abs_le D]
  · linear_combination hs / 4
  · linarith [le_abs_self D]

/-- `E(m) = posRoot (κ / (t sinc m))`, the value of `r₊² e^α` determined by `m`. -/
private def lowerE (κ t m : ℝ) : ℝ := posRoot (κ / (t * Real.sinc m))

/-- `f(m) = t ((E + 1 / E) cos m - 2) - κ log (E / K)` with `E = lowerE κ t m`. -/
private def lowerF (κ t K m : ℝ) : ℝ :=
  t * ((lowerE κ t m + (lowerE κ t m)⁻¹) * Real.cos m - 2) - κ * Real.log (lowerE κ t m / K)

/-- `f` is continuous on `(-π, π)`. -/
private lemma continuousAt_lowerF {κ t K m : ℝ} (ht : 0 < t) (hK : 0 < K) (hm : |m| < π) :
    ContinuousAt (lowerF κ t K) m := by
  have hsc : ContinuousAt (fun m => κ / (t * Real.sinc m)) m :=
    continuousAt_const.div (continuousAt_const.mul Real.continuous_sinc.continuousAt)
      (mul_pos ht (Real.sinc_pos hm)).ne'
  have hE : ContinuousAt (lowerE κ t) m := continuous_posRoot.continuousAt.comp hsc
  have hE0 : lowerE κ t m ≠ 0 := (posRoot_facts _).1.ne'
  exact (continuousAt_const.mul (((hE.add (hE.inv₀ hE0)).mul
    Real.continuous_cos.continuousAt).sub continuousAt_const)).sub
    (continuousAt_const.mul ((hE.div_const K).log (div_ne_zero hE0 hK.ne')))

/-- `f(π - s) < 0` for a suitable `s ∈ (0, 1]`: as `m → π`, `f(m) → -∞`. -/
private lemma exists_lowerF_neg {κ t K : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hK : 0 < K) :
    ∃ s, 0 < s ∧ s ≤ 1 ∧ lowerF κ t K (π - s) < 0 := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, hC⟩ : ∃ C, C = -2 * t - κ * Real.log (κ / t / K) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = κ / (|C| + κ) := ⟨_, rfl⟩
  have hCa := le_abs_self C
  have hs0 : 0 < s := hs ▸ div_pos hκ (by positivity)
  have hs1 : s ≤ 1 := hs ▸ (div_le_one (by positivity)).2 (by linarith [abs_nonneg C])
  have hκs : κ / s = |C| + κ := by
    rw [hs]
    field_simp
  refine ⟨s, hs0, hs1, ?_⟩
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)
  have hsins : Real.sin s ≤ s := Real.sin_le hs0.le
  have hcos : 1 / 2 ≤ Real.cos s := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := s)]
  have hsinc : Real.sinc (π - s) = Real.sin s / (π - s) := by
    rw [Real.sinc_of_ne_zero (by linarith), Real.sin_pi_sub]
  obtain ⟨hE0, -, hDE⟩ := posRoot_facts (κ / (t * Real.sinc (π - s)))
  have hDeq : t * (κ / (t * Real.sinc (π - s))) = κ * (π - s) / Real.sin s := by
    rw [hsinc]
    field_simp
  unfold lowerF lowerE
  set D := κ / (t * Real.sinc (π - s))
  set E := posRoot D
  have hD0 : κ / t ≤ D := by
    rw [div_le_iff₀ ht, mul_comm, hDeq, le_div_iff₀ hsin]
    nlinarith
  have hκt : 0 < κ / t := div_pos hκ ht
  have hlog : Real.log (κ / t / K) ≤ Real.log (E / K) :=
    Real.log_le_log (div_pos hκt hK) (div_le_div_of_nonneg_right (hD0.trans hDE) hK.le)
  have hc : Real.cos (π - s) ≤ -1 / 2 := by
    rw [Real.cos_pi_sub]
    linarith
  have h1 : t * ((E + E⁻¹) * Real.cos (π - s)) ≤ -(t * D) / 2 := by
    have hEi : 0 < E⁻¹ := inv_pos.2 hE0
    have : (E + E⁻¹) * Real.cos (π - s) ≤ -D / 2 := by nlinarith
    nlinarith
  have h2 : κ / s ≤ t * D / 2 := by
    rw [hDeq]
    have e1 : κ / s ≤ κ / Real.sin s := div_le_div_of_nonneg_left hκ.le hsin hsins
    have e2 : κ * 2 / Real.sin s ≤ κ * (π - s) / Real.sin s :=
      div_le_div_of_nonneg_right (by nlinarith) hsin.le
    have e3 : κ * 2 / Real.sin s = 2 * (κ / Real.sin s) := by ring
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlog hκ.le
  have h4 : C < κ / s := by
    rw [hκs]
    linarith
  linarith

/-- **The real system has a solution** when `f(0) > 0`: there are `α` and `m ∈ (0, π)` with
`κ α = t ((K e^α + e^{-α} / K) cos m - 2)` and `κ m = t (K e^α - e^{-α} / K) sin m`. -/
private lemma exists_system {κ t K : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hK : 0 < K)
    (h0 : 0 < lowerF κ t K 0) :
    ∃ α m, m ∈ Ioo 0 π ∧
      κ * α = t * ((K * Real.exp α + K⁻¹ * Real.exp (-α)) * Real.cos m - 2) ∧
      κ * m = t * ((K * Real.exp α - K⁻¹ * Real.exp (-α)) * Real.sin m) := by
  have hpi := Real.pi_gt_three
  obtain ⟨s, hs0, hs1, hneg⟩ := exists_lowerF_neg hκ ht hK
  have hcont : ContinuousOn (lowerF κ t K) (Icc 0 (π - s)) := fun m hm =>
    (continuousAt_lowerF ht hK (by rw [abs_of_nonneg hm.1]; linarith [hm.2])).continuousWithinAt
  obtain ⟨m, hm, hfm⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hneg.le, h0.le⟩
  have hm0 : m ≠ 0 := fun h => by rw [h] at hfm; linarith
  have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0)
  have hmπ : m < π := by linarith [hm.2]
  obtain ⟨hE0, hEq, -⟩ := posRoot_facts (κ / (t * Real.sinc m))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hmpos hmπ
  have hsinc : Real.sinc m = Real.sin m / m := Real.sinc_of_ne_zero hm0
  unfold lowerF lowerE at hfm
  set E := posRoot (κ / (t * Real.sinc m))
  refine ⟨Real.log (E / K), m, ⟨hmpos, hmπ⟩, ?_, ?_⟩
  · have h1 : K * Real.exp (Real.log (E / K)) = E := by
      rw [Real.exp_log (div_pos hE0 hK)]
      field_simp
    have h2 : K⁻¹ * Real.exp (-Real.log (E / K)) = E⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hE0 hK)]
      field_simp
    rw [h1, h2]
    linarith
  · have h1 : K * Real.exp (Real.log (E / K)) = E := by
      rw [Real.exp_log (div_pos hE0 hK)]
      field_simp
    have h2 : K⁻¹ * Real.exp (-Real.log (E / K)) = E⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hE0 hK)]
      field_simp
    have hED : E - E⁻¹ = κ / (t * Real.sinc m) := by
      refine mul_left_cancel₀ hE0.ne' ?_
      rw [mul_sub, mul_inv_cancel₀ hE0.ne']
      linear_combination hEq
    rw [h1, h2, hED, hsinc]
    field_simp

/-! ### The value `f(0)` -/

/-- `1 / b(ρ) = κ (w - 1 / w) / 4 > 0` for `ρ > 2`. -/
private lemma endpoint_inv_eq {ρ : ℝ} (hρ : 2 < ρ) :
    (quadraticOrbitEndpoint ρ)⁻¹ =
      √(ρ ^ 2 - 4) * (quadraticOrbitEdgeParam ρ - (quadraticOrbitEdgeParam ρ)⁻¹) / 4 := by
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hw0 : quadraticOrbitEdgeParam ρ ≠ 0 := by linarith
  rw [quadraticOrbitEndpoint_of_two_lt hρ, inv_div]
  field_simp

/-- **`f(0) > 0` above the critical value.**  For `ρ > 2` and `t > 1 / b(ρ)`, with `κ = √(ρ² - 4)`
and `K = r₊²`, `f(0) = 2 κ (arcosh (ρ / 2) - F(w')) > 0`, where `w' > w(ρ)`. -/
private lemma lowerF_zero_pos {ρ t : ℝ} (hρ : 2 < ρ) (ht : (quadraticOrbitEndpoint ρ)⁻¹ < t) :
    0 < lowerF √(ρ ^ 2 - 4) t (((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2) 0 := by
  obtain ⟨hκ, hκsq, hκρ⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hFw := edgeF_edgeParam hρ
  have hη := logRatio_rho_div hρ
  have hτ := endpoint_inv_eq hρ
  have ht0 : 0 < t := (inv_pos.2 (quadraticOrbitEndpoint_pos hρ.le)).trans ht
  set κ := √(ρ ^ 2 - 4) with hκdef
  set w := quadraticOrbitEdgeParam ρ with hwdef
  unfold lowerF lowerE
  rw [Real.sinc_zero, mul_one, Real.cos_zero, mul_one]
  obtain ⟨hE0, hEq, -⟩ := posRoot_facts (κ / t)
  set E := posRoot (κ / t)
  have hE1 : 1 < E := by
    by_contra h
    push Not at h
    have : 0 < κ / t * E := by positivity
    nlinarith
  have hE2 : E ^ 2 - 1 ≠ 0 := by nlinarith
  have htE : t = κ * E / (E ^ 2 - 1) := by
    rw [eq_div_iff hE2]
    field_simp at hEq
    linear_combination hEq
  obtain ⟨w', hw'⟩ : ∃ w', w' = (E + 1) / (E - 1) := ⟨_, rfl⟩
  have hE1' : E - 1 ≠ 0 := by linarith
  have hw'1 : 1 < w' := by
    rw [hw', one_lt_div (by linarith)]
    linarith
  have hL : logRatio w' = Real.log E := by
    rw [logRatio_eq hw'1]
    congr 1
    rw [hw']
    field_simp
    ring
  have hlogK : Real.log (((ρ + κ) / 2) ^ 2) = 2 * Real.arcosh (ρ / 2) := by
    rw [← hη, logRatio_eq ((one_lt_div hκ).2 hκρ)]
    congr 1
    have hne : ρ - κ ≠ 0 := by linarith
    field_simp
    linear_combination (-1 : ℝ) * hκsq
  have hww : w < w' := by
    by_contra h
    push Not at h
    have hdiff : w' - w'⁻¹ = 4 * E / (E ^ 2 - 1) := by
      rw [hw']
      field_simp
      ring
    have e1 : w⁻¹ ≤ w'⁻¹ := inv_anti₀ (by linarith) h
    have e2 : t ≤ (quadraticOrbitEndpoint ρ)⁻¹ := by
      rw [hτ, htE]
      have : κ * E / (E ^ 2 - 1) = κ * (w' - w'⁻¹) / 4 := by
        rw [hdiff]
        ring
      rw [this]
      gcongr
    linarith
  have hF := strictAntiOn_edgeF hw1 hw'1 hww
  rw [hFw, edgeF] at hF
  have key : t * (E + E⁻¹ - 2) = κ / w' := by
    rw [htE, hw']
    field_simp
    ring
  rw [Real.log_div hE0.ne' (by positivity), hlogK, ← hL, key]
  have h3 := mul_lt_mul_of_pos_left hF hκ
  have h4 : κ / w' = 2 * (κ * (2 * w')⁻¹) := by
    field_simp
  linarith

/-! ### Existence -/

/-- **Existence of the lower solution (issue #2114, §§3–4).**  For `ρ > 2` and every real
`t > 1 / b(ρ)`, the equation `φ(u) = t`, `φ = quadraticOrbitComplexInverse ρ`, has a solution
with `Im u < 0`.  No limiting measure is used. -/
theorem exists_quadraticOrbitComplexInverse_eq {ρ t : ℝ} (hρ : 2 < ρ)
    (ht : (quadraticOrbitEndpoint ρ)⁻¹ < t) :
    ∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t := by
  obtain ⟨hm, hlt, hpm⟩ := rootFacts hρ
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  have ht0 : 0 < t := (inv_pos.2 (quadraticOrbitEndpoint_pos hρ.le)).trans ht
  obtain ⟨α, m, hm', hre, him⟩ :=
    exists_system hκ ht0 (pow_pos (hm.trans hlt) 2) (lowerF_zero_pos hρ ht)
  have hK : (((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2)⁻¹ = ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 := by
    rw [← inv_pow, inv_eq_of_mul_eq_one_left hpm]
  rw [hK] at hre him
  obtain ⟨u, hu, h⟩ := system_algebra (by ring) hpm (hm.trans hlt) hκ hm' hre him
  refine ⟨u, hu, ?_⟩
  have hρC : ((((ρ + √(ρ ^ 2 - 4)) / 2 + (ρ - √(ρ ^ 2 - 4)) / 2 : ℝ)) : ℂ) = ρ := by
    push_cast
    ring
  rw [hρC] at h
  rw [quadraticOrbitComplexInverse, logPrimitive_eq_log_div hρ hu, h]

/-- **The lower root is a genuine lower solution above the critical value.**  For `ρ > 2` and
`t > 1 / b(ρ)`, `u = quadraticOrbitLowerRoot ρ t` satisfies `Im u < 0` and `φ(u) = t`. -/
theorem quadraticOrbitLowerRoot_spec_of_lt {ρ t : ℝ} (hρ : 2 < ρ)
    (ht : (quadraticOrbitEndpoint ρ)⁻¹ < t) :
    (quadraticOrbitLowerRoot ρ t).im < 0 ∧
      quadraticOrbitComplexInverse ρ (quadraticOrbitLowerRoot ρ t) = t := by
  obtain ⟨u, hu, hφ⟩ := exists_quadraticOrbitComplexInverse_eq hρ ht
  have ht0 : 0 < t := (inv_pos.2 (quadraticOrbitEndpoint_pos hρ.le)).trans ht
  rw [quadraticOrbitLowerRoot_eq hρ ht0 hu hφ]
  exact ⟨hu, hφ⟩

/-- **The canonical boundary value on `(0, b(ρ))`.**  For `ρ > 2` and `0 < y < b(ρ)`, the lower
root `u = quadraticOrbitLowerRoot ρ (1 / y)` satisfies `Im u < 0` and `φ(u) = 1 / y`.  This is
`quadraticOrbitLowerRoot_spec` without the hypothesis that a measure with the limiting moments
exists. -/
theorem quadraticOrbitLowerRoot_inv_spec {ρ y : ℝ} (hρ : 2 < ρ) (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    (quadraticOrbitLowerRoot ρ y⁻¹).im < 0 ∧
      quadraticOrbitComplexInverse ρ (quadraticOrbitLowerRoot ρ y⁻¹) = (y : ℂ)⁻¹ := by
  rw [← ofReal_inv]
  exact quadraticOrbitLowerRoot_spec_of_lt hρ (inv_strictAnti₀ hy0 hyb)

end RealRooted
