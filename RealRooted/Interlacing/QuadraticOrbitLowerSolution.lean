/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitDensity
import all RealRooted.Interlacing.QuadraticOrbitDensity
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniqueness of the lower-half-plane solution of `φ(u) = t`

For `ρ > 2` let `φ = quadraticOrbitComplexInverse ρ` be the complex analytic inverse
`φ(u) = q(u) H(u)` of the moment series of the quadratic differential orbit (RealRooted issue
#2114, §3), with `q(u) = 1 - ρ u + u²` and `H(u) = (log (1 - u / r₊) - log (1 - u / r₋)) / κ`,
`κ = √(ρ² - 4)`, `r_± = (ρ ± κ) / 2`.  For `0 < y < b(ρ)` the boundary value `G(y + i0)` of the
Cauchy transform of the limiting root measure is a solution `u` of `φ(u) = 1 / y` with
`Im u < 0` (`exists_tendsto_cauchyTransform_of_quadraticOrbit`).  This file proves that this
solution is unique, so the density on `(0, b(ρ))` is determined by `φ` alone:

* `subsingleton_quadraticOrbitComplexInverse_eq`: for every real `t > 0` the equation
  `φ(u) = t` has at most one solution with `Im u < 0`;
* `quadraticOrbitLowerRoot`, `quadraticOrbitLowerRoot_eq`: that solution, as a function of `t`;
* `tendsto_cauchyTransform_quadraticOrbitLowerRoot`,
  `cauchyDensity_eq_quadraticOrbitLowerRoot`: for every probability measure `μ` on `[0, b(ρ)]`
  with the limiting moments and `0 < y < b(ρ)`, `G(z) → u(1 / y)` as `z → y` from the upper
  half-plane and `cauchyDensity μ y = -(1 / π) Im u(1 / y)`, where
  `u = quadraticOrbitLowerRoot ρ`;
* `quadraticOrbitLowerRoot_spec`: such a `μ` forces `Im u(1 / y) < 0` and `φ(u(1 / y)) = 1 / y`;
* `IsQuadraticDifferentialOrbit.limit_cauchyDensity_eq`: the density formula for every weak limit
  of the empirical root measures.

## Proof

For `Im u < 0` put `S = (1 - u / r₊) / (1 - u / r₋)` (a Möbius image of `u`, again in the lower
half-plane) and `ζ = log S = α + i β` with `-π < β < 0`; then `κ H(u) = ζ`
(`logPrimitive_eq_log_div`).  Since `r₊ r₋ = 1` and `r₊ + r₋ = ρ`, `q(u) = A B` with
`A = 1 - r₋ u`, `B = 1 - r₊ u`, and `r₊ A - r₋ B = κ`, `A = S B`.  Eliminating `A` and `B`,
`φ(u) = t` becomes `κ ζ = t (r₊² S - 2 + r₋² / S)`.  With `m = -β ∈ (0, π)`, `E = r₊² e^α`
(so `r₋² e^{-α} = 1 / E`), `D = E - 1 / E` and `P = E + 1 / E`, its imaginary and real parts read
`κ m = t D sin m` and `κ α = t (P cos m - 2)`.

Suppose two solutions have `m₂ < m₁`.  Strict concavity of `sin` gives `m₂ sin m₁ < m₁ sin m₂`,
hence `D₁ > D₂ > 0`, hence `α₁ > α₂` and (via `P² = D² + 4`) `P₁ > P₂`.  We show
`P₁ cos m₁ ≤ P₂ cos m₂`, which contradicts `α₁ > α₂` through the real part.  If `cos m₁ ≤ 0`
this follows from `P₁ > P₂` and `cos m₁ < cos m₂`.  Otherwise `m₂ < m₁ < π / 2`, and
`(P cos m)² = (D cos m)² + 4 cos² m` where `D cos m = (κ / t) m cot m` and `m cot m` is
decreasing (from `d cos d < sin d`, `d = m₁ - m₂`).  Hence `m₁ = m₂`, then `D₁ = D₂`, `α₁ = α₂`,
`S₁ = S₂` and `u₁ = u₂`.  The argument is purely real; the uniqueness holds for every `t > 0`.

The definitions of `φ` and `H` and the facts `0 < r₋ < r₊`, `r₋ r₊ = 1` are the private API of
`QuadraticOrbitFullSupport`, and `logPrimitive_eq_log_div` is the private lemma of
`QuadraticOrbitDensity`; both are imported with `import all`.  Existence of the lower solution
for every `t > 1 / b` is in `QuadraticOrbitLowerExistence`.
-/

public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

noncomputable section

namespace RealRooted

/-! ### Two trigonometric inequalities -/

/-- Strict concavity of `sin`: `m₂ sin m₁ < m₁ sin m₂` for `0 < m₂ < m₁ ≤ π`. -/
private lemma mul_sin_lt {m₁ m₂ : ℝ} (h₂ : 0 < m₂) (h₁₂ : m₂ < m₁) (h₁ : m₁ ≤ π) :
    m₂ * Real.sin m₁ < m₁ * Real.sin m₂ := by
  have hm₁ : 0 < m₁ := h₂.trans h₁₂
  have h := strictConcaveOn_sin_Icc.2 (show m₁ ∈ Icc 0 π from ⟨hm₁.le, h₁⟩)
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩) hm₁.ne' (div_pos h₂ hm₁)
    (show 0 < 1 - m₂ / m₁ by rw [sub_pos, div_lt_one hm₁]; exact h₁₂) (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at h
  rw [div_mul_cancel₀ _ hm₁.ne', div_mul_eq_mul_div, div_lt_iff₀ hm₁] at h
  linarith

/-- `m cot m` is decreasing: `m₁ cos m₁ sin m₂ ≤ m₂ cos m₂ sin m₁` for `0 < m₂ < m₁ < π / 2`. -/
private lemma mul_cos_mul_sin_le {m₁ m₂ : ℝ} (h₂ : 0 < m₂) (h₁₂ : m₂ < m₁) (h₁ : m₁ < π / 2) :
    m₁ * Real.cos m₁ * Real.sin m₂ ≤ m₂ * Real.cos m₂ * Real.sin m₁ := by
  have hpi := Real.pi_pos
  have hd0 : 0 < m₁ - m₂ := by linarith
  have hcd : 0 < Real.cos (m₁ - m₂) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : (m₁ - m₂) * Real.cos (m₁ - m₂) < Real.sin (m₁ - m₂) := by
    have h := Real.lt_tan hd0 (by linarith)
    rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcd] at h
  have hc1 : Real.cos m₁ ≤ Real.cos (m₁ - m₂) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hd0.le (by linarith) (by linarith)
  have hc0 : 0 < Real.cos m₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h₁⟩
  have hs2 : Real.sin m₂ ≤ m₂ := Real.sin_le h₂.le
  have e1 : m₂ * ((m₁ - m₂) * Real.cos (m₁ - m₂)) ≤ m₂ * Real.sin (m₁ - m₂) :=
    mul_le_mul_of_nonneg_left htan.le h₂.le
  have e2 : m₂ * (m₁ - m₂) * Real.cos m₁ ≤ m₂ * (m₁ - m₂) * Real.cos (m₁ - m₂) :=
    mul_le_mul_of_nonneg_left hc1 (by positivity)
  have e3 : (m₁ - m₂) * Real.cos m₁ * Real.sin m₂ ≤ (m₁ - m₂) * Real.cos m₁ * m₂ :=
    mul_le_mul_of_nonneg_left hs2 (by positivity)
  have hsd := Real.sin_sub m₁ m₂
  have : m₂ * Real.cos m₂ * Real.sin m₁ - m₁ * Real.cos m₁ * Real.sin m₂ =
      m₂ * Real.sin (m₁ - m₂) - (m₁ - m₂) * Real.cos m₁ * Real.sin m₂ := by
    rw [hsd]
    ring
  nlinarith

/-! ### The real system -/

/-- Two solutions `(α₁, m₁)`, `(α₂, m₂)` of the real system cannot have `m₂ < m₁`. -/
private lemma lower_core_lt {κ t K K' α₁ m₁ α₂ m₂ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hK : 0 < K)
    (hK' : 0 < K') (hKK : K * K' = 1) (hm₁ : m₁ ∈ Ioo 0 π) (hm₂ : m₂ ∈ Ioo 0 π)
    (hre₁ : κ * α₁ = t * ((K * Real.exp α₁ + K' * Real.exp (-α₁)) * Real.cos m₁ - 2))
    (him₁ : κ * m₁ = t * ((K * Real.exp α₁ - K' * Real.exp (-α₁)) * Real.sin m₁))
    (hre₂ : κ * α₂ = t * ((K * Real.exp α₂ + K' * Real.exp (-α₂)) * Real.cos m₂ - 2))
    (him₂ : κ * m₂ = t * ((K * Real.exp α₂ - K' * Real.exp (-α₂)) * Real.sin m₂))
    (hlt : m₂ < m₁) : False := by
  obtain ⟨h₁0, h₁π⟩ := hm₁
  obtain ⟨h₂0, h₂π⟩ := hm₂
  have hs₁ : 0 < Real.sin m₁ := Real.sin_pos_of_pos_of_lt_pi h₁0 h₁π
  have hs₂ : 0 < Real.sin m₂ := Real.sin_pos_of_pos_of_lt_pi h₂0 h₂π
  have hprod : ∀ α : ℝ, Real.exp α * Real.exp (-α) = 1 := fun α => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = K * Real.exp α₁ - K' * Real.exp (-α₁) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = K * Real.exp α₂ - K' * Real.exp (-α₂) := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = K * Real.exp α₁ + K' * Real.exp (-α₁) := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, P = K * Real.exp α₂ + K' * Real.exp (-α₂) := ⟨_, rfl⟩
  rw [← hD₁] at him₁
  rw [← hD₂] at him₂
  rw [← hP₁] at hre₁
  rw [← hP₂] at hre₂
  have hP₂0 : 0 < P₂ := by
    rw [hP₂]
    positivity
  have hsq₁ : P₁ ^ 2 = D₁ ^ 2 + 4 := by
    rw [hP₁, hD₁]
    linear_combination (4 * K * K') * hprod α₁ + 4 * hKK
  have hsq₂ : P₂ ^ 2 = D₂ ^ 2 + 4 := by
    rw [hP₂, hD₂]
    linear_combination (4 * K * K') * hprod α₂ + 4 * hKK
  have hD₂0 : 0 < D₂ := by nlinarith [mul_pos ht hs₂, mul_pos hκ h₂0]
  -- `D₂ < D₁`
  have hD : D₂ < D₁ := by
    have e : t * (Real.sin m₁ * Real.sin m₂) * D₂ < t * (Real.sin m₁ * Real.sin m₂) * D₁ :=
      calc t * (Real.sin m₁ * Real.sin m₂) * D₂ = κ * (m₂ * Real.sin m₁) := by
            linear_combination (-Real.sin m₁) * him₂
        _ < κ * (m₁ * Real.sin m₂) := mul_lt_mul_of_pos_left (mul_sin_lt h₂0 hlt h₁π.le) hκ
        _ = t * (Real.sin m₁ * Real.sin m₂) * D₁ := by linear_combination Real.sin m₂ * him₁
    exact lt_of_mul_lt_mul_left e (by positivity)
  -- `α₂ < α₁`
  have hα : α₂ < α₁ := by
    by_contra h
    push Not at h
    have e1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hK.le
    have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hK'.le
    rw [hD₁, hD₂] at hD
    linarith
  -- `P₂ < P₁`
  have hP : P₂ < P₁ := by
    have hP₁0 : 0 < P₁ := by
      rw [hP₁]
      positivity
    have hsq : P₂ * P₂ < P₁ * P₁ := by
      nlinarith [mul_pos (sub_pos.2 hD) hD₂0, mul_pos (sub_pos.2 hD) (sub_pos.2 hD)]
    exact lt_of_mul_self_lt_mul_self₀ hP₁0.le hsq
  -- `P₁ cos m₁ ≤ P₂ cos m₂`
  have hc : Real.cos m₁ < Real.cos m₂ := Real.cos_lt_cos_of_nonneg_of_le_pi h₂0.le h₁π.le hlt
  have hPc : P₁ * Real.cos m₁ ≤ P₂ * Real.cos m₂ := by
    rcases le_or_gt (Real.cos m₁) 0 with hc1 | hc1
    · have e1 := mul_le_mul_of_nonpos_right hP.le hc1
      have e2 := mul_le_mul_of_nonneg_left hc.le hP₂0.le
      linarith
    · have hm₁ : m₁ < π / 2 := by
        by_contra h
        push Not at h
        have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
        linarith
      have hc2 : 0 < Real.cos m₂ := hc1.trans hc
      have key := mul_cos_mul_sin_le h₂0 hlt hm₁
      have hDc : D₁ * Real.cos m₁ ≤ D₂ * Real.cos m₂ := by
        have e : t * (Real.sin m₁ * Real.sin m₂) * (D₁ * Real.cos m₁) ≤
            t * (Real.sin m₁ * Real.sin m₂) * (D₂ * Real.cos m₂) :=
          calc t * (Real.sin m₁ * Real.sin m₂) * (D₁ * Real.cos m₁)
              = κ * (m₁ * Real.cos m₁ * Real.sin m₂) := by
                linear_combination (-(Real.sin m₂ * Real.cos m₁)) * him₁
            _ ≤ κ * (m₂ * Real.cos m₂ * Real.sin m₁) := mul_le_mul_of_nonneg_left key hκ.le
            _ = t * (Real.sin m₁ * Real.sin m₂) * (D₂ * Real.cos m₂) := by
                linear_combination (Real.sin m₁ * Real.cos m₂) * him₂
        exact le_of_mul_le_mul_left e (by positivity)
      have hDc0 : 0 ≤ D₁ * Real.cos m₁ := mul_nonneg (hD₂0.trans hD).le hc1.le
      have e1 := mul_self_le_mul_self hDc0 hDc
      have e2 := mul_self_lt_mul_self hc1.le hc
      have hX : (P₁ * Real.cos m₁) * (P₁ * Real.cos m₁) <
          (P₂ * Real.cos m₂) * (P₂ * Real.cos m₂) := by
        have h1 : (P₁ * Real.cos m₁) * (P₁ * Real.cos m₁) =
            (D₁ * Real.cos m₁) * (D₁ * Real.cos m₁) + 4 * (Real.cos m₁ * Real.cos m₁) := by
          linear_combination (Real.cos m₁ ^ 2) * hsq₁
        have h2 : (P₂ * Real.cos m₂) * (P₂ * Real.cos m₂) =
            (D₂ * Real.cos m₂) * (D₂ * Real.cos m₂) + 4 * (Real.cos m₂ * Real.cos m₂) := by
          linear_combination (Real.cos m₂ ^ 2) * hsq₂
        linarith
      exact (lt_of_mul_self_lt_mul_self₀ (mul_pos hP₂0 hc2).le hX).le
  -- contradiction through the real part
  have e := mul_le_mul_of_nonneg_left hPc ht.le
  have : κ * α₁ ≤ κ * α₂ := by linarith
  exact absurd (le_of_mul_le_mul_left this hκ) (not_le.2 hα)

/-- The real system `κ α = t ((K e^α + K' e^{-α}) cos m - 2)`,
`κ m = t (K e^α - K' e^{-α}) sin m` has at most one solution with `0 < m < π`. -/
private lemma lower_core {κ t K K' α₁ m₁ α₂ m₂ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hK : 0 < K)
    (hK' : 0 < K') (hKK : K * K' = 1) (hm₁ : m₁ ∈ Ioo 0 π) (hm₂ : m₂ ∈ Ioo 0 π)
    (hre₁ : κ * α₁ = t * ((K * Real.exp α₁ + K' * Real.exp (-α₁)) * Real.cos m₁ - 2))
    (him₁ : κ * m₁ = t * ((K * Real.exp α₁ - K' * Real.exp (-α₁)) * Real.sin m₁))
    (hre₂ : κ * α₂ = t * ((K * Real.exp α₂ + K' * Real.exp (-α₂)) * Real.cos m₂ - 2))
    (him₂ : κ * m₂ = t * ((K * Real.exp α₂ - K' * Real.exp (-α₂)) * Real.sin m₂)) :
    α₁ = α₂ ∧ m₁ = m₂ := by
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with h | h | h
    · exact (lower_core_lt hκ ht hK hK' hKK hm₂ hm₁ hre₂ him₂ hre₁ him₁ h).elim
    · exact h
    · exact (lower_core_lt hκ ht hK hK' hKK hm₁ hm₂ hre₁ him₁ hre₂ him₂ h).elim
  subst hm
  refine ⟨?_, rfl⟩
  have hs : 0 < Real.sin m₁ := Real.sin_pos_of_pos_of_lt_pi hm₁.1 hm₁.2
  have hD : K * Real.exp α₁ - K' * Real.exp (-α₁) = K * Real.exp α₂ - K' * Real.exp (-α₂) := by
    have h : t * Real.sin m₁ * (K * Real.exp α₁ - K' * Real.exp (-α₁)) =
        t * Real.sin m₁ * (K * Real.exp α₂ - K' * Real.exp (-α₂)) := by
      linear_combination him₂ - him₁
    exact mul_left_cancel₀ (by positivity) h
  rcases lt_trichotomy α₁ α₂ with h | h | h
  · have e1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 h) hK
    have e2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h)) hK'
    linarith
  · exact h
  · have e1 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 h) hK
    have e2 := mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h)) hK'
    linarith

/-! ### From `φ(u) = t` to the real system -/

/-- The logarithmic coordinate `ζ = log ((1 - u / r₊) / (1 - u / r₋))` of a point `u`. -/
private def lowerLog (ρ : ℝ) (u : ℂ) : ℂ :=
  log ((1 - u / (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) / (1 - u / (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)))

/-- **The real system of a lower-half-plane solution.**  If `Im u < 0` and `φ(u) = t`, then
`ζ = α + i β = lowerLog ρ u` has `m = -β ∈ (0, π)`,
`κ α = t ((r₊² e^α + r₋² e^{-α}) cos m - 2)` and `κ m = t (r₊² e^α - r₋² e^{-α}) sin m`;
moreover `(1 - r₊ u) (r₊ e^ζ - r₋) = κ`, which recovers `u` from `ζ`. -/
private lemma lower_eqs {ρ : ℝ} (hρ : 2 < ρ) {t : ℝ} {u : ℂ} (hu : u.im < 0)
    (hφ : quadraticOrbitComplexInverse ρ u = t) :
    -(lowerLog ρ u).im ∈ Ioo 0 π ∧
      √(ρ ^ 2 - 4) * (lowerLog ρ u).re = t * ((((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 *
        Real.exp (lowerLog ρ u).re + ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 *
          Real.exp (-(lowerLog ρ u).re)) * Real.cos (-(lowerLog ρ u).im) - 2) ∧
      √(ρ ^ 2 - 4) * -(lowerLog ρ u).im = t * ((((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 *
        Real.exp (lowerLog ρ u).re - ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 *
          Real.exp (-(lowerLog ρ u).re)) * Real.sin (-(lowerLog ρ u).im)) ∧
      (1 - (((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ) * u) *
        ((((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ) * exp (lowerLog ρ u) -
          (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) = (√(ρ ^ 2 - 4) : ℂ) := by
  obtain ⟨hm, hlt, hpm⟩ := rootFacts hρ
  rw [quadraticOrbitComplexInverse, logPrimitive_eq_log_div hρ hu] at hφ
  unfold lowerLog
  generalize √(ρ ^ 2 - 4) = κ at hm hlt hpm hφ ⊢
  have hρ' : ρ = (ρ + κ) / 2 + (ρ - κ) / 2 := by ring
  have hκ' : κ = (ρ + κ) / 2 - (ρ - κ) / 2 := by ring
  generalize (ρ + κ) / 2 = rp at hm hlt hpm hφ hρ' hκ' ⊢
  generalize (ρ - κ) / 2 = rm at hm hlt hpm hφ hρ' hκ' ⊢
  have hrp : 0 < rp := hm.trans hlt
  have hκ0 : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hpmC : (rm : ℂ) * rp = 1 := by exact_mod_cast hpm
  have hpm' : (rp : ℂ) * rm = 1 := by rw [mul_comm]; exact hpmC
  have hρC : (ρ : ℂ) = rp + rm := by rw [hρ']; push_cast; ring
  have hκC : (κ : ℂ) = rp - rm := by rw [hκ']; push_cast; ring
  have e1 : u / (rp : ℂ) = rm * u := by
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left hpmC, mul_comm]
  have e2 : u / (rm : ℂ) = rp * u := by
    rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hpmC, mul_comm]
  rw [e1, e2] at hφ ⊢
  -- `A = 1 - r₋ u` and `B = 1 - r₊ u`
  have hBim : 0 < (1 - (rp : ℂ) * u).im := by
    simp only [sub_im, one_im, im_ofReal_mul, zero_sub]
    nlinarith
  have hB0 : (1 - (rp : ℂ) * u) ≠ 0 := fun h => by rw [h, zero_im] at hBim; exact lt_irrefl _ hBim
  have hSim : ((1 - (rm : ℂ) * u) / (1 - (rp : ℂ) * u)).im < 0 := by
    rw [div_im, ← sub_div]
    refine div_neg_of_neg_of_pos ?_ (normSq_pos.2 hB0)
    simp only [sub_re, one_re, re_ofReal_mul, sub_im, one_im, im_ofReal_mul, zero_sub]
    have := mul_neg_of_neg_of_pos hu (sub_pos.2 hlt)
    linarith
  have hq : 1 - (ρ : ℂ) * u + u ^ 2 = (1 - rm * u) * (1 - rp * u) := by
    rw [hρC]
    linear_combination (-u ^ 2) * hpmC
  rw [hq] at hφ
  obtain ⟨S, hSdef⟩ : ∃ S, S = (1 - (rm : ℂ) * u) / (1 - rp * u) := ⟨_, rfl⟩
  rw [← hSdef] at hφ hSim ⊢
  have hS0 : S ≠ 0 := fun h => by rw [h, zero_im] at hSim; exact lt_irrefl _ hSim
  have hSB : S * (1 - rp * u) = 1 - rm * u := by rw [hSdef, div_mul_cancel₀ _ hB0]
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = log S := ⟨_, rfl⟩
  rw [← hζ] at hφ ⊢
  have hexp : exp ζ = S := by rw [hζ, exp_log hS0]
  have hζim : ζ.im = arg S := by rw [hζ, log_im]
  have heq : (1 - rm * u) * (1 - rp * u) * ζ = t * κ := by
    rw [← hφ, mul_assoc ((1 - rm * u) * (1 - rp * u)), div_mul_cancel₀ _ hκ0]
  have hpA : (rp : ℂ) * (1 - rm * u) - rm * (1 - rp * u) = κ := by
    rw [hκC]
    ring
  have h1 : (1 - rp * u) * (rp * S - rm) = κ := by linear_combination (rp : ℂ) * hSB + hpA
  have h2 : (κ * S * ζ - t * (rp * S - rm) ^ 2) * (1 - rp * u) ^ 2 = 0 := by
    linear_combination (κ * ζ * (1 - rp * u)) * hSB + κ * heq -
      t * ((1 - rp * u) * (rp * S - rm) + κ) * h1
  have h3 : κ * S * ζ = t * (rp * S - rm) ^ 2 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 hB0))
  have hinv : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0
  have h4 : (κ : ℂ) * ζ = t * (rp ^ 2 * S - 2 + rm ^ 2 * S⁻¹) := by
    refine mul_right_cancel₀ hS0 ?_
    linear_combination h3 - 2 * t * S * hpm' - t * rm ^ 2 * hinv
  have h5 : (κ : ℂ) * ζ = ((t * rp ^ 2 : ℝ) : ℂ) * exp ζ + ((t * rm ^ 2 : ℝ) : ℂ) * exp (-ζ) -
      ((2 * t : ℝ) : ℂ) := by
    rw [exp_neg, hexp]
    push_cast
    linear_combination h4
  have hre := congrArg re h5
  have him := congrArg im h5
  simp only [re_ofReal_mul, im_ofReal_mul, sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im,
    exp_re, exp_im, neg_re, neg_im, Real.cos_neg, Real.sin_neg] at hre him
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hζim]
    exact neg_pos.2 (arg_neg_iff.2 hSim)
  · rw [hζim]
    linarith [neg_pi_lt_arg S]
  · rw [Real.cos_neg]
    linear_combination hre
  · rw [Real.sin_neg]
    linear_combination -him
  · rw [hexp]
    exact h1

/-! ### Uniqueness -/

/-- **Uniqueness of the lower-half-plane solution (issue #2114, §§3–4).**  For `ρ > 2` and every
real `t > 0`, the equation `φ(u) = t`, `φ = quadraticOrbitComplexInverse ρ`, has at most one
solution `u` with `Im u < 0`. -/
theorem subsingleton_quadraticOrbitComplexInverse_eq {ρ : ℝ} (hρ : 2 < ρ) {t : ℝ} (ht : 0 < t) :
    {u : ℂ | u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t}.Subsingleton := by
  rintro u₁ ⟨hu₁, hφ₁⟩ u₂ ⟨hu₂, hφ₂⟩
  obtain ⟨hm, hlt, hpm⟩ := rootFacts hρ
  obtain ⟨hI₁, hre₁, him₁, hinj₁⟩ := lower_eqs hρ hu₁ hφ₁
  obtain ⟨hI₂, hre₂, him₂, hinj₂⟩ := lower_eqs hρ hu₂ hφ₂
  have hκ : 0 < √(ρ ^ 2 - 4) := by linarith
  have hKK : ((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 * ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, hpm, one_pow]
  obtain ⟨hα, hβ⟩ := lower_core hκ ht (pow_pos (hm.trans hlt) 2) (pow_pos hm 2) hKK hI₁ hI₂
    hre₁ him₁ hre₂ him₂
  have hζ : lowerLog ρ u₁ = lowerLog ρ u₂ := Complex.ext hα (by linarith)
  rw [hζ] at hinj₁
  have hX : ((((ρ + √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ) * exp (lowerLog ρ u₂) -
      (((ρ - √(ρ ^ 2 - 4)) / 2 : ℝ) : ℂ)) ≠ 0 := fun h => by
    rw [h, mul_zero] at hinj₂
    exact ofReal_ne_zero.2 hκ.ne' hinj₂.symm
  have h := mul_right_cancel₀ hX (hinj₁.trans hinj₂.symm)
  exact mul_left_cancel₀ (ofReal_ne_zero.2 (hm.trans hlt).ne') (sub_right_inj.1 h)

open scoped Classical in
/-- The solution `u(t)` of `φ(u) = t` with `Im u < 0`, `φ = quadraticOrbitComplexInverse ρ`
(RealRooted issue #2114, §§3–4), and `0` if there is none.  For `ρ > 2` and `t > 0` it is unique
(`quadraticOrbitLowerRoot_eq`); for `t = 1 / y`, `0 < y < b(ρ)`, it is the boundary value of the
Cauchy transform of the limiting root measure (`tendsto_cauchyTransform_quadraticOrbitLowerRoot`).
-/
def quadraticOrbitLowerRoot (ρ t : ℝ) : ℂ :=
  if h : ∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t then h.choose else 0

/-- For `ρ > 2` and `t > 0`, every solution `u` of `φ(u) = t` with `Im u < 0` is
`quadraticOrbitLowerRoot ρ t`. -/
theorem quadraticOrbitLowerRoot_eq {ρ t : ℝ} (hρ : 2 < ρ) (ht : 0 < t) {u : ℂ} (hu : u.im < 0)
    (hφ : quadraticOrbitComplexInverse ρ u = t) : quadraticOrbitLowerRoot ρ t = u := by
  have h : ∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t := ⟨u, hu, hφ⟩
  rw [quadraticOrbitLowerRoot, dite_eq_left h]
  exact subsingleton_quadraticOrbitComplexInverse_eq hρ ht h.choose_spec ⟨hu, hφ⟩

/-! ### The boundary values and the density -/

variable {ρ : ℝ} {μ : Measure ℝ}

/-- **The boundary values of `G` are the lower roots (issue #2114, §§3–4).**  For `ρ > 2`, a
probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `0 < y < b(ρ)`, the
Cauchy transform `G = cauchyTransform μ` tends to `quadraticOrbitLowerRoot ρ (1 / y)` as `z → y`
from the upper half-plane. -/
theorem tendsto_cauchyTransform_quadraticOrbitLowerRoot (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    Tendsto (cauchyTransform μ) (𝓝[{z : ℂ | 0 < z.im}] (y : ℂ))
      (𝓝 (quadraticOrbitLowerRoot ρ y⁻¹)) := by
  obtain ⟨u, hu, hφ, h⟩ := exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom hy0 hyb
  rwa [quadraticOrbitLowerRoot_eq hρ (inv_pos.2 hy0) hu (by rw [hφ, ofReal_inv])]

/-- For `ρ > 2`, if some probability measure `μ` on `[0, b(ρ)]` has the limiting moments `m_k`,
then for `0 < y < b(ρ)` the lower root `u = quadraticOrbitLowerRoot ρ (1 / y)` satisfies
`Im u < 0` and `φ(u) = 1 / y`. -/
theorem quadraticOrbitLowerRoot_spec (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    (quadraticOrbitLowerRoot ρ y⁻¹).im < 0 ∧
      quadraticOrbitComplexInverse ρ (quadraticOrbitLowerRoot ρ y⁻¹) = (y : ℂ)⁻¹ := by
  obtain ⟨u, hu, hφ, -⟩ := exists_tendsto_cauchyTransform_of_quadraticOrbit hρ hsupp hmom hy0 hyb
  rw [quadraticOrbitLowerRoot_eq hρ (inv_pos.2 hy0) hu (by rw [hφ, ofReal_inv])]
  exact ⟨hu, hφ⟩

/-- **The density in terms of `φ` alone (issue #2114, §§3–4).**  For `ρ > 2`, a probability
measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` and `0 < y < b(ρ)`,
`cauchyDensity μ y = -(1 / π) Im u(1 / y)` with `u = quadraticOrbitLowerRoot ρ`.  In particular
the density does not depend on `μ`. -/
theorem cauchyDensity_eq_quadraticOrbitLowerRoot (hρ : 2 < ρ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : 0 < y)
    (hyb : y < quadraticOrbitEndpoint ρ) :
    cauchyDensity μ y = -π⁻¹ * (quadraticOrbitLowerRoot ρ y⁻¹).im :=
  cauchyDensity_eq (tendsto_cauchyTransform_quadraticOrbitLowerRoot hρ hsupp hmom hy0 hyb)

variable {P : ℕ → Polynomial ℝ} {γ : ℝ}

/-- **The density of the limiting root measure (issue #2114, §§3–4).**  For `ρ > 2`, `γ ≥ 0` and
every weak limit `μ` of the empirical root measures of the orbit, the density on `(0, b(ρ))` is
`cauchyDensity μ y = -(1 / π) Im u(1 / y)`, where `u(t) = quadraticOrbitLowerRoot ρ t` is the
unique solution of `φ(u) = t` with `Im u < 0`. -/
theorem IsQuadraticDifferentialOrbit.limit_cauchyDensity_eq
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 < ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    ∀ y ∈ Ioo 0 (quadraticOrbitEndpoint ρ),
      cauchyDensity μ y = -π⁻¹ * (quadraticOrbitLowerRoot ρ y⁻¹).im := fun _ hy =>
  cauchyDensity_eq_quadraticOrbitLowerRoot hρ (hP.limit_compl_Icc_endpoint hρ.le hγ ν hm hν hlim)
    (hP.integral_pow_limit hρ.le hγ ν hm hν hlim) hy.1 hy.2

end RealRooted
