/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitLowerExistence
import all RealRooted.Interlacing.QuadraticOrbitLowerExistence
import all RealRooted.Interlacing.QuadraticOrbitLowerSolution
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitFullSupport
import all RealRooted.Interlacing.QuadraticOrbitAbsolutelyContinuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The canonical density of the limiting root measure

For `ρ > 2` let `φ = quadraticOrbitComplexInverse ρ` be the complex analytic inverse
`φ(u) = q(u) H(u)` of the moment series of the quadratic differential orbit (RealRooted issue
#2114, §§3–4).  `QuadraticOrbitLowerSolution` and `QuadraticOrbitLowerExistence` show that for
`t > 1 / b(ρ)` the equation `φ(u) = t` has exactly one solution `u(t)` with `Im u < 0`
(`quadraticOrbitLowerRoot`), and that the density of the limiting root measure on `(0, b(ρ))` is
`-(1 / π) Im u(1 / y)`.  This file proves the converse of the existence statement, so the lower
root exists exactly above the critical value `1 / b(ρ)`, and assembles the density on all of `ℝ`:

* `not_exists_quadraticOrbitComplexInverse_eq`: for `0 < t ≤ 1 / b(ρ)` there is no `u` with
  `Im u < 0` and `φ(u) = t`; `exists_quadraticOrbitComplexInverse_eq_iff`: for `t > 0` a lower
  solution exists if and only if `t > 1 / b(ρ)`;
* `quadraticOrbitLowerRoot_eq_zero`, `quadraticOrbitLowerRoot_inv_im_neg_iff`: for `y > 0`,
  `Im u(1 / y) < 0` if and only if `y < b(ρ)`;
* `quadraticOrbitLimitDensity`: the function `f(y) = -(1 / π) Im u(1 / y)` for `y > 0` and
  `f(y) = 0` for `y ≤ 0`, defined from `φ` alone; `quadraticOrbitLimitDensity_nonneg` and
  `support_quadraticOrbitLimitDensity`: `f ≥ 0`, and `f > 0` exactly on `(0, b(ρ))`;
* `cauchyDensity_eq_quadraticOrbitLimitDensity`, `eq_withDensity_quadraticOrbitLimitDensity`,
  `IsQuadraticDifferentialOrbit.limit_eq_limitDensity`: every probability measure on
  `[0, b(ρ)]` with the limiting moments, in particular every weak limit of the empirical root
  measures, is `volume.withDensity f`.  So the density of the limit measure is an explicit
  function of `ρ` that vanishes exactly off `(0, b(ρ))`.

## Proof

As in `QuadraticOrbitLowerSolution`, a lower solution gives `(α, m)` with `0 < m < π`,
`κ m = t D₁ sin m` and `κ α = t (P₁ cos m - 2)`, where `E = r₊² e^α`, `D₁ = E - 1 / E`,
`P₁ = E + 1 / E`.  For `m = 0` take instead the positive root `E₀` of `E₀ - 1 / E₀ = κ / t` and
`α₀ = log (E₀ / r₊²)`; the computation of `QuadraticOrbitLowerExistence` shows that
`t ≤ 1 / b(ρ)` gives `t (P₀ - 2) ≤ κ α₀`.  Now `sin m < m` gives `D₁ > D₀`, hence `α > α₀` and
`P₁ > P₀`, while `P₁ cos m < P₀` (if `cos m > 0`, use `m cos m < sin m` and
`(P cos m)² = (D cos m)² + 4 cos² m`).  Then `κ α = t (P₁ cos m - 2) < t (P₀ - 2) ≤ κ α₀`,
contradicting `α > α₀`.  This is the comparison argument of the uniqueness proof, with the
second solution replaced by the degenerate point `m = 0`.

The private API (`lower_eqs`, `posRoot`, `edgeF`, `rootFacts`, ...) of
`QuadraticOrbitLowerSolution`, `QuadraticOrbitLowerExistence`, `QuadraticOrbitEndpoint`,
`QuadraticOrbitFullSupport` and `QuadraticOrbitAbsolutelyContinuous` is imported with
`import all`.
-/

public section

open Complex Filter Topology Set MeasureTheory
open scoped Real

noncomputable section

namespace RealRooted

/-! ### The comparison with the degenerate point `m = 0` -/

/-- A solution `(α, m)`, `0 < m < π`, of the real system of a lower solution is incompatible with
a point `α₀` with `t (K e^{α₀} - K' e^{-α₀}) = κ` and `t (K e^{α₀} + K' e^{-α₀} - 2) ≤ κ α₀`. -/
private lemma lower_core_zero {κ t K K' α m α₀ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hK : 0 < K)
    (hK' : 0 < K') (hKK : K * K' = 1) (hm : m ∈ Ioo 0 π)
    (hre : κ * α = t * ((K * Real.exp α + K' * Real.exp (-α)) * Real.cos m - 2))
    (him : κ * m = t * ((K * Real.exp α - K' * Real.exp (-α)) * Real.sin m))
    (hD₀ : t * (K * Real.exp α₀ - K' * Real.exp (-α₀)) = κ)
    (hre₀ : t * (K * Real.exp α₀ + K' * Real.exp (-α₀) - 2) ≤ κ * α₀) : False := by
  obtain ⟨h0, hπ⟩ := hm
  have hs : 0 < Real.sin m := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsm : Real.sin m < m := Real.sin_lt h0
  have hprod : ∀ α : ℝ, Real.exp α * Real.exp (-α) = 1 := fun α => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨D₁, hD₁⟩ : ∃ D, D = K * Real.exp α - K' * Real.exp (-α) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D, D = K * Real.exp α₀ - K' * Real.exp (-α₀) := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = K * Real.exp α + K' * Real.exp (-α) := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P, P = K * Real.exp α₀ + K' * Real.exp (-α₀) := ⟨_, rfl⟩
  rw [← hD₁] at him
  rw [← hD₂] at hD₀
  rw [← hP₁] at hre
  rw [← hP₂] at hre₀
  have hP₂0 : 0 < P₂ := by
    rw [hP₂]
    positivity
  have hsq₁ : P₁ ^ 2 = D₁ ^ 2 + 4 := by
    rw [hP₁, hD₁]
    linear_combination (4 * K * K') * hprod α + 4 * hKK
  have hsq₂ : P₂ ^ 2 = D₂ ^ 2 + 4 := by
    rw [hP₂, hD₂]
    linear_combination (4 * K * K') * hprod α₀ + 4 * hKK
  have hD₂0 : 0 < D₂ := by
    by_contra h
    push Not at h
    nlinarith
  -- `D₂ < D₁`, from `sin m < m`
  have hD : D₂ < D₁ := by
    have e : t * Real.sin m * D₂ < t * Real.sin m * D₁ :=
      calc t * Real.sin m * D₂ = κ * Real.sin m := by linear_combination Real.sin m * hD₀
        _ < κ * m := mul_lt_mul_of_pos_left hsm hκ
        _ = t * Real.sin m * D₁ := by linear_combination him
    exact lt_of_mul_lt_mul_left e (by positivity)
  -- `α₀ < α`
  have hα : α₀ < α := by
    by_contra h
    push Not at h
    have e1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hK.le
    have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) hK'.le
    rw [hD₁, hD₂] at hD
    linarith
  -- `P₁ cos m < P₂`
  have hPc : P₁ * Real.cos m < P₂ := by
    rcases le_or_gt (Real.cos m) 0 with hc | hc
    · have hP₁0 : 0 < P₁ := by
        rw [hP₁]
        positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hP₁0.le hc]
    · have hm2 : m < π / 2 := by
        by_contra h
        push Not at h
        have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
        linarith
      have htan : m * Real.cos m < Real.sin m := by
        have h := Real.lt_tan h0 hm2
        rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at h
      have hDc : D₁ * Real.cos m < D₂ := by
        have e : t * Real.sin m * (D₁ * Real.cos m) < t * Real.sin m * D₂ :=
          calc t * Real.sin m * (D₁ * Real.cos m) = κ * (m * Real.cos m) := by
                linear_combination (-Real.cos m) * him
            _ < κ * Real.sin m := mul_lt_mul_of_pos_left htan hκ
            _ = t * Real.sin m * D₂ := by linear_combination (-Real.sin m) * hD₀
        exact lt_of_mul_lt_mul_left e (by positivity)
      have hDc0 : 0 ≤ D₁ * Real.cos m := mul_nonneg (hD₂0.trans hD).le hc.le
      have hc1 : Real.cos m ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq m]
      have hX : (P₁ * Real.cos m) ^ 2 < P₂ ^ 2 := by
        have h1 : (P₁ * Real.cos m) ^ 2 = (D₁ * Real.cos m) ^ 2 + 4 * Real.cos m ^ 2 := by
          linear_combination (Real.cos m ^ 2) * hsq₁
        rw [h1, hsq₂]
        nlinarith
      by_contra h
      push Not at h
      nlinarith
  -- contradiction through the real part
  have e := mul_lt_mul_of_pos_left hPc ht
  have : κ * α < κ * α₀ := by linarith
  exact absurd (lt_of_mul_lt_mul_left this hκ.le) (not_lt.2 hα.le)

/-- **The degenerate point below the critical value.**  For `ρ > 2` and `0 < t ≤ 1 / b(ρ)`, with
`κ = √(ρ² - 4)` and `K = r₊²`, `K' = r₋²`, there is `α₀` with `t (K e^{α₀} - K' e^{-α₀}) = κ`
and `t (K e^{α₀} + K' e^{-α₀} - 2) ≤ κ α₀`.  This is `f(0) ≤ 0` in the notation of
`QuadraticOrbitLowerExistence`. -/
private lemma exists_zero_point {ρ t : ℝ} (hρ : 2 < ρ) (ht0 : 0 < t)
    (ht : t ≤ (quadraticOrbitEndpoint ρ)⁻¹) :
    ∃ α₀ : ℝ, t * (((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 * Real.exp α₀ -
        ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 * Real.exp (-α₀)) = √(ρ ^ 2 - 4) ∧
      t * (((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 * Real.exp α₀ +
        ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 * Real.exp (-α₀) - 2) ≤ √(ρ ^ 2 - 4) * α₀ := by
  obtain ⟨hκ, hκsq, hκρ⟩ := sqrt_facts hρ
  obtain ⟨hrm, hlt, hpm⟩ := rootFacts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hFw := edgeF_edgeParam hρ
  have hη := logRatio_rho_div hρ
  have hτ := endpoint_inv_eq hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  set w := quadraticOrbitEdgeParam ρ with hwdef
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
  have hww : w' ≤ w := by
    by_contra h
    push Not at h
    have hdiff : w' - w'⁻¹ = 4 * E / (E ^ 2 - 1) := by
      rw [hw']
      field_simp
      ring
    have e1 : w'⁻¹ < w⁻¹ := inv_strictAnti₀ (by linarith) h
    have e2 : w - w⁻¹ < w' - w'⁻¹ := by linarith
    have e3 : t = κ * (w' - w'⁻¹) / 4 := by
      rw [htE, hdiff]
      ring
    have e4 := mul_lt_mul_of_pos_left e2 hκ
    rw [hτ] at ht
    linarith
  have hF := strictAntiOn_edgeF.antitoneOn hw'1 hw1 hww
  rw [hFw, edgeF] at hF
  have key : t * (E + E⁻¹ - 2) = κ / w' := by
    rw [htE, hw']
    field_simp
    ring
  have hK0 : 0 < ((ρ + κ) / 2) ^ 2 := pow_pos (hrm.trans hlt) 2
  have hKK : ((ρ - κ) / 2) ^ 2 * ((ρ + κ) / 2) ^ 2 = 1 := by rw [← mul_pow, hpm, one_pow]
  have h1 : ((ρ + κ) / 2) ^ 2 * Real.exp (Real.log (E / ((ρ + κ) / 2) ^ 2)) = E := by
    rw [Real.exp_log (div_pos hE0 hK0)]
    field_simp
  have h2 : ((ρ - κ) / 2) ^ 2 * Real.exp (-Real.log (E / ((ρ + κ) / 2) ^ 2)) = E⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (div_pos hE0 hK0), inv_div, ← mul_div_assoc, hKK]
    exact one_div E
  refine ⟨Real.log (E / ((ρ + κ) / 2) ^ 2), ?_, ?_⟩
  · rw [h1, h2]
    have hEinv : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
    field_simp at hEq
    field_simp
    linear_combination hEq
  · rw [h1, h2, key, Real.log_div hE0.ne' hK0.ne', hlogK, ← hL]
    have h3 : κ / w' = κ * w'⁻¹ := div_eq_mul_inv κ w'
    have h4 := mul_le_mul_of_nonneg_left hF hκ.le
    have h5 : (2 * w')⁻¹ = w'⁻¹ / 2 := by rw [mul_inv, mul_comm]; ring
    rw [h5] at h4
    nlinarith

/-! ### Nonexistence below the critical value -/

/-- **No lower solution below the critical value (issue #2114, §§3–4).**  For `ρ > 2` and
`0 < t ≤ 1 / b(ρ)`, the equation `φ(u) = t`, `φ = quadraticOrbitComplexInverse ρ`, has no
solution with `Im u < 0`.  This is the converse of `exists_quadraticOrbitComplexInverse_eq`. -/
theorem not_exists_quadraticOrbitComplexInverse_eq {ρ t : ℝ} (hρ : 2 < ρ) (ht0 : 0 < t)
    (ht : t ≤ (quadraticOrbitEndpoint ρ)⁻¹) :
    ¬ ∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t := by
  rintro ⟨u, hu, hφ⟩
  obtain ⟨hrm, hlt, hpm⟩ := rootFacts hρ
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hI, hre, him, -⟩ := lower_eqs hρ hu hφ
  have hKK : ((ρ + √(ρ ^ 2 - 4)) / 2) ^ 2 * ((ρ - √(ρ ^ 2 - 4)) / 2) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, hpm, one_pow]
  obtain ⟨α₀, hD₀, hre₀⟩ := exists_zero_point hρ ht0 ht
  exact lower_core_zero hκ ht0 (pow_pos (hrm.trans hlt) 2) (pow_pos hrm 2) hKK hI hre him hD₀
    hre₀

/-- **The lower solution exists exactly above the critical value (issue #2114, §§3–4).**  For
`ρ > 2` and `t > 0`, the equation `φ(u) = t` has a solution with `Im u < 0` if and only if
`t > 1 / b(ρ)`. -/
theorem exists_quadraticOrbitComplexInverse_eq_iff {ρ t : ℝ} (hρ : 2 < ρ) (ht0 : 0 < t) :
    (∃ u : ℂ, u.im < 0 ∧ quadraticOrbitComplexInverse ρ u = t) ↔
      (quadraticOrbitEndpoint ρ)⁻¹ < t :=
  ⟨fun h => not_le.1 fun ht => not_exists_quadraticOrbitComplexInverse_eq hρ ht0 ht h,
    exists_quadraticOrbitComplexInverse_eq hρ⟩

/-- For `ρ > 2` and `0 < t ≤ 1 / b(ρ)` the lower root takes its junk value:
`quadraticOrbitLowerRoot ρ t = 0`. -/
theorem quadraticOrbitLowerRoot_eq_zero {ρ t : ℝ} (hρ : 2 < ρ) (ht0 : 0 < t)
    (ht : t ≤ (quadraticOrbitEndpoint ρ)⁻¹) : quadraticOrbitLowerRoot ρ t = 0 := by
  rw [quadraticOrbitLowerRoot, dite_eq_right (not_exists_quadraticOrbitComplexInverse_eq hρ ht0 ht)]

/-- **The lower root is nonreal exactly on `(0, b(ρ))`.**  For `ρ > 2` and `y > 0`,
`Im u(1 / y) < 0`, `u = quadraticOrbitLowerRoot ρ`, if and only if `y < b(ρ)`. -/
theorem quadraticOrbitLowerRoot_inv_im_neg_iff {ρ y : ℝ} (hρ : 2 < ρ) (hy : 0 < y) :
    (quadraticOrbitLowerRoot ρ y⁻¹).im < 0 ↔ y < quadraticOrbitEndpoint ρ := by
  refine ⟨fun h => not_le.1 fun hby => ?_, fun hyb =>
    (quadraticOrbitLowerRoot_inv_spec hρ hy hyb).1⟩
  rw [quadraticOrbitLowerRoot_eq_zero hρ (inv_pos.2 hy)
    (inv_anti₀ (quadraticOrbitEndpoint_pos hρ.le) hby), zero_im] at h
  exact lt_irrefl _ h

/-! ### The canonical density -/

/-- **The limiting density (issue #2114, §4).**  `f(y) = -(1 / π) Im u(1 / y)` for `y > 0`, where
`u(t) = quadraticOrbitLowerRoot ρ t` is the solution of `φ(u) = t` with `Im u < 0`, and
`f(y) = 0` for `y ≤ 0`.  For `ρ > 2` it is the density of the limiting root measure
(`eq_withDensity_quadraticOrbitLimitDensity`) and it is positive exactly on `(0, b(ρ))`
(`support_quadraticOrbitLimitDensity`). -/
def quadraticOrbitLimitDensity (ρ y : ℝ) : ℝ :=
  (Ioi 0).indicator (fun y => -π⁻¹ * (quadraticOrbitLowerRoot ρ y⁻¹).im) y

private lemma neg_inv_pi_mul_pos_iff (x : ℝ) : 0 < -π⁻¹ * x ↔ x < 0 := by
  have hπ : 0 < π⁻¹ := inv_pos.2 Real.pi_pos
  constructor
  · intro h
    by_contra hx
    push Not at hx
    nlinarith
  · intro h
    nlinarith

/-- For `ρ > 2` and `y > 0`, `f(y) > 0` if and only if `y < b(ρ)`. -/
theorem quadraticOrbitLimitDensity_pos_iff {ρ y : ℝ} (hρ : 2 < ρ) :
    0 < quadraticOrbitLimitDensity ρ y ↔ y ∈ Ioo 0 (quadraticOrbitEndpoint ρ) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [quadraticOrbitLimitDensity, indicator_of_notMem (fun h : y ∈ Ioi 0 => not_lt.2 hy h)]
    exact iff_of_false (lt_irrefl 0) fun h => not_lt.2 hy h.1
  · rw [quadraticOrbitLimitDensity, indicator_of_mem (show y ∈ Ioi 0 from hy),
      neg_inv_pi_mul_pos_iff, quadraticOrbitLowerRoot_inv_im_neg_iff hρ hy]
    exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

/-- For `ρ > 2` the limiting density is nonnegative. -/
theorem quadraticOrbitLimitDensity_nonneg {ρ : ℝ} (hρ : 2 < ρ) (y : ℝ) :
    0 ≤ quadraticOrbitLimitDensity ρ y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [quadraticOrbitLimitDensity, indicator_of_notMem (fun h : y ∈ Ioi 0 => not_lt.2 hy h)]
  rcases lt_or_ge y (quadraticOrbitEndpoint ρ) with hyb | hyb
  · exact ((quadraticOrbitLimitDensity_pos_iff hρ).2 ⟨hy, hyb⟩).le
  · rw [quadraticOrbitLimitDensity, indicator_of_mem (show y ∈ Ioi 0 from hy),
      quadraticOrbitLowerRoot_eq_zero hρ (inv_pos.2 hy)
        (inv_anti₀ (quadraticOrbitEndpoint_pos hρ.le) hyb), zero_im, mul_zero]

/-- **The support of the density is exactly `(0, b(ρ))` (issue #2114, §3).**  For `ρ > 2`,
`f(y) ≠ 0` if and only if `0 < y < b(ρ)`. -/
theorem support_quadraticOrbitLimitDensity {ρ : ℝ} (hρ : 2 < ρ) :
    Function.support (quadraticOrbitLimitDensity ρ) = Ioo 0 (quadraticOrbitEndpoint ρ) := by
  ext y
  rw [Function.mem_support, ← quadraticOrbitLimitDensity_pos_iff hρ]
  exact ⟨fun h => lt_of_le_of_ne (quadraticOrbitLimitDensity_nonneg hρ y) (Ne.symm h),
    fun h => h.ne'⟩

variable {μ : Measure ℝ}

/-- **The Cauchy density is the canonical density.**  For `ρ > 2`, a probability measure `μ` on
`[0, b(ρ)]` with the limiting moments `m_k` and `y ∉ {0, b(ρ)}`,
`cauchyDensity μ y = quadraticOrbitLimitDensity ρ y`. -/
theorem cauchyDensity_eq_quadraticOrbitLimitDensity {ρ : ℝ} (hρ : 2 < ρ)
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ} (hy0 : y ≠ 0)
    (hyb : y ≠ quadraticOrbitEndpoint ρ) :
    cauchyDensity μ y = quadraticOrbitLimitDensity ρ y := by
  rcases lt_or_gt_of_ne hy0 with hy | hy
  · rw [cauchyDensity_eq_zero_of_notMem_Icc hsupp (fun h => not_le.2 hy h.1),
      quadraticOrbitLimitDensity, indicator_of_notMem (fun h : y ∈ Ioi 0 => not_lt.2 hy.le h)]
  rw [quadraticOrbitLimitDensity, indicator_of_mem (show y ∈ Ioi 0 from hy)]
  rcases lt_or_gt_of_ne hyb with hyb | hyb
  · exact cauchyDensity_eq_quadraticOrbitLowerRoot hρ hsupp hmom hy hyb
  · rw [cauchyDensity_eq_zero_of_notMem_Icc hsupp (fun h => not_le.2 hyb h.2),
      quadraticOrbitLowerRoot_eq_zero hρ (inv_pos.2 hy)
        (inv_anti₀ (quadraticOrbitEndpoint_pos hρ.le) hyb.le), zero_im, mul_zero]

/-- **The limiting root measure has the canonical density (issue #2114, §§3–4).**  For `ρ > 2`,
every probability measure `μ` on `[0, b(ρ)]` with the limiting moments `m_k` is
`volume.withDensity f`, `f = quadraticOrbitLimitDensity ρ`. -/
theorem eq_withDensity_quadraticOrbitLimitDensity {ρ : ℝ} (hρ : 2 < ρ)
    [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ = volume.withDensity fun y => ENNReal.ofReal (quadraticOrbitLimitDensity ρ y) := by
  refine (eq_withDensity_cauchyDensity_of_quadraticOrbit hρ hsupp hmom).trans
    (withDensity_congr_ae ?_)
  filter_upwards [ae_ne_zero_endpoint ρ] with y hy
  rw [cauchyDensity_eq_quadraticOrbitLimitDensity hρ hsupp hmom hy.1 hy.2]

variable {P : ℕ → Polynomial ℝ} {γ : ℝ}

/-- **The limit measure, explicitly (issue #2114).**  For `ρ > 2`, `γ ≥ 0` and every weak limit
`μ` of the empirical root measures of the orbit along ranks tending to infinity,
`μ = volume.withDensity f` with `f = quadraticOrbitLimitDensity ρ`, a function of `ρ` alone that
is positive exactly on `(0, b(ρ))`. -/
theorem IsQuadraticDifferentialOrbit.limit_eq_limitDensity {ρ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 < ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (quadraticOrbitLimitDensity ρ y) :=
  eq_withDensity_quadraticOrbitLimitDensity hρ (hP.limit_compl_Icc_endpoint hρ.le hγ ν hm hν hlim)
    (hP.integral_pow_limit hρ.le hγ ν hm hν hlim)

end RealRooted
