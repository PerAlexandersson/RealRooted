module

public import RealRooted.Toeplitz.NegativeConeInterlacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Toeplitz.NegativeConeCertificate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# The separation premise of the seven-diagonal negative cone

Let `b(z) = -A z⁻³ + U z⁻¹ + V z - B z³`, `U = δ + 6A + 3B`, `V = δ + 3A + 6B`, with `A, B > 0`,
`δ ≥ 0` and `L = 8(A + B) + 2δ` (RealRooted issue #2157). This file proves:

* `negativeConeSeparated_of_roots`: the issue's root-labelled separation premise
  `ρ / r₊ ≥ cos θ + sin θ`, `s₊ / ρ ≥ cos θ + sin θ` implies `NegativeConeSeparated` for `(A, B)`
  and `(B, A)`; `negativeConeCharpoly_strictInterlacing_of_roots` is the interlacing theorem
  under that premise;
* `exists_negativeCone_roots`: for `0 < x < L`, the roots of `z³ (b(z) - x)` are
  `-r₋, r₊, ρ e^{± iθ}, s₊, -s₋` with `0 < r₋ < r₊ < 1 < s₊ < s₋` and `0 < θ < π / 2`;
* `negativeConeSeparated_of_mem_Ioo`: the separation premise holds for every `0 < x < L`;
* `strictInterlacing_negativeConeCharpoly`: hence every finite section of `b` has simple real
  spectrum in `(-L, L)` and consecutive characteristic polynomials strictly interlace, for all
  `A, B > 0` and `δ ≥ 0`.

The separation inequalities themselves come from the certificate in
`RealRooted.Toeplitz.NegativeConeCertificate`.
-/

public section

noncomputable section

namespace RealRooted.Toeplitz

open Polynomial Real

/-- The constant coefficient of a factorization of the issue's shape. -/
private theorem eval_zero_of_roots {A B δ x rm rp ρ θ sp sm : ℝ}
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm))) :
    A = B * rm * rp * ρ ^ 2 * sp * sm := by
  have h := congrArg (eval 0) hfac
  simp only [negativeConeSexticReal, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    at h
  linear_combination -h

/-- Reversal of the sextic exchanges `A` and `B`. -/
private theorem eval_reverse_negativeCone (A B δ x z : ℝ) (hz : z ≠ 0) :
    eval z (negativeConeSexticReal B A δ - C x * X ^ 3) =
      z ^ 6 * eval (1 / z) (negativeConeSexticReal A B δ - C x * X ^ 3) := by
  simp only [negativeConeSexticReal, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  field_simp
  ring

/-- **From the root-labelled separation premise to `NegativeConeSeparated`** (RealRooted issue
#2157, comment of 2026-11-02). Suppose `z³ (b(z) - x)` has the roots `-r₋, r₊, ρ e^{± iθ}, s₊, -s₋`,
written as the factorization `-B (z + r₋)(z - r₊)(z² - 2ρ cos θ z + ρ²)(z - s₊)(z + s₋)`, with
`0 < r₋ ≤ r₊`, `ρ > 0`, `0 < θ < π / 2` and `0 < s₊ ≤ s₋`. If `ρ / r₊ ≥ cos θ + sin θ` and
`s₊ / ρ ≥ cos θ + sin θ`, then the separation premise holds for `(A, B)` and for `(B, A)`. -/
theorem negativeConeSeparated_of_roots {A B δ x rm rp ρ θ sp sm : ℝ} (hrm : 0 < rm)
    (hr : rm ≤ rp) (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθ : θ < π / 2) (hsp : 0 < sp) (hs : sp ≤ sm)
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm)))
    (h₁ : cos θ + sin θ ≤ ρ / rp) (h₂ : cos θ + sin θ ≤ sp / ρ) :
    NegativeConeSeparated A B δ x ∧ NegativeConeSeparated B A δ x := by
  have hrp : 0 < rp := hrm.trans_le hr
  have hsm : 0 < sm := hsp.trans_le hs
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ⟩
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hcs := cos_sq_add_sin_sq θ
  have hA := eval_zero_of_roots hfac
  constructor
  · refine ⟨1 / rm, 1 / rp, cos θ / ρ, sin θ / ρ, 1 / sp, 1 / sm, by positivity, by positivity,
      ?_, by positivity, one_div_le_one_div_of_le hsp hs, ?_⟩
    · rw [abs_of_pos (by positivity), ← add_div, div_le_div_iff₀ hρ hrp, one_mul]
      exact (le_div_iff₀ hrp).mp h₁
    · have hcd : (cos θ / ρ) ^ 2 + (sin θ / ρ) ^ 2 = 1 / ρ ^ 2 := by
        rw [div_pow, div_pow, ← add_div, hcs]
      apply Polynomial.funext
      intro z
      rw [hfac, hA, hcd]
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one]
      field_simp
      ring
  · refine ⟨sm, sp, ρ * cos θ, ρ * sin θ, rp, rm, hsm, by positivity, ?_, hrm.le, hr, ?_⟩
    · rw [abs_of_pos (by positivity)]
      have := (le_div_iff₀ hρ).mp h₂
      linarith
    · have hcd : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * hcs
      apply Polynomial.eq_of_infinite_eval_eq
      refine Set.Infinite.mono (s := {z : ℝ | z ≠ 0}) (fun z hz => ?_)
        (Set.finite_singleton 0).infinite_compl
      simp only [Set.mem_ofPred_eq] at hz ⊢
      rw [eval_reverse_negativeCone A B δ x z hz, hfac, hcd]
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one]
      field_simp

/-- The root data of the transposed symbol `(B, A)` are the reciprocals. -/
private theorem negativeCone_transpose {A B δ x rm rp ρ θ sp sm : ℝ} (hrm : rm ≠ 0)
    (hrp : rp ≠ 0) (hρ : ρ ≠ 0) (hsp : sp ≠ 0) (hsm : sm ≠ 0)
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm))) :
    negativeConeSexticReal B A δ - C x * X ^ 3 = C (-A) * ((X + C (1 / sm)) * (X - C (1 / sp)) *
      (X ^ 2 - C (2 * (1 / ρ) * cos θ) * X + C ((1 / ρ) ^ 2)) * (X - C (1 / rp)) *
        (X + C (1 / rm))) := by
  have hA := eval_zero_of_roots hfac
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := {z : ℝ | z ≠ 0}) (fun z hz => ?_)
    (Set.finite_singleton 0).infinite_compl
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [eval_reverse_negativeCone A B δ x z hz, hfac, hA]
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow]
  field_simp
  ring

private theorem aeval_quadratic_eq_zero (ρ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    aeval ((ρ : ℂ) * (c + s * Complex.I)) (X ^ 2 - C (2 * ρ * c) * X + C (ρ ^ 2)) = 0 := by
  have h : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) = 1 := by rw [hcs, Complex.ofReal_one]
  push_cast at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
  push_cast
  linear_combination (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 * Complex.I_sq - (ρ : ℂ) ^ 2 * h

/-- The nonreal root `ρ e^{iθ}` of a factorization of the issue's shape. -/
private theorem aeval_eq_zero_of_roots {A B δ x rm rp ρ θ sp sm : ℝ}
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm))) :
    aeval ((ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I))
      (negativeConeSexticReal A B δ - C x * X ^ 3) = 0 := by
  have hfac' : negativeConeSexticReal A B δ - C x * X ^ 3 =
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) *
        (C (-B) * ((X + C rm) * (X - C rp) * (X - C sp) * (X + C sm))) := by
    rw [hfac]
    ring
  rw [hfac', map_mul (aeval _) _ _, aeval_quadratic_eq_zero ρ _ _ (cos_sq_add_sin_sq θ),
    zero_mul]

/-- `z³ (b(z) - x)` is positive on `(0, ∞)` exactly between `r₊` and `s₊`. -/
private theorem mem_Ioo_of_eval_pos {A B δ x rm rp ρ θ sp sm z : ℝ} (hB : 0 < B)
    (hrm : 0 < rm) (hsm : 0 < sm) (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθ : θ < π) (hrs : rp ≤ sp)
    (hz : 0 < z)
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm)))
    (hpos : 0 < eval z (negativeConeSexticReal A B δ - C x * X ^ 3)) : rp < z ∧ z < sp := by
  rw [hfac] at hpos
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow] at hpos
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ
  have hq : 0 < z ^ 2 - 2 * ρ * cos θ * z + ρ ^ 2 := by
    have : z ^ 2 - 2 * ρ * cos θ * z + ρ ^ 2 = (z - ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 := by
      linear_combination -ρ ^ 2 * cos_sq_add_sin_sq θ
    rw [this]
    positivity
  have hK : 0 < B * (z + rm) * (z ^ 2 - 2 * ρ * cos θ * z + ρ ^ 2) * (z + sm) := by positivity
  have hneg : (z - rp) * (z - sp) < 0 := by
    have : 0 < B * (z + rm) * (z ^ 2 - 2 * ρ * cos θ * z + ρ ^ 2) * (z + sm) *
        (-((z - rp) * (z - sp))) := by linarith
    linarith [pos_of_mul_pos_right this hK.le]
  constructor
  · by_contra h
    push Not at h
    nlinarith
  · by_contra h
    push Not at h
    nlinarith

/-- The separation inequalities for `ρ ≥ 1`, from the certificate. -/
private theorem sep_ineqs_of_roots {A B δ x rm rp ρ θ sp sm : ℝ} (hB : 0 < B) (hδ : 0 ≤ δ)
    (hxL : x < 8 * (A + B) + 2 * δ) (hrm : 0 < rm) (hr : rm ≤ rp) (hrs : rp ≤ sp)
    (hsm : 0 < sm) (hρ : 1 ≤ ρ) (hθ0 : 0 < θ) (hθ : θ < π / 2)
    (hfac : negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm))) :
    cos θ + sin θ ≤ ρ / rp ∧ cos θ + sin θ ≤ sp / ρ := by
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ⟩
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hρ0 : 0 < ρ := by linarith
  have hrp : 0 < rp := hrm.trans_le hr
  obtain ⟨h1, h2⟩ := eval_pos_of_negativeCone_root hB hδ hρ hcos hsin (cos_sq_add_sin_sq θ) hxL
    (aeval_eq_zero_of_roots hfac)
  have hθπ : θ < π := by linarith [pi_pos]
  have i1 := (mem_Ioo_of_eval_pos hB hrm hsm hρ0 hθ0 hθπ hrs (by positivity) hfac h1).1
  have i2 := (mem_Ioo_of_eval_pos hB hrm hsm hρ0 hθ0 hθπ hrs (by positivity) hfac h2).2
  constructor
  · rw [lt_div_iff₀ (by positivity)] at i1
    rw [le_div_iff₀ hrp]
    linarith
  · rw [le_div_iff₀ hρ0]
    linarith

/-- The sextic `z³ (b(z) - x)` evaluated. -/
private theorem eval_negativeCone (A B δ x z : ℝ) :
    eval z (negativeConeSexticReal A B δ - C x * X ^ 3) =
      -A + (δ + 6 * A + 3 * B) * z ^ 2 - x * z ^ 3 + (δ + 3 * A + 6 * B) * z ^ 4 - B * z ^ 6 := by
  simp only [negativeConeSexticReal, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Its derivative evaluated. -/
private theorem eval_derivative_negativeCone (A B δ x z : ℝ) :
    eval z (derivative (negativeConeSexticReal A B δ - C x * X ^ 3)) =
      2 * (δ + 6 * A + 3 * B) * z - 3 * x * z ^ 2 + 4 * (δ + 3 * A + 6 * B) * z ^ 3 -
        6 * B * z ^ 5 := by
  simp [negativeConeSexticReal]
  ring

/-- At a positive root `z` of `z³ (b(z) - x)` with `x < L`, the derivative has the sign of
`1 - z`: the roots on `(0, 1)` are increasing crossings and those on `(1, ∞)` decreasing ones. -/
private theorem derivative_pos_of_isRoot {A B δ x z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hxL : x < 8 * (A + B) + 2 * δ) (hz : 0 < z)
    (hr : eval z (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    0 < (1 - z) * eval z (derivative (negativeConeSexticReal A B δ - C x * X ^ 3)) := by
  rw [eval_negativeCone] at hr
  rw [eval_derivative_negativeCone]
  have hM : (z - 1) ^ 2 * ((z - 1) * (A * (3 * z + 1) - B * z ^ 2 * (z + 3)) + δ * z ^ 2) =
      -((8 * (A + B) + 2 * δ - x) * z ^ 3) := by
    linear_combination hr
  have hz3 : 0 < (8 * (A + B) + 2 * δ - x) * z ^ 3 := mul_pos (by linarith) (by positivity)
  have hz1 : z - 1 ≠ 0 := by
    intro h
    rw [h] at hM
    linarith
  have hMneg : (z - 1) * (A * (3 * z + 1) - B * z ^ 2 * (z + 3)) + δ * z ^ 2 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sq_nonneg (z - 1)) h]
  have hK : 0 < 3 * B * z ^ 4 - (3 * A + 3 * B + δ) * z ^ 2 + 3 * A := by
    by_contra h
    push Not at h
    have : 0 ≤ A * (z - 1) ^ 2 + B * z ^ 2 * (z - 1) ^ 2 + δ / 3 * z ^ 2 := by positivity
    nlinarith
  have hzd : z * (2 * (δ + 6 * A + 3 * B) * z - 3 * x * z ^ 2 + 4 * (δ + 3 * A + 6 * B) * z ^ 3 -
      6 * B * z ^ 5) = (1 - z ^ 2) * (3 * B * z ^ 4 - (3 * A + 3 * B + δ) * z ^ 2 + 3 * A) := by
    linear_combination 3 * hr
  have hpos : 0 < z * ((1 - z) * (2 * (δ + 6 * A + 3 * B) * z - 3 * x * z ^ 2 +
      4 * (δ + 3 * A + 6 * B) * z ^ 3 - 6 * B * z ^ 5)) := by
    have e : z * ((1 - z) * (2 * (δ + 6 * A + 3 * B) * z - 3 * x * z ^ 2 +
        4 * (δ + 3 * A + 6 * B) * z ^ 3 - 6 * B * z ^ 5)) =
        (z - 1) ^ 2 * (1 + z) * (3 * B * z ^ 4 - (3 * A + 3 * B + δ) * z ^ 2 + 3 * A) := by
      linear_combination (1 - z) * hzd
    rw [e]
    have : 0 < (z - 1) ^ 2 := by positivity
    positivity
  exact pos_of_mul_pos_right hpos hz.le

/-- Two roots of a real polynomial cannot both be increasing crossings with no root of the
other kind between them. -/
private theorem not_lt_of_isRoot {p : ℝ[X]} {z₁ z₂ : ℝ} (h₁ : p.IsRoot z₁) (h₂ : p.IsRoot z₂)
    (hd : ∀ z ∈ Set.Icc z₁ z₂, p.IsRoot z → 0 < eval z (derivative p)) : ¬ z₁ < z₂ := by
  intro h12
  have hp : p ≠ 0 := by
    rintro rfl
    have := hd z₁ ⟨le_rfl, h12.le⟩ h₁
    simp at this
  set S := p.roots.toFinset.filter (fun z => z₁ < z ∧ z ≤ z₂) with hS
  have hz₂S : z₂ ∈ S := by
    rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp]
    exact ⟨h₂, h12, le_rfl⟩
  have hmS := S.min'_mem ⟨z₂, hz₂S⟩
  set m := S.min' ⟨z₂, hz₂S⟩ with hm
  rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp] at hmS
  obtain ⟨hmr, hm1, hm2⟩ := hmS
  have hmin : ∀ w, z₁ < w → w < m → ¬ p.IsRoot w := by
    intro w hw1 hw2 hwr
    have hwS : w ∈ S := by
      rw [hS, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp]
      exact ⟨hwr, hw1, by linarith⟩
    exact absurd (S.min'_le w hwS) (not_le.mpr hw2)
  have hp1 : (X - C z₁) * (p /ₘ (X - C z₁)) = p := mul_divByMonic_eq_iff_isRoot.mpr h₁
  have hr1 : (p /ₘ (X - C z₁)).IsRoot m := by
    have h := hmr
    rw [← hp1, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hm1.ne')
  have hp2 : (X - C m) * ((p /ₘ (X - C z₁)) /ₘ (X - C m)) = p /ₘ (X - C z₁) :=
    mul_divByMonic_eq_iff_isRoot.mpr hr1
  set q := (p /ₘ (X - C z₁)) /ₘ (X - C m)
  have hpq : p = (X - C z₁) * ((X - C m) * q) := by rw [hp2, hp1]
  have d1 : eval z₁ (derivative p) = (z₁ - m) * eval z₁ q := by
    rw [hpq]
    simp [derivative_mul]
  have d2 : eval m (derivative p) = (m - z₁) * eval m q := by
    rw [hpq]
    simp [derivative_mul]
  have hq1 : eval z₁ q < 0 := by
    have := hd z₁ ⟨le_rfl, h12.le⟩ h₁
    rw [d1] at this
    nlinarith
  have hq2 : 0 < eval m q := by
    have := hd m ⟨hm1.le, hm2⟩ hmr
    rw [d2] at this
    exact pos_of_mul_pos_right this (by linarith)
  obtain ⟨w, hw, hwq⟩ := intermediate_value_Ioo hm1.le q.continuous.continuousOn ⟨hq1, hq2⟩
  have hwq' : eval w q = 0 := hwq
  apply hmin w hw.1 hw.2
  rw [IsRoot, hpq, eval_mul, eval_mul, hwq', mul_zero, mul_zero]

/-- Positive roots of `z³ (b(z) - x)` in `(0, 1)` are unique. -/
private theorem eq_of_isRoot_of_lt_one {A B δ x z₁ z₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hxL : x < 8 * (A + B) + 2 * δ) (h₁ : z₁ ∈ Set.Ioo 0 1)
    (h₂ : z₂ ∈ Set.Ioo 0 1) (hr₁ : eval z₁ (negativeConeSexticReal A B δ - C x * X ^ 3) = 0)
    (hr₂ : eval z₂ (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) : z₁ = z₂ := by
  have hd : ∀ z ∈ Set.Ioo (0 : ℝ) 1, (negativeConeSexticReal A B δ - C x * X ^ 3).IsRoot z →
      0 < eval z (derivative (negativeConeSexticReal A B δ - C x * X ^ 3)) := fun z hz hr =>
    pos_of_mul_pos_right (derivative_pos_of_isRoot hA hB hδ hxL hz.1 hr) (by linarith [hz.2])
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · exact absurd h (not_lt_of_isRoot hr₁ hr₂ fun z hz =>
      hd z ⟨by linarith [h₁.1, hz.1], by linarith [h₂.2, hz.2]⟩)
  · exact h
  · exact absurd h (not_lt_of_isRoot hr₂ hr₁ fun z hz =>
      hd z ⟨by linarith [h₂.1, hz.1], by linarith [h₁.2, hz.2]⟩)

/-- Roots of `z³ (b(z) - x)` in `(1, ∞)` are unique. -/
private theorem eq_of_isRoot_of_one_lt {A B δ x z₁ z₂ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hxL : x < 8 * (A + B) + 2 * δ) (h₁ : 1 < z₁) (h₂ : 1 < z₂)
    (hr₁ : eval z₁ (negativeConeSexticReal A B δ - C x * X ^ 3) = 0)
    (hr₂ : eval z₂ (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) : z₁ = z₂ := by
  have hd : ∀ z, 1 < z → (negativeConeSexticReal A B δ - C x * X ^ 3).IsRoot z →
      0 < eval z (derivative (-(negativeConeSexticReal A B δ - C x * X ^ 3))) := by
    intro z hz hr
    have := derivative_pos_of_isRoot hA hB hδ hxL (by linarith) hr
    rw [derivative_neg, eval_neg]
    nlinarith
  have hneg : ∀ z, eval z (negativeConeSexticReal A B δ - C x * X ^ 3) = 0 →
      (-(negativeConeSexticReal A B δ - C x * X ^ 3)).IsRoot z := fun z h => by
    rw [IsRoot, eval_neg, h, neg_zero]
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · exact absurd h (not_lt_of_isRoot (hneg _ hr₁) (hneg _ hr₂) fun z hz hr =>
      hd z (by linarith [hz.1]) (by rw [IsRoot, eval_neg, neg_eq_zero] at hr; exact hr))
  · exact h
  · exact absurd h (not_lt_of_isRoot (hneg _ hr₂) (hneg _ hr₁) fun z hz hr =>
      hd z (by linarith [hz.1]) (by rw [IsRoot, eval_neg, neg_eq_zero] at hr; exact hr))

/-- `f_x(-z) = f_{-x}(z)`. -/
private theorem eval_negativeCone_neg (A B δ x z : ℝ) :
    eval (-z) (negativeConeSexticReal A B δ - C x * X ^ 3) =
      eval z (negativeConeSexticReal A B δ - C (-x) * X ^ 3) := by
  rw [eval_negativeCone, eval_negativeCone]
  ring

/-- `f_x'(-z) = -f_{-x}'(z)`. -/
private theorem eval_derivative_negativeCone_neg (A B δ x z : ℝ) :
    eval (-z) (derivative (negativeConeSexticReal A B δ - C x * X ^ 3)) =
      -eval z (derivative (negativeConeSexticReal A B δ - C (-x) * X ^ 3)) := by
  rw [eval_derivative_negativeCone, eval_derivative_negativeCone]
  ring

/-- All real roots of `z³ (b(z) - x)` are simple for `0 < x < L`. -/
private theorem eval_derivative_ne_zero {A B δ x z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hx : 0 < x) (hxL : x < 8 * (A + B) + 2 * δ)
    (hr : eval z (negativeConeSexticReal A B δ - C x * X ^ 3) = 0) :
    eval z (derivative (negativeConeSexticReal A B δ - C x * X ^ 3)) ≠ 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [← neg_neg z, eval_derivative_negativeCone_neg, neg_ne_zero]
    rw [← neg_neg z, eval_negativeCone_neg] at hr
    have := derivative_pos_of_isRoot hA hB hδ (by linarith) (neg_pos.mpr h) hr
    intro h0
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  · rw [eval_negativeCone] at hr
    linarith
  · have := derivative_pos_of_isRoot hA hB hδ hxL h hr
    intro h0
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this

/-- The derivative vanishes at a double root. -/
private theorem eval_derivative_sq_mul (u : ℝ) (h : ℝ[X]) :
    eval u (derivative ((X - C u) ^ 2 * h)) = 0 := by
  simp [derivative_mul, derivative_X_sub_C_sq]

/-- Splitting off a real root from a polynomial. -/
private theorem isRoot_divByMonic {p : ℝ[X]} {a b : ℝ} (hab : b ≠ a) (ha : p.IsRoot a)
    (hb : p.IsRoot b) : (p /ₘ (X - C a)).IsRoot b := by
  have h := hb
  rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

/-- **Root geometry of `z³ (b(z) - x)`** for `0 < x < L` (RealRooted issue #2157, comment of
2026-10-30). The sextic factors as `-B (z + r₋)(z - r₊)(z² - 2ρ cos θ z + ρ²)(z - s₊)(z + s₋)` with
`0 < r₋ < r₊ < 1 < s₊ < s₋`, `ρ > 0` and `0 < θ < π / 2`. The four real roots come from the
intermediate value theorem. They are simple and they are the only real roots, because at a
positive root `z` with `x < L` the derivative has the sign of `1 - z`; hence the remaining quadratic
factor has a negative discriminant. Its roots are in the right half-plane by
`cos_pos_of_negativeCone_root`. -/
theorem exists_negativeCone_roots {A B δ x : ℝ} (hA : 0 < A) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hx : 0 < x) (hxL : x < 8 * (A + B) + 2 * δ) :
    ∃ rm rp ρ θ sp sm : ℝ, 0 < rm ∧ rm < rp ∧ rp < 1 ∧ 1 < sp ∧ sp < sm ∧ 0 < ρ ∧ 0 < θ ∧
      θ < π / 2 ∧ negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) *
        (X - C rp) * (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm)) := by
  obtain ⟨f, hf⟩ : ∃ f, f = negativeConeSexticReal A B δ - C x * X ^ 3 := ⟨_, rfl⟩
  rw [← hf]
  have hev (z : ℝ) : eval z f = -A + (δ + 6 * A + 3 * B) * z ^ 2 - x * z ^ 3 +
      (δ + 3 * A + 6 * B) * z ^ 4 - B * z ^ 6 := hf ▸ eval_negativeCone A B δ x z
  have hU0 : 0 < δ + 6 * A + 3 * B := by positivity
  have hneg (z : ℝ) : eval (-z) f = eval z f + 2 * x * z ^ 3 := by
    rw [hev, hev]
    ring
  have h0 : eval 0 f < 0 := by
    rw [hev]
    linarith
  -- the four real roots
  obtain ⟨rp, ⟨hrp0, hrp1⟩, hrp⟩ := intermediate_value_Ioo zero_le_one
    f.continuous.continuousOn ⟨h0, by rw [hev]; linarith⟩
  replace hrp : eval rp f = 0 := hrp
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * δ + 9 * A + 9 * B) / B + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (2 * δ + 9 * A + 9 * B) / B := by positivity
    linarith
  have hBM : 2 * δ + 9 * A + 9 * B < B * M ^ 2 := by
    have h1 : B * M = 2 * δ + 9 * A + 9 * B + B := by
      rw [hM]
      field_simp
    nlinarith
  have hfM : eval M f < 0 := by
    rw [hev]
    have h4 : M ^ 2 ≤ M ^ 4 := by nlinarith
    have h4' : 0 < M ^ 4 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hBM h4', mul_le_mul_of_nonneg_left h4 hU0.le,
      pow_pos (by linarith : (0 : ℝ) < M) 3]
  obtain ⟨sp, ⟨hsp1, -⟩, hsp⟩ := intermediate_value_Ioo' hM1 f.continuous.continuousOn
    ⟨hfM, by rw [hev]; linarith⟩
  replace hsp : eval sp f = 0 := hsp
  have hfrp : 0 < eval (-rp) f := by
    rw [hneg, hrp]
    positivity
  obtain ⟨zm, ⟨hzm1, hzm2⟩, hzm⟩ := intermediate_value_Ioo' (by linarith : -rp ≤ 0)
    f.continuous.continuousOn ⟨h0, hfrp⟩
  replace hzm : eval zm f = 0 := hzm
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = sp + (2 * δ + 9 * A + 9 * B + x) / B + 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by
    have : 0 ≤ (2 * δ + 9 * A + 9 * B + x) / B := by positivity
    linarith
  have hBM' : 2 * δ + 9 * A + 9 * B + x < B * M' ^ 2 := by
    have h1 : B * M' = B * sp + (2 * δ + 9 * A + 9 * B + x) + B := by
      rw [hM']
      field_simp
    nlinarith [mul_nonneg (mul_nonneg hB.le (by linarith : (0 : ℝ) ≤ M'))
      (by linarith : (0 : ℝ) ≤ M' - 1)]
  have hM'sp : sp < M' := by
    have : 0 ≤ (2 * δ + 9 * A + 9 * B + x) / B := by positivity
    linarith
  have hfM' : eval (-M') f < 0 := by
    have he : eval (-M') f = -A + (δ + 6 * A + 3 * B) * M' ^ 2 + x * M' ^ 3 +
        (δ + 3 * A + 6 * B) * M' ^ 4 - B * M' ^ 6 := by
      rw [hev]
      ring
    have h4 : M' ^ 2 ≤ M' ^ 4 := by nlinarith
    have h3 : M' ^ 3 ≤ M' ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < M') 3]
    have h4' : 0 < M' ^ 4 := by positivity
    have hb1 := mul_le_mul_of_nonneg_left h4 hU0.le
    have hb2 := mul_le_mul_of_nonneg_left h3 hx.le
    have hb3 := mul_lt_mul_of_pos_left hBM' h4'
    have e3 : M' ^ 4 * (B * M' ^ 2) = B * M' ^ 6 := by ring
    rw [he]
    linarith
  have hfsp : 0 < eval (-sp) f := by
    rw [hneg, hsp]
    have : 0 < sp := by linarith
    positivity
  obtain ⟨zs, ⟨hzs1, hzs2⟩, hzs⟩ := intermediate_value_Ioo (neg_le_neg hM'sp.le)
    f.continuous.continuousOn ⟨hfM', hfsp⟩
  replace hzs : eval zs f = 0 := hzs
  set rm := -zm with hrm
  set sm := -zs with hsm
  have hrm0 : 0 < rm := by linarith
  have hrmp : rm < rp := by linarith
  have hsms : sp < sm := by linarith
  have hzm' : zm = -rm := by rw [hrm, neg_neg]
  have hzs' : zs = -sm := by rw [hsm, neg_neg]
  rw [hzm'] at hzm
  rw [hzs'] at hzs
  -- splitting off the four real roots
  have e1 : (X - C rp) * (f /ₘ (X - C rp)) = f := mul_divByMonic_eq_iff_isRoot.mpr hrp
  have r1 := isRoot_divByMonic (by linarith) hrp hsp
  have e2 := mul_divByMonic_eq_iff_isRoot.mpr r1
  have r2 := isRoot_divByMonic (by linarith) r1
    (isRoot_divByMonic (by linarith) hrp hzm)
  have e3 := mul_divByMonic_eq_iff_isRoot.mpr r2
  have r3 := isRoot_divByMonic (by linarith) r2 (isRoot_divByMonic (by linarith) r1
    (isRoot_divByMonic (by linarith) hrp hzs))
  have e4 := mul_divByMonic_eq_iff_isRoot.mpr r3
  set g := (((f /ₘ (X - C rp)) /ₘ (X - C sp)) /ₘ (X - C (-rm))) /ₘ (X - C (-sm)) with hg
  set P4 := (X - C rp) * ((X - C sp) * ((X - C (-rm)) * (X - C (-sm)))) with hP4
  have hfP : f = P4 * g := by
    rw [hP4, ← e1, ← e2, ← e3, ← e4]
    ring
  -- the remaining quadratic factor
  have hP4m : P4.Monic := (monic_X_sub_C _).mul ((monic_X_sub_C _).mul
    ((monic_X_sub_C _).mul (monic_X_sub_C _)))
  have hP4d : P4.natDegree = 4 := by
    rw [hP4]
    compute_degree!
  have hf6 : f.natDegree = 6 := by
    rw [hf, negativeConeSexticReal]
    compute_degree!
    exact hB.ne'
  have hlc : f.leadingCoeff = -B := by
    rw [leadingCoeff, hf6, hf, negativeConeSexticReal]
    simp only [coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C]
    norm_num
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfP
    rw [hfP, eval_zero] at h0
    exact lt_irrefl 0 h0
  have hgd : g.natDegree = 2 := by
    have := hP4m.natDegree_mul' hg0
    rw [← hfP, hf6, hP4d] at this
    lia
  have hg2 : g.coeff 2 = -B := by
    rw [← hlc, hfP, leadingCoeff_mul, hP4m.leadingCoeff, one_mul, leadingCoeff, hgd]
  have hgexp : g = C (g.coeff 0) + C (g.coeff 1) * X + C (g.coeff 2) * X ^ 2 := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow g, hgd]
    simp [Finset.sum_range_succ]
  obtain ⟨p, hp⟩ : ∃ p, p = g.coeff 1 / (-B) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = g.coeff 0 / (-B) := ⟨_, rfl⟩
  have hgq : g = C (-B) * (X ^ 2 + C p * X + C m) := by
    have hB' : -B ≠ 0 := by linarith
    have e1 : g.coeff 1 = -B * p := by
      rw [hp]
      field_simp
    have e0 : g.coeff 0 = -B * m := by
      rw [hm]
      field_simp
    rw [hgexp, hg2, e1, e0]
    simp only [map_mul]
    ring
  -- its discriminant is negative: all real roots of `f` are the four simple ones above
  have hdisc : p ^ 2 < 4 * m := by
    by_contra hd
    push Not at hd
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (-p + √(p ^ 2 - 4 * m)) / 2 := ⟨_, rfl⟩
    have hu : u ^ 2 + p * u + m = 0 := by
      have := Real.sq_sqrt (by linarith : 0 ≤ p ^ 2 - 4 * m)
      rw [hu_def]
      linear_combination this / 4
    have hgu : g.IsRoot u := by
      rw [IsRoot, hgq]
      simp only [eval_mul, eval_add, eval_C, eval_pow, eval_X]
      rw [hu, mul_zero]
    have hfu : eval u f = 0 := by
      rw [hfP, eval_mul, hgu.eq_zero, mul_zero]
    have hP : ∀ z, eval z (negativeConeSexticReal A B δ - C (-x) * X ^ 3) =
        eval (-z) f := fun z => by rw [hf, eval_negativeCone_neg]
    have hcases : u = rp ∨ u = sp ∨ u = -rm ∨ u = -sm := by
      rcases lt_trichotomy u 0 with h | h | h
      · have hr' : eval (-u) (negativeConeSexticReal A B δ - C (-x) * X ^ 3) = 0 := by
          rw [hP, neg_neg, hfu]
        have hrmr : eval rm (negativeConeSexticReal A B δ - C (-x) * X ^ 3) = 0 := by
          rw [hP, hzm]
        have hsmr : eval sm (negativeConeSexticReal A B δ - C (-x) * X ^ 3) = 0 := by
          rw [hP, hzs]
        have hxL' : -x < 8 * (A + B) + 2 * δ := by linarith
        rcases lt_trichotomy (-u) 1 with h' | h' | h'
        · right; right; left
          have := eq_of_isRoot_of_lt_one hA hB hδ hxL' ⟨neg_pos.mpr h, h'⟩
            ⟨hrm0, by linarith⟩ hr' hrmr
          linarith
        · exfalso
          rw [h', eval_negativeCone] at hr'
          linarith
        · right; right; right
          have := eq_of_isRoot_of_one_lt hA hB hδ hxL' h' (by linarith) hr' hsmr
          linarith
      · exfalso
        rw [h] at hfu
        linarith
      · rcases lt_trichotomy u 1 with h' | h' | h'
        · left
          exact eq_of_isRoot_of_lt_one hA hB hδ hxL ⟨h, h'⟩ ⟨hrp0, hrp1⟩ (hf ▸ hfu) (hf ▸ hrp)
        · exfalso
          rw [h', hev] at hfu
          linarith
        · right; left
          exact eq_of_isRoot_of_one_lt hA hB hδ hxL h' hsp1 (hf ▸ hfu) (hf ▸ hsp)
    obtain ⟨P3, hP3⟩ : ∃ P3, P4 = (X - C u) * P3 := by
      rcases hcases with h | h | h | h
      · exact ⟨(X - C sp) * ((X - C (-rm)) * (X - C (-sm))), by rw [hP4, h]⟩
      · exact ⟨(X - C rp) * ((X - C (-rm)) * (X - C (-sm))), by rw [hP4, h]; ring⟩
      · exact ⟨(X - C rp) * ((X - C sp) * (X - C (-sm))), by rw [hP4, h]; ring⟩
      · exact ⟨(X - C rp) * ((X - C sp) * (X - C (-rm))), by rw [hP4, h]; ring⟩
    have e := mul_divByMonic_eq_iff_isRoot.mpr hgu
    have hsq : f = (X - C u) ^ 2 * (P3 * (g /ₘ (X - C u))) := by
      calc f = P4 * g := hfP
        _ = ((X - C u) * P3) * ((X - C u) * (g /ₘ (X - C u))) := by rw [← hP3, e]
        _ = (X - C u) ^ 2 * (P3 * (g /ₘ (X - C u))) := by ring
    have := eval_derivative_ne_zero hA hB hδ hx hxL (z := u) (by rw [← hf]; exact hfu)
    rw [← hf, hsq, eval_derivative_sq_mul] at this
    exact this rfl
  -- the central conjugate pair
  have hm0 : 0 < m := by nlinarith [sq_nonneg p]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √m := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ Real.sqrt_pos.mpr hm0
  have hρ2 : ρ ^ 2 = m := hρ ▸ Real.sq_sqrt hm0.le
  obtain ⟨cθ, hcθ⟩ : ∃ cθ, cθ = -p / (2 * ρ) := ⟨_, rfl⟩
  have hc2 : cθ ^ 2 < 1 := by
    have : cθ ^ 2 * (4 * m) = p ^ 2 := by
      rw [hcθ, ← hρ2]
      field_simp
      ring
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4 * m)
    linarith
  obtain ⟨hcm1, hc1⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one cθ).mp hc2)
  have hcos : cos (arccos cθ) = cθ := cos_arccos hcm1.le hc1.le
  have hθ0 : 0 < arccos cθ := arccos_pos.mpr hc1
  have hθπ : arccos cθ < π := arccos_lt_pi.mpr hcm1
  have hp' : p = -(2 * ρ * cos (arccos cθ)) := by
    rw [hcos, hcθ]
    field_simp
  have hfac : f = C (-B) * ((X + C rm) * (X - C rp) *
      (X ^ 2 - C (2 * ρ * cos (arccos cθ)) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm)) := by
    rw [hfP, hgq, hP4, hp', hρ2]
    simp only [map_neg]
    ring
  have hroot := aeval_eq_zero_of_roots (hf ▸ hfac)
  have hcpos := cos_pos_of_negativeCone_root hA hB hδ hx hρ0 (cos_sq_add_sin_sq _)
    (sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne' hroot
  exact ⟨rm, rp, ρ, arccos cθ, sp, sm, hrm0, hrmp, hrp1, hsp1, hsms, hρ0, hθ0,
    arccos_lt_pi_div_two.mpr (hcos ▸ hcpos), hfac⟩

/-- **The separation premise of RealRooted issue #2157 holds on the whole interval** `0 < x < L`,
for `(A, B)` and for `(B, A)`. For `ρ ≥ 1` this is the certificate `eval_pos_of_negativeCone_root`;
for `ρ < 1` it is the same argument for the transposed symbol, whose roots are the reciprocals. -/
theorem negativeConeSeparated_of_mem_Ioo {A B δ x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hx : 0 < x) (hxL : x < 8 * (A + B) + 2 * δ) :
    NegativeConeSeparated A B δ x ∧ NegativeConeSeparated B A δ x := by
  obtain ⟨rm, rp, ρ, θ, sp, sm, hrm, hr, hrp1, hsp1, hs, hρ, hθ0, hθ, hfac⟩ :=
    exists_negativeCone_roots hA hB hδ hx hxL
  have hrp : 0 < rp := by linarith
  have hsp : 0 < sp := by linarith
  have hsm : 0 < sm := by linarith
  rcases le_total 1 ρ with h1 | h1
  · obtain ⟨i1, i2⟩ := sep_ineqs_of_roots hB hδ hxL hrm hr.le (by linarith) hsm h1 hθ0 hθ hfac
    exact negativeConeSeparated_of_roots hrm hr.le hρ hθ0 hθ hsp hs.le hfac i1 i2
  · have hfac' := negativeCone_transpose hrm.ne' hrp.ne' hρ.ne' hsp.ne' hsm.ne' hfac
    obtain ⟨i1, i2⟩ := sep_ineqs_of_roots hA hδ (by linarith) (by positivity)
      (one_div_le_one_div_of_le hsp hs.le) (one_div_le_one_div_of_le hrp (by linarith))
      (by positivity) (one_le_one_div hρ h1) hθ0 hθ hfac'
    exact (negativeConeSeparated_of_roots (by positivity) (one_div_le_one_div_of_le hsp hs.le)
      (by positivity) hθ0 hθ (by positivity) (one_div_le_one_div_of_le hrm hr.le) hfac' i1
      i2).symm

/-- **All-size strict interlacing in the negative cone from the root-labelled premise**
(RealRooted issue #2157). This is `negativeConeCharpoly_strictInterlacing` with its hypothesis
replaced by the issue's form: at every `0 < x < L` the roots `-r₋, r₊, ρ e^{± iθ}, s₊, -s₋` of
`z³ (b(z) - x)` satisfy `ρ / r₊ ≥ cos θ + sin θ` and `s₊ / ρ ≥ cos θ + sin θ`. -/
theorem negativeConeCharpoly_strictInterlacing_of_roots {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (hroots : ∀ x, 0 < x → x < 8 * (A + B) + 2 * δ → ∃ rm rp ρ θ sp sm : ℝ,
      0 < rm ∧ rm ≤ rp ∧ 0 < ρ ∧ 0 < θ ∧ θ < π / 2 ∧ 0 < sp ∧ sp ≤ sm ∧
      negativeConeSexticReal A B δ - C x * X ^ 3 = C (-B) * ((X + C rm) * (X - C rp) *
        (X ^ 2 - C (2 * ρ * cos θ) * X + C (ρ ^ 2)) * (X - C sp) * (X + C sm)) ∧
      cos θ + sin θ ≤ ρ / rp ∧ cos θ + sin θ ≤ sp / ρ) (n : ℕ) :
    (negativeConeCharpoly A B δ (n + 1)).Splits ∧
      (negativeConeCharpoly A B δ (n + 1)).roots.Nodup ∧
      ∃ s : Fin (n + 1) → ℝ, ∃ t : Fin n → ℝ, StrictMono s ∧
        (∀ i, |s i| < 8 * (A + B) + 2 * δ ∧ (negativeConeCharpoly A B δ (n + 1)).IsRoot (s i)) ∧
        (∀ i, (negativeConeCharpoly A B δ n).IsRoot (t i)) ∧
        ∀ i : Fin n, s i.castSucc < t i ∧ t i < s i.succ := by
  refine negativeConeCharpoly_strictInterlacing hA hB hδ (fun x hx hxL => ?_) n
  obtain ⟨rm, rp, ρ, θ, sp, sm, hrm, hr, hρ, hθ0, hθ, hsp, hs, hfac, h₁, h₂⟩ := hroots x hx hxL
  exact negativeConeSeparated_of_roots hrm hr hρ hθ0 hθ hsp hs hfac h₁ h₂

/-- **All-size strict interlacing in the seven-diagonal negative cone** (RealRooted issue #2157,
"Paper theorem completed: the entire negative cone"). Let `A, B > 0`, `δ ≥ 0` and
`L = 8(A + B) + 2δ`. Every characteristic polynomial `P_{n+1}` of a finite section of
`b(z) = -A z⁻³ + (δ + 6A + 3B) z⁻¹ + (δ + 3A + 6B) z - B z³` splits over `ℝ` with simple roots `s`
in `(-L, L)`, and the roots `t` of `P_n` strictly interlace them. No hypothesis beyond the cone
conditions is needed: the separation premise is `negativeConeSeparated_of_mem_Ioo`. -/
theorem strictInterlacing_negativeConeCharpoly {A B δ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 ≤ δ) (n : ℕ) :
    (negativeConeCharpoly A B δ (n + 1)).Splits ∧
      (negativeConeCharpoly A B δ (n + 1)).roots.Nodup ∧
      ∃ s : Fin (n + 1) → ℝ, ∃ t : Fin n → ℝ, StrictMono s ∧
        (∀ i, |s i| < 8 * (A + B) + 2 * δ ∧ (negativeConeCharpoly A B δ (n + 1)).IsRoot (s i)) ∧
        (∀ i, (negativeConeCharpoly A B δ n).IsRoot (t i)) ∧
        ∀ i : Fin n, s i.castSucc < t i ∧ t i < s i.succ :=
  negativeConeCharpoly_strictInterlacing hA hB hδ
    (fun _ hx hxL => negativeConeSeparated_of_mem_Ioo hA hB hδ hx hxL) n

end RealRooted.Toeplitz
