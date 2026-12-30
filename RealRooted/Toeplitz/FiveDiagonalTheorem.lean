/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Toeplitz.BandedTraceMoments
import RealRooted.Toeplitz.FiveDiagonalPhase
import RealRooted.Toeplitz.BandedSpectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1 for balanced five-diagonal symbols: moments and assembly

Let `b(z) = Q(z) / z²` with `deg Q = 4`, `Q(0) ≠ 0`, and write `b_k = Q.coeff (k + 2)`, so
`b(z) = b₋₂ z⁻² + b₋₁ z⁻¹ + b₀ + b₁ z + b₂ z²`. Following Step 2 of the manuscript
*Real limiting spectra for balanced five-diagonal Toeplitz matrices* (RealRooted issue #2157),
put `p = b₁ b₋₁`, `q = b₂ b₋₂`, `u = b₂ b₋₁²`, `v = b₋₂ b₁²` and `R = u + v`.

## Main results

* `bandedMoment_centered_two`, `_three`, `_four`, `_six`: the trace moments of the centered
  symbol `b - b₀`: `τ₂ = 2 (p + q)`, `τ₃ = 3 R`, `τ₄ = 6 (p + q)² + 12 p q` and
  `τ₆ = 20 (p³ + q³) + 180 p q (p + q) + 15 R² - 30 p² q`.
* `im_coeff_eq_zero_of_im_bandedMoment`: **the complex moment reduction, first part.** If the
  moments `τ₀, …, τ₆` are real, then `b₀`, `p`, `q` and `R` are real.
* `real_or_conj_of_im_eq_zero`: **the complex moment reduction, second part.** If `p`, `q`,
  `R` are real and `b₂ b₋₂ ≠ 0`, then a geometric substitution `b_k ↦ η^k b_k` either makes
  the four outer coefficients real, or brings them to `b₂ = c`, `b₋₂ = conj c`, `b₁ = a`,
  `b₋₁ = ± a` with `a > 0`.
* `im_coeff_eq_zero_of_bandedLimitSet`: the first part under a real limiting spectrum, through
  `im_bandedMoment_eq_zero`.
* `not_forall_eq_bandedLimitSet`: the limiting spectrum is not a single point (moments of
  orders `1`, `2` and `4`).
* `exists_Icc_of_isPreconnected`: a real and connected `Λ` is a nondegenerate interval.
* `splits_charpoly_of_symmetrizable`: **Theorem 1, symmetrizable case**, unconditionally.
* `splits_charpoly_of_isPreconnected`: **Theorem 1 for real quartics, both cases**, with the
  connectedness of `Λ` as an explicit hypothesis (discharged in `FiveDiagonalUllman`).
* `im_roots_charpoly_of_isPreconnected`: **Theorem 1 for complex quartics**, reality of all
  finite spectra, with the same connectedness hypothesis.
* `bandedLimitSet_eq_Icc_of_mem_interior`: **Ullman's theorem for this family, reduced to one
  interior point**: for a real non-symmetrizable quartic with real `Λ`, one open interval in
  `Λ ∩ ℝ` already forces `Λ = [α, β]`.

## Implementation notes

In the complex case the substituted symbol is real (reduced to the real theorem), Hermitian
(every section is a Hermitian matrix), or anti-Hermitian,
`c z² + a z + b₀ - a z⁻¹ + conj c z⁻²`. The manuscript excludes the last form by a nonreal
equal-modulus arc through the real point `b₀ + c + conj c`. We argue instead that at a real
parameter the roots are paired by `z ↦ -1 / conj z`, so a real tie forces a root on the unit
circle, which must be `±1`. Hence a real `Λ` would be the single point `b₀ + c + conj c`,
contradicting `not_forall_eq_bandedLimitSet`.

The private helpers `E1`–`E4`, `prod_four`, `coeff_of_factor`, `prod_div_eq` and
`exists_equiv_of_prod_eq` are copied from `RealRooted.Toeplitz.FiveDiagonalLimit`, where they
are private.

## Deviation from the manuscript

Ullman's connectedness theorem enters here as the hypothesis `IsPreconnected Λ`; it is
proved for real `Λ` in `FiveDiagonalUllman`, which states the unconditional Theorem 1. It
is used only for real non-symmetrizable symbols, where
`bandedLimitSet_eq_Icc_of_mem_interior` reduces it to the existence of one interior point of
`Λ ∩ ℝ`. The symmetrizable case needs neither connectedness nor moments.
In the complex Hermitian case this file proves reality of the spectra; strict containment in
`(m, M)` is `roots_charpoly_mem_Ioo_of_im_eq_zero` in `FiveDiagonalHermitian`.
-/

public section

noncomputable section

open Polynomial Filter Topology Metric ComplexConjugate

namespace RealRooted.Toeplitz

/-! ### Moments of the centered symbol -/

/-- A quartic minus its middle term, written out. -/
private theorem sub_C_mul_X_sq_eq {R : Type*} [CommRing R] (Q : R[X]) (hN : Q.natDegree ≤ 4) :
    Q - C (Q.coeff 2) * X ^ 2 =
      C (Q.coeff 0) + C (Q.coeff 1) * X + C (Q.coeff 3) * X ^ 3 + C (Q.coeff 4) * X ^ 4 := by
  ext j
  rcases j with _ | _ | _ | _ | _ | j
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hj : Q.coeff (j + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    simp [hj]

private theorem centered_sq {R : Type*} [CommRing R] (a b c d : R) :
    (C a + C b * X + C c * X ^ 3 + C d * X ^ 4) ^ 2 =
      C (a ^ 2) * X ^ 0 + C (2 * a * b) * X ^ 1 + C (b ^ 2) * X ^ 2 + C (2 * a * c) * X ^ 3 +
      C (2 * a * d + 2 * b * c) * X ^ 4 + C (2 * b * d) * X ^ 5 + C (c ^ 2) * X ^ 6 +
      C (2 * c * d) * X ^ 7 + C (d ^ 2) * X ^ 8 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private theorem centered_cube {R : Type*} [CommRing R] (a b c d : R) :
    (C a + C b * X + C c * X ^ 3 + C d * X ^ 4) ^ 3 =
      C (a ^ 3) * X ^ 0 + C (3 * a ^ 2 * b) * X ^ 1 + C (3 * a * b ^ 2) * X ^ 2 +
      C (3 * a ^ 2 * c + b ^ 3) * X ^ 3 + C (3 * a ^ 2 * d + 6 * a * b * c) * X ^ 4 +
      C (6 * a * b * d + 3 * b ^ 2 * c) * X ^ 5 + C (3 * a * c ^ 2 + 3 * b ^ 2 * d) * X ^ 6 +
      C (6 * a * c * d + 3 * b * c ^ 2) * X ^ 7 + C (3 * a * d ^ 2 + 6 * b * c * d) * X ^ 8 +
      C (3 * b * d ^ 2 + c ^ 3) * X ^ 9 + C (3 * c ^ 2 * d) * X ^ 10 +
      C (3 * c * d ^ 2) * X ^ 11 + C (d ^ 3) * X ^ 12 := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Second centered moment.** `CT (b - b₀)² = 2 (p + q)`. -/
theorem bandedMoment_centered_two {R : Type*} [CommRing R] (Q : R[X]) (hN : Q.natDegree ≤ 4) :
    bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 2 =
      2 * (Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0) := by
  rw [bandedMoment, sub_C_mul_X_sq_eq Q hN, centered_sq]
  simp only [coeff_add, coeff_C_mul_X_pow]
  norm_num
  ring

/-- **Third centered moment.** `CT (b - b₀)³ = 3 R`. -/
theorem bandedMoment_centered_three {R : Type*} [CommRing R] (Q : R[X]) (hN : Q.natDegree ≤ 4) :
    bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 3 =
      3 * (Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2) := by
  rw [bandedMoment, sub_C_mul_X_sq_eq Q hN, centered_cube]
  simp only [coeff_add, coeff_C_mul_X_pow]
  norm_num
  ring

/-- **Fourth centered moment.** `CT (b - b₀)⁴ = 6 (p + q)² + 12 p q`. -/
theorem bandedMoment_centered_four {R : Type*} [CommRing R] (Q : R[X]) (hN : Q.natDegree ≤ 4) :
    bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 4 =
      6 * (Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0) ^ 2 +
        12 * (Q.coeff 3 * Q.coeff 1) * (Q.coeff 4 * Q.coeff 0) := by
  rw [bandedMoment, sub_C_mul_X_sq_eq Q hN, show ∀ P : R[X], P ^ 4 = P ^ 2 * P ^ 2 from
    fun P => by ring, centered_sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (_ : R[X]).coeff i * (_ : R[X]).coeff j)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C_mul_X_pow]
  norm_num
  ring

/-- **Sixth centered moment.**
`CT (b - b₀)⁶ = 20 (p³ + q³) + 180 p q (p + q) + 15 R² - 30 p² q`. -/
theorem bandedMoment_centered_six {R : Type*} [CommRing R] (Q : R[X]) (hN : Q.natDegree ≤ 4) :
    bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 6 =
      20 * ((Q.coeff 3 * Q.coeff 1) ^ 3 + (Q.coeff 4 * Q.coeff 0) ^ 3) +
        180 * (Q.coeff 3 * Q.coeff 1) * (Q.coeff 4 * Q.coeff 0) *
          (Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0) +
        15 * (Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2) ^ 2 -
        30 * (Q.coeff 3 * Q.coeff 1) ^ 2 * (Q.coeff 4 * Q.coeff 0) := by
  rw [bandedMoment, sub_C_mul_X_sq_eq Q hN, show ∀ P : R[X], P ^ 6 = P ^ 3 * P ^ 3 from
    fun P => by ring, centered_cube, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (_ : R[X]).coeff i * (_ : R[X]).coeff j)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_C_mul_X_pow]
  norm_num
  ring

/-! ### The complex moment reduction -/

/-- The algebra of Step 2: real `p + q`, `R`, `τ₄` and `τ₆` force real `p` and `q`. -/
private theorem conj_eq_of_moments {p q R : ℂ} (h2 : conj (p + q) = p + q)
    (h3 : conj R = R) (h4 : conj (6 * (p + q) ^ 2 + 12 * p * q) = 6 * (p + q) ^ 2 + 12 * p * q)
    (h6 : conj (20 * (p ^ 3 + q ^ 3) + 180 * p * q * (p + q) + 15 * R ^ 2 - 30 * p ^ 2 * q) =
      20 * (p ^ 3 + q ^ 3) + 180 * p * q * (p + q) + 15 * R ^ 2 - 30 * p ^ 2 * q) :
    conj p = p ∧ conj q = q := by
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, h3] at h2 h4 h6
  have e4 : conj p * conj q = p * q := by
    linear_combination h4 / 12 - (conj p + conj q + p + q) * h2 / 2
  have e6 : conj p ^ 2 * conj q = p ^ 2 * q := by
    linear_combination (-1 / 30 : ℂ) * h6 +
      (2 / 3 * ((conj p + conj q) ^ 2 + (conj p + conj q) * (p + q) + (p + q) ^ 2) +
        4 * (p * q)) * h2 + 4 * (conj p + conj q) * e4
  have hp : conj p = p := by
    by_cases hP : p * q = 0
    · rcases mul_eq_zero.1 hP with h | h
      · rw [h, map_zero]
      · rw [h, map_zero, add_zero, add_zero] at h2
        exact h2
    · exact mul_right_cancel₀ hP (by linear_combination e6 - conj p * e4)
  refine ⟨hp, ?_⟩
  rw [hp] at h2
  linear_combination h2

/-- **The complex moment reduction, first part (Step 2 of the manuscript).** If the trace
moments `τ₀, …, τ₆` of the quartic symbol `b(z) = Q(z) / z²` are real, then
`b₀ = Q.coeff 2`, `p = b₁ b₋₁`, `q = b₂ b₋₂` and `R = b₂ b₋₁² + b₋₂ b₁²` are real. -/
theorem im_coeff_eq_zero_of_im_bandedMoment (Q : ℂ[X]) (hN : Q.natDegree ≤ 4)
    (hτ : ∀ k ≤ 6, (bandedMoment Q 2 k).im = 0) :
    (Q.coeff 2).im = 0 ∧ (Q.coeff 3 * Q.coeff 1).im = 0 ∧ (Q.coeff 4 * Q.coeff 0).im = 0 ∧
      (Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2).im = 0 := by
  have hb0 : (Q.coeff 2).im = 0 := by
    have := hτ 1 (by norm_num)
    rwa [bandedMoment, pow_one, mul_one] at this
  have hconj (k : ℕ) (hk : k ≤ 6) :
      conj (bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 k) =
        bandedMoment (Q - C (Q.coeff 2) * X ^ 2) 2 k := by
    rw [bandedMoment_sub_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [map_mul, map_pow, map_neg, map_natCast, Complex.conj_eq_iff_im.2 hb0,
      Complex.conj_eq_iff_im.2 (hτ j (by lia))]
  have h2 := hconj 2 (by norm_num)
  have h3 := hconj 3 (by norm_num)
  have h4 := hconj 4 (by norm_num)
  have h6 := hconj 6 (by norm_num)
  rw [bandedMoment_centered_two Q hN] at h2
  rw [bandedMoment_centered_three Q hN] at h3
  rw [bandedMoment_centered_four Q hN] at h4
  rw [bandedMoment_centered_six Q hN] at h6
  have h2' : conj (Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0) =
      Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0 := by
    rw [map_mul, map_ofNat] at h2
    exact mul_left_cancel₀ two_ne_zero h2
  have h3' : conj (Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2) =
      Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2 := by
    rw [map_mul, map_ofNat] at h3
    exact mul_left_cancel₀ three_ne_zero h3
  obtain ⟨hp, hq⟩ := conj_eq_of_moments h2' h3' h4 h6
  exact ⟨hb0, Complex.conj_eq_iff_im.1 hp, Complex.conj_eq_iff_im.1 hq,
    Complex.conj_eq_iff_im.1 h3'⟩

/-- A real nonzero factor of a real product leaves a real cofactor. -/
private theorem im_eq_zero_of_mul {x y : ℂ} (hx : x.im = 0) (hx0 : x ≠ 0)
    (hxy : (x * y).im = 0) : y.im = 0 := by
  have hre : x.re ≠ 0 := fun h => hx0 (Complex.ext h hx)
  rw [Complex.mul_im, hx, zero_mul, add_zero] at hxy
  exact (mul_eq_zero.1 hxy).resolve_left hre

/-- **The complex moment reduction, second part (Step 2 of the manuscript).** Let
`q₀ = b₋₂`, `q₁ = b₋₁`, `q₃ = b₁`, `q₄ = b₂` with `q₀ q₄ ≠ 0`, and suppose that `p = q₃ q₁`,
`q = q₄ q₀` and `R = q₄ q₁² + q₀ q₃²` are real. Then either a geometric substitution
`b_k ↦ η^k b_k` makes all four outer coefficients real, or it brings them to the form
`b₂ = c`, `b₋₂ = conj c`, `b₁ = a`, `b₋₁ = ± a` with `a > 0`. -/
theorem real_or_conj_of_im_eq_zero {q₀ q₁ q₃ q₄ : ℂ} (h₀ : q₀ ≠ 0) (h₄ : q₄ ≠ 0)
    (hp : (q₃ * q₁).im = 0) (hq : (q₄ * q₀).im = 0) (hR : (q₄ * q₁ ^ 2 + q₀ * q₃ ^ 2).im = 0) :
    (∃ η : ℂ, η ≠ 0 ∧ (q₀ / η ^ 2).im = 0 ∧ (q₁ / η).im = 0 ∧ (η * q₃).im = 0 ∧
        (η ^ 2 * q₄).im = 0) ∨
      ∃ η c : ℂ, ∃ a σ : ℝ, η ≠ 0 ∧ 0 < a ∧ (σ = 1 ∨ σ = -1) ∧ η ^ 2 * q₄ = c ∧
        q₀ / η ^ 2 = conj c ∧ η * q₃ = a ∧ q₁ / η = σ * a := by
  by_cases hu : (q₄ * q₁ ^ 2).im = 0
  · -- `u` and `v` are real
    left
    have hv : (q₀ * q₃ ^ 2).im = 0 := by
      have := hR
      rw [Complex.add_im, hu, zero_add] at this
      exact this
    obtain ⟨η₀, hη₀⟩ := IsAlgClosed.exists_pow_nat_eq (conj q₄) two_pos
    have hη₀0 : η₀ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hη₀
      exact h₄ hη₀
    have hs : η₀ ^ 2 * q₄ = (Complex.normSq q₄ : ℂ) := by
      rw [hη₀, Complex.normSq_eq_conj_mul_self]
    have hs0 : (η₀ ^ 2 * q₄) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη₀0) h₄
    have hsr : (η₀ ^ 2 * q₄).im = 0 := by rw [hs, Complex.ofReal_im]
    have h0r : (q₀ / η₀ ^ 2).im = 0 := by
      refine im_eq_zero_of_mul hsr hs0 ?_
      rw [show η₀ ^ 2 * q₄ * (q₀ / η₀ ^ 2) = q₄ * q₀ by field_simp]
      exact hq
    set w₁ := q₁ / η₀ with hw₁
    set w₃ := η₀ * q₃ with hw₃
    have h1sq : (w₁ ^ 2).im = 0 := by
      refine im_eq_zero_of_mul hsr hs0 ?_
      rw [show η₀ ^ 2 * q₄ * w₁ ^ 2 = q₄ * q₁ ^ 2 by rw [hw₁]; field_simp]
      exact hu
    have h3sq : (w₃ ^ 2).im = 0 := by
      have h0ne : q₀ / η₀ ^ 2 ≠ 0 := div_ne_zero h₀ (pow_ne_zero 2 hη₀0)
      refine im_eq_zero_of_mul h0r h0ne ?_
      rw [show q₀ / η₀ ^ 2 * w₃ ^ 2 = q₀ * q₃ ^ 2 by rw [hw₃]; field_simp]
      exact hv
    have h13 : (w₁ * w₃).im = 0 := by
      rw [show w₁ * w₃ = q₃ * q₁ by rw [hw₁, hw₃]; field_simp]
      exact hp
    rw [pow_two, Complex.mul_im] at h1sq h3sq
    rw [Complex.mul_im] at h13
    by_cases hreal : w₁.im = 0 ∧ w₃.im = 0
    · exact ⟨η₀, hη₀0, h0r, hreal.1, hreal.2, hsr⟩
    · have hre : w₁.re = 0 ∧ w₃.re = 0 := by
        by_cases h1 : w₁.im = 0
        · have h3 : w₃.im ≠ 0 := fun h3 => hreal ⟨h1, h3⟩
          have hr3 : w₃.re = 0 := by
            have : 2 * w₃.re * w₃.im = 0 := by linarith
            exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h3)).resolve_left two_ne_zero
          rw [hr3, h1, mul_zero, add_zero] at h13
          exact ⟨(mul_eq_zero.1 h13).resolve_right h3, hr3⟩
        · have hr1 : w₁.re = 0 := by
            have : 2 * w₁.re * w₁.im = 0 := by linarith
            exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h1)).resolve_left two_ne_zero
          rw [hr1, zero_mul, zero_add] at h13
          exact ⟨hr1, (mul_eq_zero.1 h13).resolve_left h1⟩
      refine ⟨Complex.I * η₀, mul_ne_zero Complex.I_ne_zero hη₀0, ?_, ?_, ?_, ?_⟩
      · rw [show q₀ / (Complex.I * η₀) ^ 2 = -(q₀ / η₀ ^ 2) by
          rw [mul_pow, Complex.I_sq]; field_simp, Complex.neg_im, h0r, neg_zero]
      · rw [show q₁ / (Complex.I * η₀) = -Complex.I * w₁ by
          rw [hw₁]; field_simp; rw [Complex.I_sq]; ring]
        simp [hre.1]
      · rw [show Complex.I * η₀ * q₃ = Complex.I * w₃ by rw [hw₃]; ring]
        simp [hre.2]
      · rw [show (Complex.I * η₀) ^ 2 * q₄ = -(η₀ ^ 2 * q₄) by rw [mul_pow, Complex.I_sq]; ring,
          Complex.neg_im, hsr, neg_zero]
  · -- `u` and `v` are conjugate
    right
    set p := q₃ * q₁ with hpdef
    set u := q₄ * q₁ ^ 2 with hudef
    set v := q₀ * q₃ ^ 2 with hvdef
    have huv : u * v = (q₄ * q₀) * p ^ 2 := by rw [hudef, hvdef, hpdef]; ring
    have huvr : (u * v).im = 0 := by
      rw [huv]
      refine Complex.conj_eq_iff_im.1 ?_
      rw [map_mul, map_pow, Complex.conj_eq_iff_im.2 hq, Complex.conj_eq_iff_im.2 hp]
    have hvconj : v = conj u := by
      have hR' : v = (u + v) - u := by ring
      have hRu : (u * ((u + v) - u)).im = 0 := by rw [← hR']; exact huvr
      have hre : (u + v).re = 2 * u.re := by
        simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, hR, zero_sub] at hRu
        have h' : u.im * ((u + v).re - 2 * u.re) = 0 := by linarith
        linarith [(mul_eq_zero.1 h').resolve_left hu]
      apply Complex.ext
      · rw [Complex.conj_re]
        have := Complex.add_re u v
        linarith
      · rw [Complex.conj_im]
        have := Complex.add_im u v
        rw [hR] at this
        linarith
    have hq₃ : q₃ ≠ 0 := by
      rintro h
      apply hu
      have hv0 : v = 0 := by rw [hvdef, h]; ring
      rw [hv0, eq_comm, map_eq_zero] at hvconj
      rw [hvconj, Complex.zero_im]
    have hp0 : p ≠ 0 := by
      rintro h
      apply hu
      have hu0 : u = 0 := by
        rcases mul_eq_zero.1 (show q₃ * q₁ = 0 from h) with h' | h'
        · exact absurd h' hq₃
        · rw [hudef, h']; ring
      rw [hu0, Complex.zero_im]
    have hpre : p = (p.re : ℂ) := Complex.ext rfl (by simp [hp])
    have hpre0 : p.re ≠ 0 := fun h => hp0 (by rw [hpre, h, Complex.ofReal_zero])
    -- the key identity `q₄ p² = conj q₀ |q₃|⁴`, in conjugate form
    have hkey : (p.re : ℂ) ^ 2 * conj q₄ = q₀ * (q₃ * conj q₃) ^ 2 := by
      have h1 : conj u = q₀ * q₃ ^ 2 := hvconj.symm
      have h2 : conj u * conj q₃ ^ 2 = conj q₄ * conj p ^ 2 := by
        rw [hudef, hpdef]
        simp only [map_mul, map_pow]
        ring
      rw [Complex.conj_eq_iff_im.2 hp, h1] at h2
      rw [← hpre]
      linear_combination -h2
    set a : ℝ := Real.sqrt |p.re| with hadef
    have ha : 0 < a := Real.sqrt_pos.2 (abs_pos.2 hpre0)
    have ha2 : (a : ℂ) ^ 2 = ((|p.re| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hadef, Real.sq_sqrt (abs_nonneg _)]
    set σ : ℝ := if 0 < p.re then 1 else -1 with hσdef
    have hσ : p.re = σ * |p.re| := by
      rw [hσdef]
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (not_lt.1 h)]
        ring
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    refine ⟨(a : ℂ) / q₃, (a : ℂ) ^ 2 / q₃ ^ 2 * q₄, a, σ, div_ne_zero ha0 hq₃, ha, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [hσdef]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [div_pow]
    · simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
      rw [ha2]
      have hc3 : conj q₃ ≠ 0 := (_root_.map_ne_zero _).2 hq₃
      field_simp
      have habs : ((|p.re| : ℝ) : ℂ) ^ 2 = (p.re : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
      linear_combination (-1 : ℂ) * hkey - conj q₄ * habs - conj q₄ * ((|p.re| : ℝ) : ℂ) * ha2
    · field_simp
    · rw [div_div_eq_mul_div, mul_comm, ← hpdef, hpre]
      field_simp
      have : (a : ℂ) ^ 2 = ((|p.re| : ℝ) : ℂ) := ha2
      rw [this]
      exact_mod_cast hσ.trans (mul_comm _ _)

/-- **The complex moment reduction under a real limiting spectrum.** For a complex quartic `Q`
with `Q(0) ≠ 0` whose symbol `Q(z) / z²` has real limiting spectrum, `b₀`, `p`, `q` and `R`
are real. -/
theorem im_coeff_eq_zero_of_bandedLimitSet (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) :
    (Q.coeff 2).im = 0 ∧ (Q.coeff 3 * Q.coeff 1).im = 0 ∧ (Q.coeff 4 * Q.coeff 0).im = 0 ∧
      (Q.coeff 4 * Q.coeff 1 ^ 2 + Q.coeff 0 * Q.coeff 3 ^ 2).im = 0 :=
  im_coeff_eq_zero_of_im_bandedMoment Q hN.le fun k _ =>
    im_bandedMoment_eq_zero (r := 2) (s := 2) Q hN two_pos two_pos hQ0 hreal k

/-! ### The limiting interval -/

/-- **The limiting spectrum is not a point.** For a complex quartic `Q` with `Q(0) ≠ 0`,
`Λ ⊆ {m}` is impossible: the centered moments of orders `2` and `4` would vanish, forcing
`b₂ b₋₂ = 0`. -/
theorem not_forall_eq_bandedLimitSet (Q : ℂ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (m : ℂ) : ¬∀ t ∈ bandedLimitSet Q 2, t = m := by
  intro hΛ
  have hmom {k : ℕ} (hk : 0 < k) := bandedMoment_sub_eq_zero (r := 2) (s := 2) Q hN two_pos
    two_pos hQ0 hΛ hk
  have h1 := hmom one_pos
  rw [bandedMoment, pow_one, mul_one, coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl,
    sub_eq_zero] at h1
  subst h1
  have h2 := hmom two_pos
  have h4 := hmom (by norm_num : 0 < 4)
  rw [bandedMoment_centered_two Q hN.le] at h2
  rw [bandedMoment_centered_four Q hN.le] at h4
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hpq : Q.coeff 3 * Q.coeff 1 + Q.coeff 4 * Q.coeff 0 = 0 := by
    linear_combination h2 / 2
  have hP : (Q.coeff 3 * Q.coeff 1) * (Q.coeff 4 * Q.coeff 0) = 0 := by
    rw [hpq] at h4
    linear_combination h4 / 12
  rcases mul_eq_zero.1 hP with h | h
  · rw [h, zero_add] at hpq
    exact mul_ne_zero hq4 hQ0 hpq
  · exact mul_ne_zero hq4 hQ0 h

/-- **A real connected limiting spectrum is a nondegenerate interval.** For a complex quartic
`Q` with `Q(0) ≠ 0`, if `Λ` is real and preconnected, then `Λ = [m, M]` with `m < M`. Here
compactness is `isCompact_bandedLimitSet`, nonemptiness `bandedLimitSet_nonempty`, and
nondegeneracy `not_forall_eq_bandedLimitSet`. -/
theorem exists_Icc_of_isPreconnected (Q : ℂ[X]) (hN : Q.natDegree = 4) (hQ0 : Q.coeff 0 ≠ 0)
    (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0) (hconn : IsPreconnected (bandedLimitSet Q 2)) :
    ∃ m M : ℝ, m < M ∧ bandedLimitSet Q 2 = Complex.ofReal '' Set.Icc m M := by
  set Λ := bandedLimitSet Q 2 with hΛdef
  set S := Complex.re '' Λ with hS
  have hΛS : Λ = Complex.ofReal '' S := by
    ext t
    constructor
    · intro ht
      exact ⟨t.re, ⟨t, ht, rfl⟩, Complex.ext rfl (by simp [hreal t ht])⟩
    · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
      have : ((t'.re : ℝ) : ℂ) = t' := Complex.ext rfl (by simp [hreal t' ht'])
      rw [this]
      exact ht'
  have hne : Λ.Nonempty := bandedLimitSet_nonempty (r := 2) (s := 2) Q hN two_pos two_pos hQ0
  have hcpt : IsCompact S := (isCompact_bandedLimitSet Q 2).image Complex.continuous_re
  have hcon : IsConnected S :=
    ⟨hne.image _, hconn.image _ Complex.continuous_re.continuousOn⟩
  have hIcc := eq_Icc_of_connected_compact hcon hcpt
  refine ⟨sInf S, sSup S, lt_of_le_of_ne ?_ fun heq => ?_, by rw [hΛS, ← hIcc]⟩
  · exact csInf_le_csSup (hne.image _) hcpt.bddBelow hcpt.bddAbove
  · refine not_forall_eq_bandedLimitSet Q hN hQ0 ((sInf S : ℝ) : ℂ) fun t ht => ?_
    have hmem : t.re ∈ Set.Icc (sInf S) (sSup S) := hIcc ▸ ⟨t, ht, rfl⟩
    rw [← heq, Set.Icc_self, Set.mem_singleton_iff] at hmem
    exact Complex.ext (by simp [hmem]) (by simp [hreal t ht])

/-! ### Theorem 1 for real quartics -/

/-- The Laurent coefficients of a geometrically symmetric real quartic are balanced. -/
private theorem bandedSymbol_balance (Q : ℝ[X]) (hN : Q.natDegree = 4) {ρ : ℝ} (hρ : ρ ≠ 0)
    (h0 : Q.coeff 0 = ρ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = ρ ^ 2 * Q.coeff 3) (k : ℤ) :
    bandedSymbol Q 2 (-k) = ρ ^ (2 * k) * bandedSymbol Q 2 k := by
  rcases (by lia : k < -2 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k) with
    hk | rfl | rfl | rfl | rfl | rfl | hk
  · have hc : Q.coeff (-k + 2).toNat = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    simp [bandedSymbol, show ¬(-k < -2) by lia, hk, hc]
  · simp only [bandedSymbol]
    norm_num [h0]
    field_simp
  · simp only [bandedSymbol]
    norm_num [h1]
    field_simp
  · simp
  · simp only [bandedSymbol]
    norm_num [h1]
  · simp only [bandedSymbol]
    norm_num [h0]
  · have hc : Q.coeff (k + 2).toNat = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
    simp [bandedSymbol, show ¬(k < -2) by lia, show -k < -2 by lia, hc]

/-- **Theorem 1, symmetrizable case.** If the real quartic `Q` satisfies
`Q.coeff 0 = ρ⁴ Q.coeff 4` and `Q.coeff 1 = ρ² Q.coeff 3` with `ρ > 0`, then `Λ = [m, M]` with
`m < M`, and every finite section has real spectrum in the open interval `(m, M)`. No
connectedness input is needed. -/
theorem splits_charpoly_of_symmetrizable (Q : ℝ[X]) (hN : Q.natDegree = 4) {ρ : ℝ}
    (hρ : 0 < ρ) (h0 : Q.coeff 0 = ρ ^ 4 * Q.coeff 4) (h1 : Q.coeff 1 = ρ ^ 2 * Q.coeff 3) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
        (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
        ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < z ∧ z < M := by
  obtain ⟨m, M, hmM, hΛ, hroots⟩ := bandedLimitSet_two_eq_Icc Q hN hρ h0 h1
  refine ⟨m, M, hmM, hΛ, fun n => ⟨?_, ?_, hroots n⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · exact splits_charpoly_laurentSection_of_balance _ n ρ hρ.ne'
      (bandedSymbol_balance Q hN hρ.ne' h0 h1)

/-- **Theorem 1 for real quartics, assuming connectedness of `Λ`.** Let `Q` be a real
quartic with `Q(0) ≠ 0` whose symbol `Q(z) / z²` has real and connected limiting spectrum `Λ`
(connectedness is proved in `FiveDiagonalUllman`). Then `Λ = [m, M]` with `m < M`, every
finite section has `n` real eigenvalues, all in `(m, M)`, and they are simple unless `Q` is
symmetrizable. -/
theorem splits_charpoly_of_isPreconnected (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hconn : IsPreconnected (bandedLimitSet (Q.map Complex.ofRealHom) 2)) :
    ∃ m M : ℝ, m < M ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, (laurentSection (bandedSymbol Q 2) n).charpoly.natDegree = n ∧
        (laurentSection (bandedSymbol Q 2) n).charpoly.Splits ∧
        (∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, m < z ∧ z < M) ∧
        ((¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3) →
          (laurentSection (bandedSymbol Q 2) n).charpoly.roots.Nodup) := by
  by_cases hsym : ∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3
  · obtain ⟨ρ, hρ, h0, h1⟩ := hsym
    obtain ⟨m, M, hmM, hΛ, h⟩ := splits_charpoly_of_symmetrizable Q hN hρ h0 h1
    exact ⟨m, M, hmM, hΛ, fun n => ⟨(h n).1, (h n).2.1, (h n).2.2,
      fun hns => absurd ⟨ρ, hρ, h0, h1⟩ hns⟩⟩
  · have hPN : (Q.map Complex.ofRealHom).natDegree = 4 := by rw [natDegree_map]; exact hN
    have hP0 : (Q.map Complex.ofRealHom).coeff 0 ≠ 0 := by
      rw [coeff_map, Complex.ofRealHom_eq_coe]
      exact_mod_cast hQ0
    obtain ⟨m, M, hmM, hΛ⟩ := exists_Icc_of_isPreconnected _ hPN hP0 hreal hconn
    refine ⟨m, M, hmM, hΛ, fun n => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := splits_charpoly_of_bandedLimitSet_eq_Icc Q hN hQ0 hsym hmM hΛ n
    exact ⟨h1, h2, h4, fun _ => h3⟩

/-! ### Connectedness from one interior point -/

/-- **Ullman's connectedness for real five-diagonal symbols, reduced to one interior point.**
Let `Q` be a real non-symmetrizable quartic with `Q(0) ≠ 0` and real limiting spectrum `Λ`. If
`Λ ∩ ℝ` contains an open interval around some `x`, then `Λ = [α, β]` with `α < β`.

Take the maximal interval `(α, β) ⊆ Λ` around `x`. Its endpoints are not interior points of
`Λ ∩ ℝ`, so `splits_charpoly_bandedSymbol_of_mem_Ioo` puts all `n` eigenvalues of every section
in `(α, β)`. As `Λ` consists of limits of eigenvalues, `Λ ⊆ [α, β]`; closedness gives the
reverse inclusion. Thus connectedness of `Λ` (the hypothesis of
`splits_charpoly_of_isPreconnected`) only needs one interior point of `Λ ∩ ℝ`. -/
theorem bandedLimitSet_eq_Icc_of_mem_interior (Q : ℝ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2, t.im = 0)
    (hsym : ¬∃ ρ : ℝ, 0 < ρ ∧ Q.coeff 0 = ρ ^ 4 * Q.coeff 4 ∧ Q.coeff 1 = ρ ^ 2 * Q.coeff 3)
    {x ε : ℝ} (hε : 0 < ε)
    (hx : ∀ t : ℝ, |t - x| < ε → (t : ℂ) ∈ bandedLimitSet (Q.map Complex.ofRealHom) 2) :
    ∃ α β : ℝ, α < β ∧
      bandedLimitSet (Q.map Complex.ofRealHom) 2 = Complex.ofReal '' Set.Icc α β := by
  set Λ := bandedLimitSet (Q.map Complex.ofRealHom) 2 with hΛ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1
    (isCompact_bandedLimitSet (Q.map Complex.ofRealHom) 2).isBounded
  have hRt {t : ℝ} (ht : (t : ℂ) ∈ Λ) : |t| ≤ R := by
    have := hR ht
    rwa [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
  set B := {b : ℝ | x ≤ b ∧ ∀ t : ℝ, x ≤ t → t ≤ b → (t : ℂ) ∈ Λ} with hB
  set A := {a : ℝ | a ≤ x ∧ ∀ t : ℝ, a ≤ t → t ≤ x → (t : ℂ) ∈ Λ} with hA
  have hxB : x + ε / 2 ∈ B := ⟨by linarith, fun t h1 h2 => hx t (by rw [abs_lt]; constructor
    <;> linarith)⟩
  have hxA : x - ε / 2 ∈ A := ⟨by linarith, fun t h1 h2 => hx t (by rw [abs_lt]; constructor
    <;> linarith)⟩
  have hBb : BddAbove B := ⟨R, fun b hb => (le_abs_self b).trans (hRt (hb.2 b hb.1 le_rfl))⟩
  have hAb : BddBelow A := ⟨-R, fun a ha => by
    have := hRt (ha.2 a le_rfl ha.1)
    rw [abs_le] at this
    exact this.1⟩
  set β := sSup B with hβdef
  set α := sInf A with hαdef
  have hβx : x + ε / 2 ≤ β := le_csSup hBb hxB
  have hαx : α ≤ x - ε / 2 := csInf_le hAb hxA
  have hαβ : α < β := by linarith
  have hI : ∀ t ∈ Set.Ioo α β, (t : ℂ) ∈ Λ := by
    intro t ⟨h1, h2⟩
    rcases le_or_gt x t with hxt | hxt
    · obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup ⟨_, hxB⟩ h2
      exact hb.2 t hxt htb.le
    · obtain ⟨a, ha, hat⟩ := exists_lt_of_csInf_lt ⟨_, hxA⟩ h1
      exact ha.2 t hat.le hxt.le
  have hβ : ∀ δ > 0, ∃ t : ℝ, |t - β| < δ ∧ (t : ℂ) ∉ Λ := by
    by_contra h
    push Not at h
    obtain ⟨δ, hδ, hδΛ⟩ := h
    have hmem : β + δ / 2 ∈ B := by
      refine ⟨by linarith, fun t hxt htb => ?_⟩
      rcases lt_or_ge (β - δ) t with h' | h'
      · exact hδΛ t (by rw [abs_lt]; constructor <;> linarith)
      · obtain ⟨b, hb, htb'⟩ := exists_lt_of_lt_csSup ⟨_, hxB⟩ (by linarith : t < β)
        exact hb.2 t hxt htb'.le
    have := le_csSup hBb hmem
    linarith
  have hα : ∀ δ > 0, ∃ t : ℝ, |t - α| < δ ∧ (t : ℂ) ∉ Λ := by
    by_contra h
    push Not at h
    obtain ⟨δ, hδ, hδΛ⟩ := h
    have hmem : α - δ / 2 ∈ A := by
      refine ⟨by linarith, fun t hat htx => ?_⟩
      rcases lt_or_ge t (α + δ) with h' | h'
      · exact hδΛ t (by rw [abs_lt]; constructor <;> linarith)
      · obtain ⟨a, ha, hat'⟩ := exists_lt_of_csInf_lt ⟨_, hxA⟩ (by linarith : α < t)
        exact ha.2 t hat'.le htx
    have := csInf_le hAb hmem
    linarith
  have hsplit := splits_charpoly_bandedSymbol_of_mem_Ioo Q hN hQ0 hreal hsym hαβ hI hα hβ
  refine ⟨α, β, hαβ, Set.Subset.antisymm (fun t ht => ?_) ?_⟩
  · have htre : ((t.re : ℝ) : ℂ) = t := Complex.ext rfl (by simp [hreal t ht])
    have hnear (ε' : ℝ) (hε' : 0 < ε') : ∃ y : ℝ, α < y ∧ y < β ∧ |t.re - y| < ε' := by
      obtain ⟨n, w, hw, hw0⟩ := (ht ε' hε').exists
      beta_reduce at hw0
      rw [laurentSection_bandedSymbol_map, Matrix.charpoly_map] at hw0
      have hwr : w ∈ ((laurentSection (bandedSymbol Q 2) n).charpoly.map
          Complex.ofRealHom).roots :=
        (mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 hw0
      rw [(hsplit n).2.1.roots_map] at hwr
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hwr
      refine ⟨y, ((hsplit n).2.2.2 y hy).1, ((hsplit n).2.2.2 y hy).2, ?_⟩
      rw [mem_ball, Complex.dist_eq] at hw
      calc |t.re - y| = |(Complex.ofRealHom y - t).re| := by
            rw [Complex.sub_re, Complex.ofRealHom_eq_coe, Complex.ofReal_re, abs_sub_comm]
        _ ≤ ‖Complex.ofRealHom y - t‖ := Complex.abs_re_le_norm _
        _ < ε' := hw
    refine ⟨t.re, ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩, htre⟩
    · obtain ⟨y, hy1, -, hy⟩ := hnear (α - t.re) (by linarith)
      rw [abs_lt] at hy
      linarith
    · obtain ⟨y, -, hy2, hy⟩ := hnear (t.re - β) (by linarith)
      rw [abs_lt] at hy
      linarith
  · rw [← closure_Ioo hαβ.ne]
    refine (image_closure_subset_closure_image Complex.continuous_ofReal).trans ?_
    exact closure_minimal (fun _ ⟨t, ht, e⟩ => e ▸ hI t ht)
      (isCompact_bandedLimitSet _ 2).isClosed

/-! ### Complex coefficients: geometric substitution -/

/-- The geometric substitution `b_k ↦ η^k b_k` of the quartic symbol `Q(z) / z²`, as a
quartic: the coefficient of `z^j` is `η^(j-2) Q.coeff j`. -/
private def geomSub (Q : ℂ[X]) (η : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range 5, C (η ^ j * Q.coeff j / η ^ 2) * X ^ j

private theorem coeff_geomSub (Q : ℂ[X]) (η : ℂ) (j : ℕ) :
    (geomSub Q η).coeff j = if j < 5 then η ^ j * Q.coeff j / η ^ 2 else 0 := by
  simp only [geomSub, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private theorem bandedSymbol_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ} (hη : η ≠ 0)
    (k : ℤ) : bandedSymbol (geomSub Q η) 2 k = η ^ k * bandedSymbol Q 2 k := by
  unfold bandedSymbol
  split_ifs with hk
  · rw [mul_zero]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = k + 2 := ⟨(k + 2).toNat, by lia⟩
    have hkj : k = (j : ℤ) - 2 := by lia
    rw [show (k + ((2 : ℕ) : ℤ)).toNat = j by lia, coeff_geomSub, hkj, zpow_sub₀ hη,
      zpow_natCast]
    split_ifs with h5
    · field_simp
    · rw [coeff_eq_zero_of_natDegree_lt (by lia), mul_zero]

/-- Geometric substitution preserves every section charpoly. -/
private theorem charpoly_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ} (hη : η ≠ 0)
    (n : ℕ) : (laurentSection (bandedSymbol (geomSub Q η) 2) n).charpoly =
      (laurentSection (bandedSymbol Q 2) n).charpoly := by
  rw [show bandedSymbol (geomSub Q η) 2 = fun k => η ^ k * bandedSymbol Q 2 k from
    funext (bandedSymbol_geomSub Q hN hη)]
  exact charpoly_laurentSection_geometric _ n η hη

/-- Geometric substitution preserves the limiting spectrum. -/
private theorem bandedLimitSet_geomSub (Q : ℂ[X]) (hN : Q.natDegree ≤ 4) {η : ℂ}
    (hη : η ≠ 0) : bandedLimitSet (geomSub Q η) 2 = bandedLimitSet Q 2 := by
  simp only [bandedLimitSet, charpoly_geomSub Q hN hη]

private theorem coeff_geomSub_zero (Q : ℂ[X]) (η : ℂ) :
    (geomSub Q η).coeff 0 = Q.coeff 0 / η ^ 2 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num), pow_zero, one_mul]

private theorem coeff_geomSub_one (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 1 = Q.coeff 1 / η := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_two (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 2 = Q.coeff 2 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_three (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 3 = η * Q.coeff 3 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem coeff_geomSub_four (Q : ℂ[X]) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).coeff 4 = η ^ 2 * Q.coeff 4 := by
  rw [coeff_geomSub, ite_eq_left (by norm_num)]
  field_simp

private theorem natDegree_geomSub (Q : ℂ[X]) (hN : Q.natDegree = 4) {η : ℂ} (hη : η ≠ 0) :
    (geomSub Q η).natDegree = 4 := by
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_geomSub, ite_eq_right (by lia)]
  · rw [coeff_geomSub_four Q hη]
    exact mul_ne_zero (pow_ne_zero 2 hη) hq4

/-! ### Complex coefficients: the Hermitian and anti-Hermitian forms -/

/-- In the form `c z² + a z + b₀ + a z⁻¹ + conj c z⁻²` with real `a`, `b₀`, every section is
Hermitian, hence has real spectrum. -/
private theorem im_roots_of_hermitian (P : ℂ[X]) (hN : P.natDegree = 4)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = conj (P.coeff 3))
    (h2 : conj (P.coeff 2) = P.coeff 2) (n : ℕ) :
    ∀ z ∈ (laurentSection (bandedSymbol P 2) n).charpoly.roots, z.im = 0 := by
  have hb (k : ℤ) : bandedSymbol P 2 (-k) = conj (bandedSymbol P 2 k) := by
    rcases (by lia : k < -2 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 2 < k) with
      hk | rfl | rfl | rfl | rfl | rfl | hk
    · have hc : P.coeff (-k + 2).toNat = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      simp [bandedSymbol, show ¬(-k < -2) by lia, hk, hc]
    · simp only [bandedSymbol]
      norm_num [h04]
    · simp only [bandedSymbol]
      norm_num [h13]
    · simp only [bandedSymbol]
      norm_num [h2]
    · simp only [bandedSymbol]
      norm_num [h13]
    · simp only [bandedSymbol]
      norm_num [h04]
    · have hc : P.coeff (k + 2).toNat = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      simp [bandedSymbol, show ¬(k < -2) by lia, show -k < -2 by lia, hc]
  have hH : (laurentSection (bandedSymbol P 2) n).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [laurentSection]
    rw [show (j : ℤ) - (i : ℤ) = -((i : ℤ) - (j : ℤ)) by ring, hb, starRingEnd_apply, star_star]
  intro z hz
  rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues hH] at hz
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
  simp

private def E1 (v : Fin 4 → ℂ) : ℂ := v 0 + v 1 + v 2 + v 3

private def E2 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 1 * v 2 + v 1 * v 3 + v 2 * v 3

private def E3 (v : Fin 4 → ℂ) : ℂ :=
  v 0 * v 1 * v 2 + v 0 * v 1 * v 3 + v 0 * v 2 * v 3 + v 1 * v 2 * v 3

private def E4 (v : Fin 4 → ℂ) : ℂ := v 0 * v 1 * v 2 * v 3

private theorem prod_four (v : Fin 4 → ℂ) :
    ∏ i, (X - C (v i)) =
      X ^ 4 - C (E1 v) * X ^ 3 + C (E2 v) * X ^ 2 - C (E3 v) * X + C (E4 v) := by
  simp only [Fin.prod_univ_four, E1, E2, E3, E4, map_add, map_mul]
  ring

/-- Vieta's formulas for a factorization of `Q - t X²` with four roots. -/
private theorem coeff_of_factor (Q : ℂ[X]) (t a : ℂ) (w : Fin 4 → ℂ)
    (hf : Q - C t * X ^ 2 = C a * ∏ i, (X - C (w i))) :
    Q.coeff 0 = a * E4 w ∧ Q.coeff 1 = -(a * E3 w) ∧ Q.coeff 2 - t = a * E2 w ∧
      Q.coeff 3 = -(a * E1 w) ∧ Q.coeff 4 = a := by
  rw [prod_four] at hf
  have h0 := congrArg (fun p => p.coeff 0) hf
  have h1 := congrArg (fun p => p.coeff 1) hf
  have h2 := congrArg (fun p => p.coeff 2) hf
  have h3 := congrArg (fun p => p.coeff 3) hf
  have h4 := congrArg (fun p => p.coeff 4) hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h0
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h1
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h2
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h3
  · simpa [coeff_X, coeff_C, coeff_X_pow] using h4

private theorem prod_div_eq (c : ℂ) (ω w : Fin 4 → ℂ) (hω : ∀ i, ω i ≠ 0)
    (h1 : c * E3 ω = E4 ω * E1 w) (h2 : c ^ 2 * E2 ω = E4 ω * E2 w)
    (h3 : c ^ 3 * E1 ω = E4 ω * E3 w) (h4 : c ^ 4 = E4 ω * E4 w) :
    ∏ i, (X - C (c / ω i)) = ∏ i, (X - C (w i)) := by
  have h0 := hω 0
  have h1' := hω 1
  have h2' := hω 2
  have h3' := hω 3
  have hE : E4 ω ≠ 0 := by simp [E4, h0, h1', h2', h3']
  have e1 : E1 (fun i => c / ω i) = E1 w := by
    apply mul_left_cancel₀ hE
    rw [← h1]
    simp only [E1, E3, E4]
    field_simp
    ring
  have e2 : E2 (fun i => c / ω i) = E2 w := by
    apply mul_left_cancel₀ hE
    rw [← h2]
    simp only [E2, E4]
    field_simp
    ring
  have e3 : E3 (fun i => c / ω i) = E3 w := by
    apply mul_left_cancel₀ hE
    rw [← h3]
    simp only [E1, E3, E4]
    field_simp
    ring
  have e4 : E4 (fun i => c / ω i) = E4 w := by
    apply mul_left_cancel₀ hE
    rw [← h4]
    simp only [E4]
    field_simp
  rw [prod_four, prod_four, e1, e2, e3, e4]

/-- Two root labellings of the same polynomial differ by a permutation. -/
private theorem exists_equiv_of_prod_eq {N : ℕ} {a : ℂ} (ha : a ≠ 0) (v w : Fin N → ℂ)
    (h : C a * ∏ i, (X - C (v i)) = C a * ∏ i, (X - C (w i))) :
    ∃ e : Fin N ≃ Fin N, ∀ i, v (e i) = w i := by
  classical
  have hroots (u : Fin N → ℂ) : (C a * ∏ i, (X - C (u i))).roots = Finset.univ.val.map u := by
    have hm := roots_multiset_prod_X_sub_C (Finset.univ.val.map u)
    simp only [Multiset.map_map, Function.comp_def] at hm
    rw [roots_C_mul _ ha, Finset.prod_eq_multiset_prod]
    exact hm
  have hm := congrArg roots h
  rw [hroots, hroots] at hm
  have hc (c : ℂ) : Fintype.card {i // w i = c} = Fintype.card {i // v i = c} := by
    have hcount := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at hcount
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using hcount.symm
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), Equiv.ofFiberEquiv_map _⟩

/-- In the form `c z² + a z + b₀ - a z⁻¹ + conj c z⁻²` with real `a`, `b₀`, the roots of
`P - t X²` are paired by `z ↦ -1 / conj z` at every real `t`. -/
private theorem pairing_of_antiHermitian (P : ℂ[X]) (hN : P.natDegree = 4)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = -P.coeff 3)
    (h3 : conj (P.coeff 3) = P.coeff 3) (h2 : conj (P.coeff 2) = P.coeff 2) {t : ℂ}
    (ht : conj t = t) (w : Fin 4 → ℂ)
    (hf : P - C t * X ^ 2 = C P.leadingCoeff * ∏ i, (X - C (w i))) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i, ‖w (e i)‖ * ‖w i‖ = 1 ^ 2 := by
  set c := P.leadingCoeff with hc
  have hc4 : c = P.coeff 4 := by rw [hc, leadingCoeff, hN]
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hcc : conj c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  obtain ⟨c0, c1, c2, c3, -⟩ := coeff_of_factor P t c w hf
  rw [h04, ← hc4] at c0
  rw [h13] at c1
  set α := P.coeff 3
  set β := P.coeff 2
  have hE1 : E1 (fun i => conj (w i)) = conj (E1 w) := by simp only [E1, map_add]
  have hE2 : E2 (fun i => conj (w i)) = conj (E2 w) := by simp only [E2, map_add, map_mul]
  have hE3 : E3 (fun i => conj (w i)) = conj (E3 w) := by simp only [E3, map_add, map_mul]
  have hE4 : E4 (fun i => conj (w i)) = conj (E4 w) := by simp only [E4, map_mul]
  have r4 : conj c * E4 (fun i => conj (w i)) = c := by
    have := congrArg conj c0
    simp only [map_mul, Complex.conj_conj] at this
    rw [hE4]
    exact this.symm
  have r3 : conj c * E3 (fun i => conj (w i)) = α := by
    have := congrArg conj c1
    simp only [map_neg, map_mul, h3] at this
    rw [hE3]
    linear_combination this
  have r1 : conj c * E1 (fun i => conj (w i)) = -α := by
    have := congrArg conj c3
    simp only [map_neg, map_mul, h3] at this
    rw [hE1]
    linear_combination this
  have r2 : conj c * E2 (fun i => conj (w i)) = β - t := by
    have := congrArg conj c2
    simp only [map_sub, map_mul, h2, ht] at this
    rw [hE2]
    linear_combination -this
  have hw0 (i : Fin 4) : conj (w i) ≠ 0 := by
    have hprod : ∏ j, w j ≠ 0 := by
      rw [Fin.prod_univ_four, show w 0 * w 1 * w 2 * w 3 = E4 w from rfl]
      intro h0
      rw [h0, mul_zero] at c0
      exact hcc c0
    exact (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i))
  have hcc' : c * conj c ≠ 0 := mul_ne_zero hc0 hcc
  have hp := prod_div_eq (-1) (fun i => conj (w i)) w hw0
    (mul_left_cancel₀ hcc' (by linear_combination (-c) * r3 - c * E1 w * r4 - c * c3))
    (mul_left_cancel₀ hcc' (by linear_combination c * r2 - c * E2 w * r4 + c * c2))
    (mul_left_cancel₀ hcc' (by linear_combination (-c) * r1 - c * E3 w * r4 - c * c1))
    (mul_left_cancel₀ hcc' (by linear_combination (-c * E4 w) * r4 + c * c0))
  obtain ⟨e, he⟩ := exists_equiv_of_prod_eq hc0 (fun i => -1 / conj (w i)) w (by rw [hp])
  refine ⟨e, fun i => ?_⟩
  rw [← he i, norm_div, norm_neg, norm_one, Complex.norm_conj, one_pow]
  field_simp [norm_ne_zero_iff.2 ((_root_.map_ne_zero _).1 (hw0 (e i)))]

/-- **The anti-Hermitian form has a nonreal limiting point.** For the form
`c z² + a z + b₀ - a z⁻¹ + conj c z⁻²` with real `a ≠ 0` and real `b₀`, a real limiting
spectrum would lie in `{b₀ + c + conj c}`: at a real tie some root lies on the unit circle,
and such a root is `±1`. This contradicts `not_forall_eq_bandedLimitSet`. -/
private theorem false_of_antiHermitian (P : ℂ[X]) (hN : P.natDegree = 4)
    (h04 : P.coeff 0 = conj (P.coeff 4)) (h13 : P.coeff 1 = -P.coeff 3)
    (h3 : conj (P.coeff 3) = P.coeff 3) (h3ne : P.coeff 3 ≠ 0)
    (h2 : conj (P.coeff 2) = P.coeff 2) (hreal : ∀ t ∈ bandedLimitSet P 2, t.im = 0) :
    False := by
  have hc0 : P.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  have hP0 : P.coeff 0 ≠ 0 := by rw [h04]; exact (_root_.map_ne_zero _).2 hc0
  refine not_forall_eq_bandedLimitSet P hN hP0 (P.coeff 2 + P.coeff 4 + conj (P.coeff 4))
    fun t ht => ?_
  have htc : conj t = t := Complex.conj_eq_iff_im.2 (hreal t ht)
  obtain ⟨w, hf, hmono⟩ := exists_sorted_roots_banded (r := 2) (s := 2) P hN two_pos t
  have htie := (mem_bandedLimitSet_two_iff P hN hP0 t w hf hmono).1 ht
  obtain ⟨e, he⟩ := pairing_of_antiHermitian P hN h04 h13 h3 h2 htc w hf
  obtain ⟨i, hi⟩ := (central_tie_iff_of_norm_pairing w hmono one_pos e he).1 htie
  set z := w i
  have hroot : P.eval z = t * z ^ 2 := by
    have h := congrArg (eval z) hf
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_prod] at h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z]), mul_zero, sub_eq_zero] at h
    exact h
  rw [eval_eq_sum_range, hN] at hroot
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, h04, h13] at hroot
  have hz1 : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hi]
    norm_num
  set c := P.coeff 4
  set α := P.coeff 3
  set β := P.coeff 2
  have F : conj c * conj z ^ 2 - α * conj z + β + α * z + c * z ^ 2 = t := by
    linear_combination conj z ^ 2 * hroot +
      (α * conj z - (β + α * z + c * z ^ 2 - t) * (1 + z * conj z)) * hz1
  have F' := congrArg conj F
  simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, h3, h2, htc] at F'
  have hzr : conj z = z := by
    have h' : 2 * α * (z - conj z) = 0 := by linear_combination F - F'
    have := (mul_eq_zero.1 h').resolve_left (mul_ne_zero two_ne_zero h3ne)
    linear_combination -this
  rw [hzr] at F hz1
  linear_combination -F + (conj c + c) * hz1

/-! ### Theorem 1 for complex quartics -/

/-- **Theorem 1 for complex quartics, assuming connectedness of `Λ`.** Let `Q` be a complex
quartic with `Q(0) ≠ 0` whose symbol `Q(z) / z²` has real and connected limiting spectrum `Λ`
(connectedness is proved in `FiveDiagonalUllman`). Then `Λ = [m, M]` with `m < M`, and
every finite section has real spectrum. The proof follows Step 2 of the manuscript: the trace
moments force `b₀, p, q, R` real; a geometric substitution then makes the symbol real (handled
by `splits_charpoly_of_isPreconnected`), Hermitian, or anti-Hermitian, and the last case
contradicts the reality of `Λ` (`false_of_antiHermitian`). -/
theorem im_roots_charpoly_of_isPreconnected (Q : ℂ[X]) (hN : Q.natDegree = 4)
    (hQ0 : Q.coeff 0 ≠ 0) (hreal : ∀ t ∈ bandedLimitSet Q 2, t.im = 0)
    (hconn : IsPreconnected (bandedLimitSet Q 2)) :
    ∃ m M : ℝ, m < M ∧ bandedLimitSet Q 2 = Complex.ofReal '' Set.Icc m M ∧
      ∀ n, ∀ z ∈ (laurentSection (bandedSymbol Q 2) n).charpoly.roots, z.im = 0 := by
  obtain ⟨m, M, hmM, hΛ⟩ := exists_Icc_of_isPreconnected Q hN hQ0 hreal hconn
  refine ⟨m, M, hmM, hΛ, fun n => ?_⟩
  have hq4 : Q.coeff 4 ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 (by rintro rfl; simp at hN)
  obtain ⟨hb0, hp, hq, hR⟩ := im_coeff_eq_zero_of_bandedLimitSet Q hN hQ0 hreal
  rcases real_or_conj_of_im_eq_zero hQ0 hq4 hp hq hR with
    ⟨η, hη, h0, h1, h3, h4⟩ | ⟨η, c, a, σ, hη, ha, hσ, h4, h0, h3, h1⟩
  · -- the substituted symbol is real
    set P := geomSub Q η
    have hPN : P.natDegree = 4 := natDegree_geomSub Q hN hη
    have hcoeff (j : ℕ) : P.coeff j ∈ Set.range Complex.ofRealHom := by
      refine ⟨(P.coeff j).re, Complex.ext rfl ?_⟩
      rw [Complex.ofRealHom_eq_coe, Complex.ofReal_im, eq_comm]
      rcases (by lia : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 4 < j) with
        rfl | rfl | rfl | rfl | rfl | hj
      · rw [coeff_geomSub_zero]
        exact h0
      · rw [coeff_geomSub_one Q hη]
        exact h1
      · rw [coeff_geomSub_two Q hη]
        exact hb0
      · rw [coeff_geomSub_three Q hη]
        exact h3
      · rw [coeff_geomSub_four Q hη]
        exact h4
      · rw [coeff_eq_zero_of_natDegree_lt (by lia), Complex.zero_im]
    obtain ⟨Qr, hQr⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 hcoeff)
    have hQrN : Qr.natDegree = 4 := by
      rw [← hPN, ← hQr, natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    have hQr0 : Qr.coeff 0 ≠ 0 := by
      intro h
      have := congrArg (fun p => p.coeff 0) hQr
      simp only [coeff_map, h, map_zero] at this
      rw [coeff_geomSub_zero] at this
      exact div_ne_zero hQ0 (pow_ne_zero 2 hη) this.symm
    have hΛr : bandedLimitSet (Qr.map Complex.ofRealHom) 2 = bandedLimitSet Q 2 := by
      rw [hQr]
      exact bandedLimitSet_geomSub Q hN.le hη
    obtain ⟨mr, Mr, -, -, hsplit⟩ := splits_charpoly_of_isPreconnected Qr hQrN hQr0
      (hΛr ▸ hreal) (hΛr ▸ hconn)
    have hcp : (laurentSection (bandedSymbol Q 2) n).charpoly =
        (laurentSection (bandedSymbol Qr 2) n).charpoly.map Complex.ofRealHom := by
      rw [← Matrix.charpoly_map, ← laurentSection_bandedSymbol_map, hQr,
        charpoly_geomSub Q hN.le hη]
    intro z hz
    rw [hcp, (hsplit n).2.1.roots_map] at hz
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hz
    exact Complex.ofReal_im x
  · have hP0 : (geomSub Q η).coeff 0 = conj ((geomSub Q η).coeff 4) := by
      rw [coeff_geomSub_zero, coeff_geomSub_four Q hη, h4, h0]
    have hP2 : conj ((geomSub Q η).coeff 2) = (geomSub Q η).coeff 2 := by
      rw [coeff_geomSub_two Q hη]
      exact Complex.conj_eq_iff_im.2 hb0
    have hP3 : (geomSub Q η).coeff 3 = a := by rw [coeff_geomSub_three Q hη, h3]
    have hP1 : (geomSub Q η).coeff 1 = σ * a := by rw [coeff_geomSub_one Q hη, h1]
    rcases hσ with rfl | rfl
    · -- Hermitian form
      intro z hz
      rw [← charpoly_geomSub Q hN.le hη] at hz
      refine im_roots_of_hermitian (geomSub Q η) (natDegree_geomSub Q hN hη) hP0 ?_ hP2 n z hz
      rw [hP1, hP3, Complex.conj_ofReal]
      push_cast
      ring
    · -- anti-Hermitian form: impossible
      exfalso
      refine false_of_antiHermitian (geomSub Q η) (natDegree_geomSub Q hN hη) hP0 ?_ ?_ ?_ hP2
        ?_
      · rw [hP1, hP3]
        push_cast
        ring
      · rw [hP3, Complex.conj_ofReal]
      · rw [hP3]
        exact Complex.ofReal_ne_zero.2 ha.ne'
      · rw [bandedLimitSet_geomSub Q hN.le hη]
        exact hreal

end RealRooted.Toeplitz
