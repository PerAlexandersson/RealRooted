/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.CombinatorialExamples.CaoFu.Basic
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.CombinatorialExamples.CaoFu.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# The squared-binomial bound in the Cao–Fu comparison

We prove the bound `|B_k(-y)| ≤ (1+y)^k` for `y ≥ 0` from Cao–Fu,
*Real-rooted Ehrhart h*-polynomials of crown posets and wheel and whirl matroids*,
arXiv:2610.40496v1, Section 4.1, equation (4.4). The paper averages the Laurent
polynomial `(1+i√y z)^k (1+i√y/z)^k` over the unit circle. We average over the
`(k+1)`-st roots of unity instead, which extracts the same constant term by a
finite sum.

As a consequence, the comparison grid of Lemma 4.1 only has to dominate the
explicit majorant `|t| (1+|t|)^(r-1)` by the crown polynomial. This removes the
correction polynomial from the remaining analytic estimates, Lemmas 4.2–4.5,
which stay open in RealRooted issue #2189.
-/

public section

open Polynomial Finset Complex

namespace RealRooted.CaoFu

private theorem one_add_mul_pow_eq (k : ℕ) (w z : ℂ) :
    (1 + w * z) ^ k = ∑ a ∈ range (k + 1), (k.choose a : ℂ) * w ^ a * z ^ a := by
  rw [add_comm, add_pow]
  exact sum_congr rfl fun a _ => by rw [one_pow, mul_one, mul_pow]; ring

private theorem sum_pow_mul_inv_pow {k : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω (k + 1))
    {a b : ℕ} (ha : a < k + 1) (hb : b < k + 1) :
    ∑ j ∈ range (k + 1), (ω ^ j) ^ a * ((ω ^ j)⁻¹) ^ b =
      if a = b then (k + 1 : ℂ) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by lia)
  have hrw (j : ℕ) : (ω ^ j) ^ a * ((ω ^ j)⁻¹) ^ b = (ω ^ a * (ω⁻¹) ^ b) ^ j := by
    simp only [inv_pow]
    ring
  simp only [hrw]
  split_ifs with hab
  · subst hab
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω0)]
    simp
  · have hne : ω ^ a * (ω⁻¹) ^ b ≠ 1 := by
      intro h
      apply hab
      apply hω.pow_inj ha hb
      rw [inv_pow] at h
      field_simp at h
      exact h
    have hpow : (ω ^ a * (ω⁻¹) ^ b) ^ (k + 1) = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
        inv_pow, hω.pow_eq_one]
      simp
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- Averaging over roots of unity extracts the constant term `B_k(w^2)`. -/
private theorem sum_roots_of_unity_eq {k : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω (k + 1))
    (w : ℂ) :
    ∑ j ∈ range (k + 1), (1 + w * ω ^ j) ^ k * (1 + w * (ω ^ j)⁻¹) ^ k =
      (k + 1 : ℂ) * ∑ a ∈ range (k + 1), (k.choose a : ℂ) ^ 2 * (w ^ 2) ^ a := by
  simp only [one_add_mul_pow_eq, sum_mul_sum]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  have hterm (b : ℕ) (hb : b ∈ range (k + 1)) :
      ∑ j ∈ range (k + 1), (k.choose a : ℂ) * w ^ a * (ω ^ j) ^ a *
        ((k.choose b : ℂ) * w ^ b * ((ω ^ j)⁻¹) ^ b) =
      (k.choose a : ℂ) * w ^ a * ((k.choose b : ℂ) * w ^ b) *
        (if a = b then (k + 1 : ℂ) else 0) := by
    rw [← sum_pow_mul_inv_pow hω (mem_range.mp ha) (mem_range.mp hb), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl hterm]
  simp only [mul_ite, mul_zero, sum_ite_eq, ha, ite_true]
  ring

/-- On the unit circle the two linear factors have product of modulus at most `1+s^2`. -/
private theorem norm_factor_mul_le (s : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 + (s : ℂ) * I * z) * (1 + (s : ℂ) * I * z⁻¹)‖ ≤ 1 + s ^ 2 := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, normSq_apply] at h
    nlinarith
  have hinv : z⁻¹ = ⟨z.re, -z.im⟩ := by
    have h1 : z.re * z.re + z.im * z.im = 1 := by nlinarith
    apply Complex.ext <;> simp [inv_re, inv_im, normSq_apply, h1]
  have hg : (1 + (s : ℂ) * I * z) * (1 + (s : ℂ) * I * z⁻¹) =
      ⟨1 - s ^ 2, 2 * s * z.re⟩ := by
    rw [hinv]
    apply Complex.ext <;> simp <;> nlinarith
  rw [hg]
  have hsq : ‖(⟨1 - s ^ 2, 2 * s * z.re⟩ : ℂ)‖ ^ 2 ≤ (1 + s ^ 2) ^ 2 := by
    rw [Complex.sq_norm, normSq_mk]
    nlinarith [sq_nonneg z.im, sq_nonneg s, mul_nonneg (sq_nonneg s) (sq_nonneg z.im)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Cao–Fu, Section 4.1, equation (4.4): `|B_k(-y)| ≤ (1+y)^k` for `y ≥ 0`. -/
theorem abs_binomialSquare_eval_neg_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |(binomialSquare k).eval (-y)| ≤ (1 + y) ^ k := by
  set ω : ℂ := exp (2 * Real.pi * I / ((k + 1 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω (k + 1) := Complex.isPrimitiveRoot_exp (k + 1) (by lia)
  set w : ℂ := (Real.sqrt y : ℂ) * I
  have hw : w ^ 2 = ((-y : ℝ) : ℂ) := by
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hy]
    push_cast
    ring
  have hB : (((binomialSquare k).eval (-y) : ℝ) : ℂ) =
      ∑ a ∈ range (k + 1), (k.choose a : ℂ) ^ 2 * (w ^ 2) ^ a := by
    rw [hw, binomialSquare, eval_finsetSum]
    push_cast
    simp
  have hsum := sum_roots_of_unity_eq hω w
  rw [← hB] at hsum
  have hnorm : ‖(k + 1 : ℂ) * (((binomialSquare k).eval (-y) : ℝ) : ℂ)‖ ≤
      (k + 1 : ℝ) * (1 + y) ^ k := by
    rw [← hsum]
    refine (norm_sum_le _ _).trans ?_
    have hj (j : ℕ) :
        ‖(1 + w * ω ^ j) ^ k * (1 + w * (ω ^ j)⁻¹) ^ k‖ ≤ (1 + y) ^ k := by
      rw [← mul_pow, norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h := norm_factor_mul_le (Real.sqrt y)
        (z := ω ^ j) (by rw [norm_pow, hω.norm'_eq_one (by lia), one_pow])
      rwa [Real.sq_sqrt hy] at h
    refine (sum_le_sum fun j _ => hj j).trans ?_
    simp
  have hk : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
    exact_mod_cast Complex.norm_natCast (k + 1)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hk] at hnorm
  exact le_of_mul_le_mul_left hnorm (by positivity)

/-- On the nonpositive axis the correction `t B_(n+1)(t)` is bounded by
`|t| (1+|t|)^(n+1)`. -/
theorem abs_correction_eval_le (n : ℕ) {t : ℝ} (ht : t ≤ 0) :
    |(correction n).eval t| ≤ |t| * (1 + |t|) ^ (n + 1) := by
  have h := abs_binomialSquare_eval_neg_le (n + 1) (abs_nonneg t)
  rw [abs_of_nonpos ht, neg_neg] at h
  rw [correction, eval_mul, eval_X, abs_mul, abs_of_nonpos ht]
  exact mul_le_mul_of_nonneg_left h (by linarith)

/-- Lemma 4.1 of Cao–Fu with the correction replaced by its explicit majorant:
crown values that strictly dominate `|t| (1+|t|)^(n+1)` with alternating signs on
a grid of `[-1,0]` give simple negative roots for the whole segment. -/
theorem pencil_roots_of_crown_domination {n : ℕ} (hn : n ≠ 0)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hleft : x 0 = -1) (hright : x (Fin.last (n + 1)) = 0)
    (hdom : ∀ i, |x i| * (1 + |x i|) ^ (n + 1) <
      (-1 : ℝ) ^ (n + 1 - i.val) * (crownPolynomial n).eval (x i))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    (pencil n lam).natDegree = 2 * (n + 1) ∧ (pencil n lam).Splits ∧
      (pencil n lam).roots.Nodup ∧ ∀ z ∈ (pencil n lam).roots, z < 0 := by
  refine pencil_roots_of_sign_domination hn x hx hleft hright (fun i => ?_) hlam hlam₁
  have hxi : x i ≤ 0 := by
    rw [← hright]
    exact hx.monotone (Fin.le_last i)
  exact (abs_correction_eval_le n hxi).trans_lt (hdom i)

end RealRooted.CaoFu
