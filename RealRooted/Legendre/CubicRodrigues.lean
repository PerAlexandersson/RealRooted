/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import RealRooted.Legendre.CubicBinomial
public import RealRooted.Legendre.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Rodrigues' transformation of the binomial sections

The change `x = -u/(1-u)` is the shifted form of `y = (1+x)/(1-x)`.
We derive the exact section transformation by Leibniz' rule and Mathlib's
Rodrigues formula. This is the first identity in Theorem 1 of the unpublished
manuscript `short-proofs/A176331/REPORT.md`.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.LegendrePerturbation

private theorem choose_mul_descFactorial (n m k : ℕ) (hk : k ≤ n) :
    n.choose k * m.descFactorial (n - k) * m.descFactorial k =
      n.factorial * m.choose k * m.choose (n - k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = (n.choose k * k.factorial * (n - k).factorial) *
        m.choose k * m.choose (n - k) := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hk]

private theorem iterate_derivative_one_sub_X_pow (m k : ℕ) :
    derivative^[k] ((1 - X : ℝ[X]) ^ m) =
      C ((-1 : ℝ) ^ k * m.descFactorial k) * (1 - X) ^ (m - k) := by
  rw [show (1 - X : ℝ[X]) ^ m = (X ^ m).comp (1 - X) by simp,
    iterate_derivative_comp_one_sub_X, iterate_derivative_X_pow_eq_C_mul]
  simp only [mul_comp, C_comp, pow_comp, X_comp, map_mul, C_pow, C_neg, C_1, mul_assoc]

private theorem binomialSection_rodrigues (m j : ℕ) :
    X ^ j * (1 - X) ^ j *
        derivative^[m + j] ((X : ℝ[X]) ^ m * (1 - X) ^ m) =
      C ((m + j).factorial : ℝ) *
        mobiusTransform (m + j) (-1) 0 (-1) 1 (binomialSection (m + j) j) := by
  rw [iterate_derivative_mul, mul_sum,
    mobiusTransform_eq_sum _ _ _ _ _ (natDegree_binomialSection_le _ _), mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ m + j := by have := mem_range.mp hk; lia
  rw [coeff_binomialSection _ _ _ hkn, Nat.add_sub_cancel,
    iterate_derivative_X_pow_eq_C_mul, iterate_derivative_one_sub_X_pow]
  simp only [nsmul_eq_mul, map_neg, map_one, map_zero, add_zero, neg_one_mul]
  have hscale :
      ((m + j).choose k : ℝ) * m.descFactorial (m + j - k) * m.descFactorial k =
        ((m + j).factorial : ℝ) * m.choose k * m.choose (m + j - k) := by
    exact_mod_cast choose_mul_descFactorial (m + j) m k hkn
  by_cases hkm : k ≤ m
  · by_cases hmk : m + j - k ≤ m
    · have hxp : j + (m - (m + j - k)) = k := by lia
      have hyp : j + (m - k) = m + j - k := by lia
      rw [show 1 - X = -X + (1 : ℝ[X]) by ring, neg_pow]
      calc
        _ = C (((m + j).choose k : ℝ) * m.descFactorial (m + j - k) *
              m.descFactorial k) * (-1) ^ k *
            (X ^ (j + (m - (m + j - k))) * (-X + 1) ^ (j + (m - k))) := by
          simp only [pow_add, map_mul, C_pow, C_neg, C_1, C_eq_natCast]
          ring
        _ = _ := by
          rw [hscale, hxp, hyp]
          simp only [map_mul, C_eq_natCast]
          ring
    · have hz : m.choose (m + j - k) = 0 := Nat.choose_eq_zero_of_lt (by lia)
      have hd : m.descFactorial (m + j - k) = 0 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, hz, mul_zero]
      simp only [hd, hz, Nat.cast_zero, map_zero, mul_zero, zero_mul]
  · have hz : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by lia)
    have hd : m.descFactorial k = 0 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, hz, mul_zero]
    simp only [hd, hz, Nat.cast_zero, mul_zero, map_zero, zero_mul]

/-- Rodrigues' formula for the real shifted Legendre polynomial. -/
theorem factorial_mul_shiftedLegendreReal (m : ℕ) :
    C (m.factorial : ℝ) * shiftedLegendreReal m =
      derivative^[m] ((X : ℝ[X]) ^ m * (1 - X) ^ m) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (factorial_mul_shiftedLegendre_eq m)
  rw [← iterate_derivative_map] at h
  simpa only [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, C_eq_natCast] using h

/-- Multiplying the transformed section by `n!` gives a derivative of a shifted
Legendre polynomial, with the exact Rodrigues normalization. -/
theorem factorial_mul_mobiusTransform_binomialSection (m j : ℕ) :
    C ((m + j).factorial : ℝ) *
        mobiusTransform (m + j) (-1) 0 (-1) 1 (binomialSection (m + j) j) =
      C (m.factorial : ℝ) * (X * (1 - X)) ^ j *
        derivative^[j] (shiftedLegendreReal m) := by
  rw [← binomialSection_rodrigues m j,
    show m + j = j + m by lia, Function.iterate_add_apply,
    ← factorial_mul_shiftedLegendreReal, iterate_derivative_C_mul, mul_pow]
  ring

end RealRooted.LegendrePerturbation
