/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-modulus pairs in the cubic Vieta argument

The sum and product parametrization used in Section 6 of
https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654.
-/

public section

open scoped ComplexConjugate

namespace Complex

/-- The product of two equal-modulus numbers is a positive real multiple of
the square of their sum, unless their sum vanishes. -/
theorem mul_eq_normSq_div_mul_sq {a b : ℂ} (hn : ‖a‖ = ‖b‖) (hs : a + b ≠ 0) :
    a * b = (Complex.normSq a / Complex.normSq (a + b) : ℝ) * (a + b) ^ 2 := by
  have hn' : (Complex.normSq a : ℂ) = Complex.normSq b := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hs' : (Complex.normSq (a + b) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr hs).ne'
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hs']
  simp only [← Complex.mul_conj, map_add] at hn' ⊢
  linear_combination (-(a + b) * a) * hn'

/-- Distinct equal-modulus numbers have squared norm greater than one quarter
of the squared norm of their sum. -/
theorem one_div_four_lt_normSq_div {a b : ℂ} (hn : ‖a‖ = ‖b‖) (hab : a ≠ b)
    (hs : a + b ≠ 0) :
    (1 / 4 : ℝ) < Complex.normSq a / Complex.normSq (a + b) := by
  have hn' : Complex.normSq a = Complex.normSq b := by
    simpa only [Complex.normSq_eq_norm_sq] using congrArg (fun r : ℝ => r ^ 2) hn
  apply (lt_div_iff₀ (Complex.normSq_pos.mpr hs)).mpr
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hab)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at hn' hd ⊢
  nlinarith

/-- Every factor greater than one quarter is realized by a distinct
same-modulus pair with prescribed nonzero sum. -/
theorem exists_equal_norm_pair {k : ℝ} (hk : (1 / 4 : ℝ) < k) {s : ℂ} (hs : s ≠ 0) :
    ∃ a b : ℂ, a ≠ b ∧ a + b = s ∧ a * b = (k : ℂ) * s ^ 2 ∧
      ‖a‖ = ‖b‖ ∧ Complex.normSq a = k * Complex.normSq s := by
  obtain ⟨w, h1, h2, h3⟩ : ∃ w : ℂ, w + conj w = 1 ∧ Complex.normSq w = k ∧
      w ≠ conj w := by
    have ht : Real.sqrt (k - 1 / 4) ^ 2 = k - 1 / 4 := Real.sq_sqrt (by linarith)
    have ht0 : 0 < Real.sqrt (k - 1 / 4) := Real.sqrt_pos.mpr (by linarith)
    refine ⟨⟨1 / 2, Real.sqrt (k - 1 / 4)⟩, ?_, ?_, fun h ↦ ?_⟩
    · exact Complex.ext (by norm_num) (by norm_num)
    · rw [Complex.normSq_mk]; nlinarith
    · have := congrArg Complex.im h
      norm_num at this
      linarith
  have hw : w * conj w = k := by rw [Complex.mul_conj, h2]
  refine ⟨s * w, s * conj w, fun h ↦ h3 (mul_left_cancel₀ hs h), ?_, ?_,
    by rw [norm_mul, norm_mul, Complex.norm_conj], by rw [map_mul, h2, mul_comm]⟩
  · rw [← mul_add, h1, mul_one]
  · linear_combination s ^ 2 * hw

end Complex
