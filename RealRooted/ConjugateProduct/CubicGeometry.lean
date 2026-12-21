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
  have hn' : Complex.normSq a = Complex.normSq b := by
    simpa only [Complex.normSq_eq_norm_sq] using congrArg (fun r : ℝ => r ^ 2) hn
  have he : a * b * conj (a + b) = (Complex.normSq a : ℂ) * (a + b) := by
    calc
      _ = (Complex.normSq a : ℂ) * b + (Complex.normSq b : ℂ) * a := by
        rw [← Complex.mul_conj a, ← Complex.mul_conj b, map_add]
        ring
      _ = _ := by rw [← hn']; ring
  have hns : Complex.normSq (a + b) ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have he' := congrArg (fun z : ℂ => z * (a + b)) he
  have hs' : (Complex.normSq (a + b) : ℂ) ≠ 0 := by exact_mod_cast hns
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hs']
  calc
    a * b * (Complex.normSq (a + b) : ℂ) =
        (Complex.normSq a : ℂ) * (a + b) ^ 2 := by
      rw [← Complex.mul_conj]
      linear_combination he'
    _ = _ := by ring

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
