/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.CubicBinomial
public import RealRooted.Legendre.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
public import Mathlib.Analysis.Real.Pi.Bounds
public import RealRooted.Legendre.CubicSections
import RealRooted.Legendre.CubicSignGrid
import RealRooted.Legendre.CubicBounds
import RealRooted.Legendre.CubicTail
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Weighted transformed rows and their extremum signs

We assemble the head and tail comparison from Theorem 1 of the unpublished
manuscript `short-proofs/A176331/REPORT.md`, including the independent tail
weights and the small-degree bounds specified in `REFEREE_REPORT.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Real

namespace RealRooted.LegendrePerturbation

/-- The weighted row after the denominator-cleared change `x = -u/(1-u)`. -/
def transformedPolynomial (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  mobiusTransform n (-1) 0 (-1) 1 (polynomial n a)

/-- The weighted transformed row is the weighted sum of its signed sections. -/
theorem transformedPolynomial_eq_sum (n : ℕ) (a : ℕ → ℝ) :
    transformedPolynomial n a =
      ∑ j ∈ range (n / 2 + 1), C (a j) * transformedSection n j := by
  rw [transformedPolynomial, polynomial, mobiusTransform_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [mobiusTransform_C_mul, transformedSection, map_mul]
  ring

/-- Every positive-index transformed section vanishes at both endpoints. -/
theorem transformedSection_eval_endpoints {n j : ℕ} (hj : j ≤ n) (hj0 : j ≠ 0) :
    (transformedSection n j).eval 0 = 0 ∧ (transformedSection n j).eval 1 = 0 := by
  have h := factorial_mul_transformedSection (n - j) j
  rw [Nat.sub_add_cancel hj] at h
  have hc : (n.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · have he := congrArg (fun q : ℝ[X] => q.eval 0) h
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_mul, zero_pow hj0, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hc
  · have he := congrArg (fun q : ℝ[X] => q.eval 1) h
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      sub_self, mul_zero, zero_pow hj0, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hc

/-- The endpoint values of a row with zeroth weight one agree with Legendre. -/
theorem transformedPolynomial_eval_endpoints {a : ℕ → ℝ} (n : ℕ) (ha : a 0 = 1) :
    (transformedPolynomial n a).eval 0 = 1 ∧
      (transformedPolynomial n a).eval 1 = (-1 : ℝ) ^ n := by
  have hterm (j : ℕ) (hj : j ∈ range (n / 2 + 1)) (hj0 : j ≠ 0) :
      (transformedSection n j).eval 0 = 0 ∧ (transformedSection n j).eval 1 = 0 := by
    apply transformedSection_eval_endpoints _ hj0
    have := mem_range.mp hj
    have := Nat.div_le_self n 2
    lia
  rw [transformedPolynomial_eq_sum]
  constructor
  · rw [eval_finsetSum, sum_eq_single 0]
    · simp only [eval_mul, eval_C, ha, one_mul, transformedSection_zero,
        shiftedLegendreReal_eval_zero]
    · intro j hj hj0
      simp only [eval_mul, eval_C, (hterm j hj hj0).1, mul_zero]
    · simp
  · rw [eval_finsetSum, sum_eq_single 0]
    · simp only [eval_mul, eval_C, ha, one_mul, transformedSection_zero,
        shiftedLegendreReal_eval_one]
    · intro j hj hj0
      simp only [eval_mul, eval_C, (hterm j hj hj0).2, mul_zero]
    · simp

/-- The exact normalized head at an interior stationary point. -/
theorem first_three_transformedSections_eval (n : ℕ) (q : ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hu : (shiftedLegendreReal (n + 4)).derivative.eval u = 0) :
    (transformedSection (n + 4) 0).eval u +
        q * (transformedSection (n + 4) 1).eval u +
        q ^ 2 * (transformedSection (n + 4) 2).eval u =
      (1 - q * (4 * u * (1 - u)) / 2 + q ^ 2 *
        (((2 * (n : ℝ) + 7) / (n + 3)) * (4 * u * (1 - u)) ^ 2 / 4 -
          ((n : ℝ) + 5) / (4 * (n + 3)) * (4 * u * (1 - u)))) *
          (shiftedLegendreReal (n + 4)).eval u := by
  rw [transformedSection_zero, transformedSection_one_eval (n + 2) hu0 hu1 hu,
    transformedSection_two_eval n hu0 hu1 hu]
  field_simp
  ring

/-- The independent weighted tail has absolute value at most the Gaussian
constant times the absolute Legendre value, at every interior stationary point. -/
theorem abs_transformedPolynomial_tail_le {a : ℕ → ℝ} (n : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hu : (shiftedLegendreReal n).derivative.eval u = 0)
    (ha : ∀ j, 3 ≤ j → |a j| ≤ 1) :
    |∑ j ∈ Ico 3 (n / 2 + 1), a j * (transformedSection n j).eval u| ≤
      Real.sqrt (2 * Real.pi) * |(shiftedLegendreReal n).eval u| / 4 := by
  apply abs_sum_mul_le_quarter (by positivity) _ a _
  · intro j hj
    exact ha j (mem_Ico.mp hj).1
  · intro j hj
    have hji := mem_Ico.mp hj
    have hj0 : j ≠ 0 := by lia
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hnj : k + 1 ≤ n - (k + 1) := by
      have := Nat.mod_add_div n 2
      have := Nat.mod_lt n (by decide : 0 < 2)
      lia
    have he : n - (k + 1) + (k + 1) = n := by lia
    have h := abs_transformedSection_eval_le (n - (k + 1)) k hnj hu0 hu1
      (by rwa [he])
    rw [he] at h
    simpa only [Nat.succ_eq_add_one, mul_right_comm] using h

end RealRooted.LegendrePerturbation
