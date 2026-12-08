/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.Basic
import RealRooted.Legendre.CubicEnergy
import RealRooted.Legendre.CubicCentral
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Differential degree-raising and degree-lowering identities

We derive the first-order Legendre identities from the existing Jacobi
differential equation and three-term recurrence. The evaluations at stationary
points are used in Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.LegendrePerturbation

private theorem derivative_eval_of_raise {n : ℕ}
    (hraise : C ((n : ℝ) + 1) * shiftedLegendreReal (n + 1) =
      C ((n : ℝ) + 1) * (1 - 2 * X) * shiftedLegendreReal n +
        2 * X * (1 - X) * (shiftedLegendreReal n).derivative) (x : ℝ) :
    (shiftedLegendreReal (n + 1)).derivative.eval x =
      (1 - 2 * x) * (shiftedLegendreReal n).derivative.eval x -
        2 * ((n : ℝ) + 1) * (shiftedLegendreReal n).eval x := by
  have hd := congrArg (fun q : ℝ[X] => q.derivative.eval x) hraise
  have ho := congrArg (fun q : ℝ[X] => q.eval x)
    (shiftedLegendreReal_differential_equation n)
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub,
    derivative_one, derivative_ofNat, derivative_X, eval_add, eval_mul,
    eval_sub, eval_C, eval_one, eval_ofNat, eval_X, eval_zero] at hd
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_ofNat, eval_X,
    eval_C, eval_zero] at ho
  apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
  linear_combination hd + 2 * ho

/-- The first-order degree-raising identity for shifted Legendre polynomials. -/
theorem shiftedLegendreReal_raise (n : ℕ) :
    C ((n : ℝ) + 1) * shiftedLegendreReal (n + 1) =
      C ((n : ℝ) + 1) * (1 - 2 * X) * shiftedLegendreReal n +
        2 * X * (1 - X) * (shiftedLegendreReal n).derivative := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Polynomial.funext
    intro x
    have hd := derivative_eval_of_raise ih x
    have hi := congrArg (fun q : ℝ[X] => q.eval x) ih
    have hr := congrArg (fun q : ℝ[X] => q.eval x) (shiftedLegendreReal_recurrence n)
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_ofNat, eval_X] at hi hr ⊢
    push_cast
    linear_combination hr + (1 - 2 * x) * hi - 2 * x * (1 - x) * hd

/-- The derivative of the next shifted Legendre polynomial in terms of the
current polynomial and its derivative. -/
theorem derivative_shiftedLegendreReal_succ (n : ℕ) :
    (shiftedLegendreReal (n + 1)).derivative =
      (1 - 2 * X) * (shiftedLegendreReal n).derivative -
        C (2 * ((n : ℝ) + 1)) * shiftedLegendreReal n := by
  apply Polynomial.funext
  intro x
  simpa only [eval_sub, eval_mul, eval_C, eval_one, eval_ofNat, eval_X] using
    derivative_eval_of_raise (shiftedLegendreReal_raise n) x

/-- The first-order degree-lowering identity for shifted Legendre polynomials. -/
theorem shiftedLegendreReal_lower (n : ℕ) :
    2 * X * (1 - X) * (shiftedLegendreReal (n + 1)).derivative =
      C ((n : ℝ) + 1) *
        ((1 - 2 * X) * shiftedLegendreReal (n + 1) - shiftedLegendreReal n) := by
  apply Polynomial.funext
  intro x
  have hd := derivative_eval_of_raise (shiftedLegendreReal_raise n) x
  have hi := congrArg (fun q : ℝ[X] => q.eval x) (shiftedLegendreReal_raise n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_ofNat, eval_X] at hi ⊢
  linear_combination -(1 - 2 * x) * hi + 2 * x * (1 - x) * hd

/-- At a stationary point, the previous Legendre value is the current value
multiplied by the centered coordinate. -/
theorem shiftedLegendreReal_eval_pred_of_derivative_eq_zero (n : ℕ) {x : ℝ}
    (hx : (shiftedLegendreReal (n + 1)).derivative.eval x = 0) :
    (shiftedLegendreReal n).eval x =
      (1 - 2 * x) * (shiftedLegendreReal (n + 1)).eval x := by
  have h := congrArg (fun q : ℝ[X] => q.eval x) (shiftedLegendreReal_lower n)
  simp only [eval_mul, eval_sub, eval_C, eval_one, eval_ofNat, eval_X, hx, mul_zero] at h
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/-- At an interior stationary point, the derivative of the previous Legendre
polynomial is twice the degree times the current Legendre value. -/
theorem shiftedLegendreReal_derivative_eval_pred (n : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1)
    (hx : (shiftedLegendreReal (n + 1)).derivative.eval x = 0) :
    (shiftedLegendreReal n).derivative.eval x =
      2 * ((n : ℝ) + 1) * (shiftedLegendreReal (n + 1)).eval x := by
  have hp := shiftedLegendreReal_eval_pred_of_derivative_eq_zero n hx
  have hi := congrArg (fun q : ℝ[X] => q.eval x) (shiftedLegendreReal_raise n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_ofNat, eval_X] at hi
  rw [hp] at hi
  apply mul_left_cancel₀ (by positivity : 2 * x * (1 - x) ≠ 0)
  linear_combination -hi

end RealRooted.LegendrePerturbation
