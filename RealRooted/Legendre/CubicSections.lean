/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.CubicBinomial
public import RealRooted.Legendre.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.MobiusTransform
import RealRooted.Legendre.CubicRodrigues
import RealRooted.Legendre.CubicLowering
import RealRooted.Legendre.CubicCentral
import RealRooted.Legendre.CubicEnergy
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Binomial sections at Legendre extrema

The transformed sections extend polynomially to both endpoints. We prove
exact identities for the first two sections at every interior stationary
point, using the simplified second ratio from `REFEREE_REPORT.md` for the
unpublished manuscript `short-proofs/A176331/REPORT.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.LegendrePerturbation

/-- The signed section after `x = -u/(1-u)`, with its denominator cleared. -/
def transformedSection (n j : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ j) *
    mobiusTransform n (-1) 0 (-1) 1 (binomialSection n j)

/-- The Rodrigues normalization of the signed transformed section. -/
theorem factorial_mul_transformedSection (m j : ℕ) :
    C ((m + j).factorial : ℝ) * transformedSection (m + j) j =
      C ((-1 : ℝ) ^ j * m.factorial) * (X * (1 - X)) ^ j *
        derivative^[j] (shiftedLegendreReal m) := by
  rw [transformedSection]
  calc
    _ = C ((-1 : ℝ) ^ j) * (C ((m + j).factorial : ℝ) *
        mobiusTransform (m + j) (-1) 0 (-1) 1 (binomialSection (m + j) j)) := by ring
    _ = _ := by
      rw [factorial_mul_mobiusTransform_binomialSection, map_mul]
      ring

/-- The zeroth transformed section is the shifted Legendre polynomial itself. -/
theorem transformedSection_zero (n : ℕ) :
    transformedSection n 0 = shiftedLegendreReal n := by
  have h := factorial_mul_transformedSection n 0
  simp only [add_zero, pow_zero, one_mul, Function.iterate_zero, id_eq, mul_one] at h
  exact mul_left_cancel₀ (by simp [Nat.factorial_ne_zero] :
    C (n.factorial : ℝ) ≠ 0) h

/-- The first transformed section is `-2u(1-u)` times the Legendre value at
an interior stationary point. -/
theorem transformedSection_one_eval (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx : (shiftedLegendreReal (n + 2)).derivative.eval x = 0) :
    (transformedSection (n + 2) 1).eval x =
      -2 * x * (1 - x) * (shiftedLegendreReal (n + 2)).eval x := by
  have h := congrArg (fun q : ℝ[X] => q.eval x)
    (factorial_mul_transformedSection (n + 1) 1)
  simp only [pow_one, Function.iterate_one, eval_mul, eval_C,
    eval_X, eval_sub, eval_one] at h
  rw [shiftedLegendreReal_derivative_eval_pred (n + 1) hx0 hx1 hx] at h
  have hf : ((n + 1 + 1).factorial : ℝ) =
      ((n : ℝ) + 2) * (n + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hf] at h
  push_cast at h
  apply mul_left_cancel₀ (by positivity :
    ((n : ℝ) + 2) * (n + 1).factorial ≠ 0)
  linear_combination h

/-- The second transformed section at an interior stationary point. The
coefficient of the linear term in `u(1-u)` is `(n+5)/(n+3)`. -/
theorem transformedSection_two_eval (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hx : (shiftedLegendreReal (n + 4)).derivative.eval x = 0) :
    (transformedSection (n + 4) 2).eval x =
      (4 * (2 * (n : ℝ) + 7) / (n + 3) * (x * (1 - x)) ^ 2 -
        ((n : ℝ) + 5) / (n + 3) * (x * (1 - x))) *
          (shiftedLegendreReal (n + 4)).eval x := by
  have hprev := shiftedLegendreReal_eval_pred_of_derivative_eq_zero (n + 3) hx
  have hder := shiftedLegendreReal_derivative_eval_pred (n + 3) hx0 hx1 hx
  have hr := congrArg (fun q : ℝ[X] => q.eval x) (shiftedLegendreReal_recurrence (n + 2))
  have hd := congrArg (fun q : ℝ[X] => q.eval x) (derivative_shiftedLegendreReal_succ (n + 2))
  have ho := congrArg (fun q : ℝ[X] => q.eval x)
    (shiftedLegendreReal_differential_equation (n + 2))
  have ht := congrArg (fun q : ℝ[X] => q.eval x)
    (factorial_mul_transformedSection (n + 2) 2)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_one, eval_ofNat,
    eval_X, eval_zero, Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    neg_one_sq] at hr hd ho ht
  rw [hprev] at hr
  rw [hder] at hd
  have hf : ((n + 2 + 2).factorial : ℝ) =
      ((n : ℝ) + 4) * (n + 3) * (n + 2).factorial := by
    rw [show n + 2 + 2 = (n + 2) + 1 + 1 by lia, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    ring
  rw [hf] at ht
  push_cast at hr hd ho ht
  have hratio : ((n : ℝ) + 3) * (transformedSection (n + 4) 2).eval x =
      (4 * (2 * (n : ℝ) + 7) * (x * (1 - x)) ^ 2 -
        ((n : ℝ) + 5) * (x * (1 - x))) *
          (shiftedLegendreReal (n + 4)).eval x := by
    apply mul_left_cancel₀ (by positivity :
      ((n : ℝ) + 4) * (n + 2).factorial ≠ 0)
    linear_combination ht +
      (n + 2).factorial * x * (1 - x) *
        (ho + hd - ((n : ℝ) + 4) * hr)
  apply mul_left_cancel₀ (by positivity : (n : ℝ) + 3 ≠ 0)
  field_simp
  linear_combination hratio

end RealRooted.LegendrePerturbation
