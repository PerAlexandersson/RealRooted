/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.Basic
import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
public import RealRooted.Legendre.CubicEnergy
public import Mathlib.Data.Nat.Choose.Central
import RealRooted.Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Central values and the lower bound at Legendre extrema

This file supplies the central-binomial and Sonin-energy ingredients of
Theorem 1 in the unpublished manuscript `short-proofs/A176331/REPORT.md`.
The odd-degree estimate follows the correction in `REFEREE_REPORT.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.LegendrePerturbation

/-- The central binomial coefficient divided by `4ʰ`. -/
def centralRatio (h : ℕ) : ℝ := (Nat.centralBinom h : ℝ) / 4 ^ h

/-- The central binomial ratios have an elementary first-order recurrence. -/
theorem centralRatio_succ (h : ℕ) :
    (2 * (h : ℝ) + 2) * centralRatio (h + 1) =
      (2 * h + 1) * centralRatio h := by
  have hr : ((h : ℝ) + 1) * Nat.centralBinom (h + 1) =
      2 * (2 * h + 1) * Nat.centralBinom h := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ h
  simp only [centralRatio, pow_succ]
  field_simp
  linear_combination 2 * hr

/-- Squared central binomial ratios satisfy `4h bₕ² ≥ 1` for every `h > 0`. -/
theorem one_le_four_mul_centralRatio_sq {h : ℕ} (hh : h ≠ 0) :
    1 ≤ 4 * (h : ℝ) * centralRatio h ^ 2 := by
  induction h with
  | zero => contradiction
  | succ h ih =>
    by_cases hz : h = 0
    · subst h
      norm_num [centralRatio, Nat.centralBinom]
    · have hpos : (0 : ℝ) < h := by positivity
      have hrec := centralRatio_succ h
      have hbound := ih hz
      have heq :
          (2 * (h : ℝ) + 2) ^ 2 * centralRatio (h + 1) ^ 2 =
            (2 * h + 1) ^ 2 * centralRatio h ^ 2 := by
        linear_combination ((2 * (h : ℝ) + 2) * centralRatio (h + 1) +
          (2 * h + 1) * centralRatio h) * hrec
      have hmul := mul_le_mul_of_nonneg_left hbound
        (sq_nonneg (2 * (h : ℝ) + 1))
      push_cast
      apply (mul_le_mul_iff_right₀ (by positivity :
        0 < 4 * (h : ℝ) * (h + 1))).mp
      calc
        4 * (h : ℝ) * (h + 1) * 1 ≤ (2 * h + 1) ^ 2 := by nlinarith
        _ ≤ (2 * h + 1) ^ 2 * (4 * h * centralRatio h ^ 2) := by nlinarith only [hmul]
        _ = 4 * h * (h + 1) * (4 * (h + 1) * centralRatio (h + 1) ^ 2) := by
          linear_combination -4 * (h : ℝ) * heq

/-- The classical Legendre three-term recurrence in the shifted normalization. -/
theorem shiftedLegendreReal_recurrence (n : ℕ) :
    C ((n : ℝ) + 2) * shiftedLegendreReal (n + 2) =
      C (2 * (n : ℝ) + 3) * (1 - 2 * X) * shiftedLegendreReal (n + 1) -
        C ((n : ℝ) + 1) * shiftedLegendreReal n := by
  cases n with
  | zero =>
    simp only [shiftedLegendreReal_zero, shiftedLegendreReal_one,
      shiftedLegendreReal_two, Nat.cast_zero, zero_add, mul_zero, map_ofNat,
      map_one, mul_one]
    ring
  | succ n =>
    have h := shiftedJacobi_recurrence_raw (n + 2) 0 0 (by lia) (by norm_num)
      (by norm_num)
    simp only [add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h
    apply Polynomial.funext
    intro x
    have he := congrArg (fun q : ℝ[X] => q.eval x) h
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X] at he
    simp only [eval_sub, eval_mul, eval_C, eval_one, eval_ofNat, eval_X,
      shiftedLegendreReal_eq_shiftedJacobi]
    push_cast at he ⊢
    apply mul_left_cancel₀ (by positivity : (4 * ((n : ℝ) + 2) * (n + 3)) ≠ 0)
    linear_combination he

private theorem shiftedLegendreReal_center_recurrence (n : ℕ) :
    ((n : ℝ) + 2) * (shiftedLegendreReal (n + 2)).eval (1 / 2) =
      -((n : ℝ) + 1) * (shiftedLegendreReal n).eval (1 / 2) := by
  have h := congrArg (fun q : ℝ[X] => q.eval (1 / 2))
    (shiftedLegendreReal_recurrence n)
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_ofNat, eval_X] at h
  nlinarith

/-- The even shifted Legendre values at the midpoint are central binomial ratios. -/
theorem shiftedLegendreReal_eval_center_even (h : ℕ) :
    (shiftedLegendreReal (2 * h)).eval (1 / 2) = (-1 : ℝ) ^ h * centralRatio h := by
  induction h with
  | zero => simp [centralRatio]
  | succ h ih =>
    have hr := shiftedLegendreReal_center_recurrence (2 * h)
    have hb := centralRatio_succ h
    rw [ih] at hr
    rw [show 2 * (h + 1) = 2 * h + 2 by lia]
    push_cast at hr
    rw [pow_succ]
    apply mul_left_cancel₀ (by positivity : 2 * (h : ℝ) + 2 ≠ 0)
    linear_combination hr + (-1 : ℝ) ^ h * hb

/-- Odd shifted Legendre polynomials vanish at the midpoint. -/
theorem shiftedLegendreReal_eval_center_odd (h : ℕ) :
    (shiftedLegendreReal (2 * h + 1)).eval (1 / 2) = 0 := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hr := shiftedLegendreReal_center_recurrence (2 * h + 1)
    rw [ih] at hr
    have hi : 2 * (h + 1) + 1 = 2 * h + 1 + 2 := by lia
    rw [hi]
    have hn : (0 : ℝ) < (2 * h + 1 : ℕ) + 2 := by positivity
    nlinarith

private theorem shiftedLegendreReal_derivative_center_recurrence (n : ℕ) :
    ((n : ℝ) + 2) * (shiftedLegendreReal (n + 2)).derivative.eval (1 / 2) =
      -2 * (2 * (n : ℝ) + 3) * (shiftedLegendreReal (n + 1)).eval (1 / 2) -
        ((n : ℝ) + 1) * (shiftedLegendreReal n).derivative.eval (1 / 2) := by
  have h := congrArg (fun q : ℝ[X] => q.derivative.eval (1 / 2))
    (shiftedLegendreReal_recurrence n)
  simp only [derivative_sub, derivative_mul, derivative_C, derivative_one,
    derivative_ofNat, derivative_X, eval_add, eval_mul, eval_C, eval_sub,
    eval_zero, eval_one, eval_ofNat, eval_X] at h
  nlinarith

/-- The derivative of an even shifted Legendre polynomial vanishes at the midpoint. -/
theorem shiftedLegendreReal_derivative_eval_center_even (h : ℕ) :
    (shiftedLegendreReal (2 * h)).derivative.eval (1 / 2) = 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hr := shiftedLegendreReal_derivative_center_recurrence (2 * h)
    rw [ih, shiftedLegendreReal_eval_center_odd] at hr
    rw [show 2 * (h + 1) = 2 * h + 2 by lia]
    have hn : (0 : ℝ) < (2 * h : ℕ) + 2 := by positivity
    nlinarith

/-- Odd shifted Legendre derivatives at the midpoint have an explicit central value. -/
theorem shiftedLegendreReal_derivative_eval_center_odd (h : ℕ) :
    (shiftedLegendreReal (2 * h + 1)).derivative.eval (1 / 2) =
      -2 * (2 * (h : ℝ) + 1) * (-1 : ℝ) ^ h * centralRatio h := by
  induction h with
  | zero => norm_num [centralRatio]
  | succ h ih =>
    have hr := shiftedLegendreReal_derivative_center_recurrence (2 * h + 1)
    rw [ih, show 2 * h + 1 + 1 = 2 * (h + 1) by lia,
      shiftedLegendreReal_eval_center_even] at hr
    have hb := centralRatio_succ h
    rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 2 by lia, pow_succ]
    rw [pow_succ] at hr
    push_cast at hr ⊢
    apply mul_left_cancel₀ (by positivity :
      (2 * (h : ℝ) + 3) * (2 * h + 2) ≠ 0)
    linear_combination (2 * (h : ℝ) + 2) * hr -
      2 * (2 * h + 2) ^ 2 * (-1 : ℝ) ^ h * hb

/-- The central Sonin energy in even degree is the squared central binomial ratio. -/
theorem shiftedLegendreReal_energy_center_even (h : ℕ) :
    (energy ((2 * h : ℕ) * ((2 * h : ℕ) + 1))
      (shiftedLegendreReal (2 * h))).eval (1 / 2) = centralRatio h ^ 2 := by
  simp only [energy, eval_add, eval_mul, eval_pow,
    shiftedLegendreReal_eval_center_even, shiftedLegendreReal_derivative_eval_center_even,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  calc
    ((-1 : ℝ) ^ h * centralRatio h) ^ 2 = ((-1 : ℝ) ^ h) ^ 2 * centralRatio h ^ 2 := by ring
    _ = centralRatio h ^ 2 := by rw [Parity.neg_one_pow_sq, one_mul]

/-- The central Sonin energy in odd degree, including degree one. -/
theorem shiftedLegendreReal_energy_center_odd (h : ℕ) :
    (energy ((2 * (h : ℝ) + 1) * (2 * h + 2))
      (shiftedLegendreReal (2 * h + 1))).eval (1 / 2) =
        (2 * (h : ℝ) + 1) * centralRatio h ^ 2 / (2 * h + 2) := by
  simp only [energy, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_sub, eval_one,
    shiftedLegendreReal_eval_center_odd, shiftedLegendreReal_derivative_eval_center_odd]
  have hn : (2 * (h : ℝ) + 1) ≠ 0 := by positivity
  have hm : (2 * (h : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring_nf
  rw [show (-1 : ℝ) ^ (h * 2) = 1 by rw [pow_mul]; exact Parity.neg_one_pow_sq h]
  ring

/-- The central Sonin energy of a positive-degree Legendre polynomial is at least `1/(2n)`. -/
theorem one_le_two_mul_shiftedLegendreReal_energy {n : ℕ} (hn : n ≠ 0) :
    1 ≤ 2 * (n : ℝ) *
      (energy ((n : ℝ) * (n + 1)) (shiftedLegendreReal n)).eval (1 / 2) := by
  rcases Nat.even_or_odd n with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hh : h ≠ 0 := by lia
    rw [show h + h = 2 * h by lia]
    have he := shiftedLegendreReal_energy_center_even h
    push_cast at he ⊢
    rw [he]
    nlinarith [one_le_four_mul_centralRatio_sq hh]
  · push_cast
    rw [show (2 * (h : ℝ) + 1) * (2 * h + 1 + 1) =
      (2 * h + 1) * (2 * h + 2) by ring,
      shiftedLegendreReal_energy_center_odd, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0 < 2 * (h : ℝ) + 2)).mpr
    by_cases hh : h = 0
    · subst h
      norm_num [centralRatio]
    · have hbound := one_le_four_mul_centralRatio_sq hh
      have hm := mul_le_mul_of_nonneg_left hbound
        (by positivity : 0 ≤ 2 * (h : ℝ) + 2)
      nlinarith [sq_nonneg (centralRatio h)]

/-- At every stationary point of a positive-degree shifted Legendre polynomial,
its squared value is at least `1/(2n)`. -/
theorem shiftedLegendreReal_sq_eval_ge {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : (shiftedLegendreReal n).derivative.eval x = 0) :
    1 / (2 * (n : ℝ)) ≤ (shiftedLegendreReal n).eval x ^ 2 := by
  have hc := one_le_two_mul_shiftedLegendreReal_energy hn
  have he := shiftedLegendreReal_energy_le_sq hn hx
  apply (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (n : ℝ))]

end RealRooted.LegendrePerturbation
