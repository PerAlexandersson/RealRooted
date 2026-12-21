/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
public import RealRooted.Legendre.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The Sonin energy of shifted Legendre polynomials

The energy identity and its minimum at the midpoint are the differential
part of the extremum estimate in Theorem 1 of the unpublished manuscript
`short-proofs/A176331/REPORT.md`. The argument is given for an arbitrary
polynomial satisfying the shifted Legendre differential equation.
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted.LegendrePerturbation

/-- The Sonin energy for the shifted Legendre equation with eigenvalue `l`. -/
def energy (l : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p ^ 2 + C l⁻¹ * X * (1 - X) * p.derivative ^ 2

/-- The Sonin energy derivative has the sign of the displacement from the
midpoint for a solution of the shifted Legendre equation. -/
theorem derivative_energy {l : ℝ} (hl : l ≠ 0) {p : ℝ[X]}
    (hp : X * (1 - X) * p.derivative.derivative +
      (1 - 2 * X) * p.derivative + C l * p = 0) :
    (energy l p).derivative = C l⁻¹ * (2 * X - 1) * p.derivative ^ 2 := by
  apply Polynomial.funext
  intro x
  have h := congrArg (fun q : ℝ[X] => q.eval x) hp
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat,
    eval_C, eval_zero] at h
  simp only [energy, derivative_add, derivative_pow, derivative_mul, derivative_C,
    derivative_X, derivative_sub, derivative_one, eval_add, eval_mul, eval_sub,
    eval_pow, eval_C, eval_X, eval_ofNat, eval_one, eval_zero]
  field_simp
  linear_combination 2 * p.derivative.eval x * h

/-- The Sonin energy of a polynomial solution attains its minimum at `1/2`. -/
theorem energy_center_le {l : ℝ} (hl : 0 < l) {p : ℝ[X]}
    (hp : X * (1 - X) * p.derivative.derivative +
      (1 - 2 * X) * p.derivative + C l * p = 0) (x : ℝ) :
    (energy l p).eval (1 / 2) ≤ (energy l p).eval x := by
  have hd (y : ℝ) : deriv (fun y => (energy l p).eval y) y =
      l⁻¹ * (p.derivative.eval y) ^ 2 * (2 * y - 1) := by
    rw [Polynomial.deriv, derivative_energy hl.ne' hp]
    simp only [eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one, eval_pow]
    ring
  rcases le_total x (1 / 2) with hx | hx
  · exact antitoneOn_of_deriv_nonpos (convex_Iic _) (energy l p).continuous.continuousOn
      (energy l p).differentiable.differentiableOn (fun y hy => by
        rw [hd]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith [Set.mem_Iic.1 (interior_subset hy)])) hx (le_refl (1 / 2 : ℝ)) hx
  · exact monotoneOn_of_deriv_nonneg (convex_Ici _) (energy l p).continuous.continuousOn
      (energy l p).differentiable.differentiableOn (fun y hy => by
        rw [hd]
        exact mul_nonneg (by positivity)
          (by linarith [Set.mem_Ici.1 (interior_subset hy)])) (le_refl (1 / 2 : ℝ)) hx hx

/-- Shifted Legendre polynomials satisfy the equation used by the Sonin energy. -/
theorem shiftedLegendreReal_differential_equation (n : ℕ) :
    X * (1 - X) * (shiftedLegendreReal n).derivative.derivative +
      (1 - 2 * X) * (shiftedLegendreReal n).derivative +
        C ((n : ℝ) * (n + 1)) * shiftedLegendreReal n = 0 := by
  rw [shiftedLegendreReal_eq_shiftedJacobi]
  simpa only [zero_add, zero_mul, add_zero, map_one, map_ofNat] using
    shiftedJacobi_differential_equation n 0 0

/-- At every stationary point, the squared Legendre value dominates its
central Sonin energy. -/
theorem shiftedLegendreReal_energy_le_sq {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : (shiftedLegendreReal n).derivative.eval x = 0) :
    (energy ((n : ℝ) * (n + 1)) (shiftedLegendreReal n)).eval (1 / 2) ≤
      (shiftedLegendreReal n).eval x ^ 2 := by
  have h := energy_center_le (p := shiftedLegendreReal n)
    (by positivity : 0 < (n : ℝ) * (n + 1))
    (shiftedLegendreReal_differential_equation n) x
  simpa only [energy, eval_add, eval_mul, eval_pow, hx, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero] using h

end RealRooted.LegendrePerturbation
