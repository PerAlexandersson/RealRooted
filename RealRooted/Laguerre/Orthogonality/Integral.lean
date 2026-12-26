/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Laguerre.Orthogonality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral form of generalized Laguerre orthogonality

This file identifies the signed Gamma moment pairing with the classical
positive-half-line integral after substituting `-x` into the sign-reversed
polynomials.
-/

@[expose] public section

open Polynomial Set MeasureTheory

noncomputable section

namespace RealRooted

/-- The positive-half-line integrand represented by the signed Laguerre
moment functional. -/
def generalizedLaguerreIntegrand (α : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval (-x) * x ^ α * Real.exp (-x)

/-- The generalized Laguerre integrand is integrable on the positive
half-line in the open classical parameter range. -/
theorem integrableOn_generalizedLaguerreIntegrand
    {α : ℝ} (hα : -1 < α) (p : ℝ[X]) :
    IntegrableOn (generalizedLaguerreIntegrand α p) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      refine (hp.add hq).congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [generalizedLaguerreIntegrand, add_mul]
  | monomial n c =>
      have hs : 0 < α + (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hs).const_mul
        (c * (-1 : ℝ) ^ n)) (fun x hx => ?_) measurableSet_Ioi
      rw [generalizedLaguerreIntegrand, eval_monomial, neg_pow, add_sub_cancel_right,
        add_comm α, Real.rpow_add hx, Real.rpow_natCast]
      ring

/-- The monomial integrand is the Gamma integrand scaled by a sign. -/
private theorem laguerreIntegrand_monomial (α c : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedLaguerreIntegrand α (monomial n c) x =
      c * ((-1 : ℝ) ^ n * (Real.exp (-x) * x ^ (α + n))) := by
  rw [generalizedLaguerreIntegrand, eval_monomial, neg_pow, add_comm α, Real.rpow_add hx,
    Real.rpow_natCast]
  ring

/-- The signed Gamma functional is integration against the classical
Laguerre weight after the sign reversal `x ↦ -x`. -/
theorem generalizedLaguerreFunctional_eq_integral
    {α : ℝ} (hα : -1 < α) (p : ℝ[X]) :
    generalizedLaguerreFunctional α p =
      ∫ x in Ioi 0, generalizedLaguerreIntegrand α p x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [generalizedLaguerreFunctional_add, hp, hq,
        ← MeasureTheory.integral_add
          (integrableOn_generalizedLaguerreIntegrand hα p)
          (integrableOn_generalizedLaguerreIntegrand hα q)]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        simp [generalizedLaguerreIntegrand, add_mul]
  | monomial n c =>
      rw [generalizedLaguerreFunctional_monomial, generalizedLaguerreMoment,
        Real.Gamma_eq_integral (by linarith [n.cast_nonneg (α := ℝ)]), add_sub_cancel_right,
        ← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
        (laguerreIntegrand_monomial α c n hx).symm

/-- The moment pairing is the classical generalized Laguerre integral after
sign reversal. -/
theorem generalizedLaguerreInner_eq_integral
    {α : ℝ} (hα : -1 < α) (p q : ℝ[X]) :
    generalizedLaguerreInner α p q =
      ∫ x in Ioi 0,
        p.eval (-x) * q.eval (-x) * x ^ α * Real.exp (-x) := by
  change generalizedLaguerreFunctional α (p * q) = _
  rw [generalizedLaguerreFunctional_eq_integral hα]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp [generalizedLaguerreIntegrand]

/-- The normalized Favard functional has the classical positive-half-line
integral realization after the sign reversal `x ↦ -x`, scaled by its total
mass. -/
theorem generalizedLaguerre_favardFunctional_integral
    {α : ℝ} (hα : -1 < α) (p : ℝ[X]) :
    generalizedLaguerreMoment α 0 *
        (generalizedLaguerre_satisfiesFavardRecurrence α).functional p =
      ∫ x in Ioi 0, generalizedLaguerreIntegrand α p x := by
  rw [← generalizedLaguerreFunctional_eq_favardFunctional hα,
    generalizedLaguerreFunctional_eq_integral hα]

/-- The normalized Favard pairing has the classical positive-half-line
integral realization after the sign reversal `x ↦ -x`, scaled by its total
mass. -/
theorem generalizedLaguerre_favardPairing_integral
    {α : ℝ} (hα : -1 < α) (p q : ℝ[X]) :
    generalizedLaguerreMoment α 0 *
        (generalizedLaguerre_satisfiesFavardRecurrence α).pairing p q =
      ∫ x in Ioi 0,
        p.eval (-x) * q.eval (-x) * x ^ α * Real.exp (-x) := by
  rw [← generalizedLaguerreInner_eq_favardPairing hα,
    generalizedLaguerreInner_eq_integral hα]

/-- Distinct generalized Laguerre polynomials satisfy the classical integral
orthogonality relation. -/
theorem generalizedLaguerre_integral_orthogonal
    {α : ℝ} (hα : -1 < α) {m n : ℕ} (hmn : m ≠ n) :
    (∫ x in Ioi 0,
      (generalizedLaguerre m α).eval (-x) *
        (generalizedLaguerre n α).eval (-x) *
          x ^ α * Real.exp (-x)) = 0 := by
  rw [← generalizedLaguerreInner_eq_integral hα]
  exact generalizedLaguerre_pairwise_orthogonal hα hmn

end RealRooted
