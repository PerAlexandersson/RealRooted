module

import Mathlib.Analysis.MeanInequalities
public import RealRooted.DerivativeRecurrence.RootWindow
import RealRooted.Mathlib.Algebra.Polynomial.Derivative.Prod

/-!
# The outer selected-height bound

This file proves the uniform height bound at a critical point lying strictly
to the left of every root of a normalized polynomial with negative roots: if
`f(0) = 1`, `f` has degree `d > 0` and only negative roots, `s` lies left of every root and
`2(2d+1) f(s) + (1 - 4s) f'(s) = 0`, then `(-1)^d f(s) > (2d)^d`.  This settles the outer
selected slots of the A101280 orbit (issue #1342); the interior slots need an
orbit-specific invariant, since the generic closures `f + 1 ≼ X Δ` and `Tail ≼ Δ` are false.
-/

public section

open Polynomial
open scoped BigOperators

namespace RealRooted

private theorem fin_prod_le_avg_pow {d : ℕ} (hd : d ≠ 0) (e : Fin d → ℝ)
    (he : ∀ i, 0 ≤ e i) :
    ∏ i, e i ≤ ((∑ i, e i) / (d : ℝ)) ^ d := by
  have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) e (fun _ _ => by positivity)
      (by simpa using Nat.pos_of_ne_zero hd) (fun i _ => he i)
  have h' : (∏ i, e i) ^ ((d : ℝ)⁻¹) ≤ (∑ i, e i) / (d : ℝ) := by
    simpa only [Real.rpow_one, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_mul, Finset.sum_const, mul_one] using h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => he i) _) h' d
  rwa [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ => he i) hd] at hpow

/-- Suppose `f` is the product of `d ≠ 0` normalized linear factors with roots
`-a i < 0`. If `s` lies strictly to the left of every root and satisfies the
displayed critical-point equation, then its signed height is strictly larger
than `(2 * d) ^ d`.

The factorization encodes both `f(0) = 1` and that all roots of `f` are
negative, counted with multiplicity. -/
theorem two_mul_degree_pow_lt_signed_eval_of_outer_critical
    {f : ℝ[X]} {d : ℕ} (hd : d ≠ 0) (a : Fin d → ℝ)
    (ha : ∀ i, 0 < a i)
    (hfactor : f = Finset.univ.prod
      (fun i : Fin d => (1 : ℝ[X]) + C ((a i)⁻¹) * X))
    {s : ℝ} (hs : ∀ i, s < -a i)
    (hcritical : 2 * (2 * (d : ℝ) + 1) * f.eval s +
      (1 - 4 * s) * f.derivative.eval s = 0) :
    (2 * (d : ℝ)) ^ d < (-1) ^ d * f.eval s := by
  let e : Fin d → ℝ := fun i => a i / (-s - a i)
  have hx : ∀ i, 0 < -s - a i := fun i => by linarith [hs i]
  have he : ∀ i, 0 < e i := fun i => div_pos (ha i) (hx i)
  have hg : ∀ i, ((1 : ℝ[X]) + C (a i)⁻¹ * X).eval s = -(e i)⁻¹ := fun i => by
    simp only [e, eval_add, eval_one, eval_mul, eval_C, eval_X, inv_div]
    field_simp [(ha i).ne']
    ring
  have hfs : f.eval s = ∏ i, -(e i)⁻¹ := by
    rw [hfactor, eval_prod]
    exact Finset.prod_congr rfl fun i _ => hg i
  have hf0 : f.eval s ≠ 0 := by
    rw [hfs]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using (he i).ne'
  set T := ∑ i, (a i)⁻¹ / -(e i)⁻¹ with hT
  have hder : f.derivative.eval s = T * f.eval s := by
    rw [← div_eq_iff hf0, hfactor, eval_derivative_prod_div_eval_prod _ _ _ fun i _ =>
      (hg i).trans_ne (by simpa using (he i).ne')]
    simp only [derivative_add, derivative_one, derivative_C_mul_X, zero_add, eval_C, hg, hT]
  have hcrit : 2 * (2 * (d : ℝ) + 1) + T - 4 * (s * T) = 0 :=
    mul_right_cancel₀ hf0 (by linear_combination hcritical - (1 - 4 * s) * hder)
  have hTneg : T < 0 := by
    rw [hT]
    exact Finset.sum_neg (fun i _ => div_neg_of_pos_of_neg (inv_pos.2 (ha i))
      (neg_neg_of_pos (inv_pos.2 (he i)))) ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
  have hsum : ∑ i, e i = s * T - d := by
    rw [hT, Finset.mul_sum, show (d : ℝ) = ∑ _i : Fin d, 1 by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e]
    field_simp [(ha i).ne', (hx i).ne']
    ring
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hprod : ∏ i, e i < (1 / (2 * d)) ^ d :=
    (fin_prod_le_avg_pow hd e fun i => (he i).le).trans_lt <| pow_lt_pow_left₀
      (by rw [← div_div]; exact div_lt_div_of_pos_right (by linarith) hd0)
      (div_nonneg (Finset.sum_nonneg fun i _ => (he i).le) hd0.le) hd
  rw [one_div, inv_pow] at hprod
  rw [hfs, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, Finset.prod_inv_distrib]
  exact (lt_inv_comm₀ (pow_pos (by linarith) d) (Finset.prod_pos fun i _ => he i)).2 hprod

end RealRooted
