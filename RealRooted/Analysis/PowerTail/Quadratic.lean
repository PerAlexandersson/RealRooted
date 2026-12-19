module

import RealRooted.Analysis.PowerTail.Telescoping
import RealRooted.Analysis.PowerTail.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Quadratic-denominator reciprocal-power tails

Applications of the positive-spacing telescoping bound to the denominators
`(k + 1) (k + 2)` that occur after pairing symmetric terms.
-/

public section

namespace RealRooted.Analysis.PowerTail

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The Bernoulli step with spacing two. -/
theorem binom_step {A : K} (hA : 0 < A) (r : ℕ) :
    A ^ (r + 1) + 2 * ((r : K) + 1) * A ^ r ≤ (A + 2) ^ (r + 1) := by
  simpa using binom_step_w (A := A) (w := 2) hA (by norm_num) r

/-- The reciprocal-power step with spacing two. -/
theorem step_ineq {A : K} (hA : 0 < A) (r : ℕ) :
    2 * ((r : K) + 1) / (A + 2) ^ (r + 2)
      ≤ 1 / A ^ (r + 1) - 1 / (A + 2) ^ (r + 1) := by
  simpa using step_ineq_w (A := A) (w := 2) hA (by norm_num) r

/-- The finite reciprocal-power tail with spacing two. -/
theorem sum_le (u : K) (hu : 0 < u) (r N : ℕ) :
    ∑ k ∈ range N, (u / (u + 2 * ((k : K) + 1))) ^ (r + 2)
      ≤ u / (2 * ((r : K) + 1)) := by
  simpa using sum_le_w u 2 hu (by norm_num) r N

/-- The quadratic denominator is bounded by the spacing-two denominator. -/
theorem sum_sq_le (u : K) (hu : 0 < u) (r N : ℕ) :
    ∑ k ∈ range N, (u / (u + ((k : K) + 1) * ((k : K) + 2))) ^ (r + 2)
      ≤ u / (2 * ((r : K) + 1)) := by
  refine le_trans (Finset.sum_le_sum (fun k _ => ?_)) (sum_le u hu r N)
  have hk : (0 : K) ≤ (k : K) := Nat.cast_nonneg k
  have h1 : (0 : K) < u + 2 * ((k : K) + 1) := by linarith
  have h2 : u + 2 * ((k : K) + 1)
      ≤ u + ((k : K) + 1) * ((k : K) + 2) := by
    nlinarith
  have hdiv : u / (u + ((k : K) + 1) * ((k : K) + 2))
      ≤ u / (u + 2 * ((k : K) + 1)) :=
    div_le_div_of_nonneg_left hu.le h1 h2
  have hnn : (0 : K) ≤ u / (u + ((k : K) + 1) * ((k : K) + 2)) := by
    have : (0 : K) < u + ((k : K) + 1) * ((k : K) + 2) := by linarith
    positivity
  exact pow_le_pow_left₀ hnn hdiv _

/-- The quadratic reciprocal-power tail is strictly below one in its band. -/
theorem sum_sq_lt_one (u : K) (hu : 0 < u) (r N : ℕ)
    (hlt : u < 2 * ((r : K) + 1)) :
    ∑ k ∈ range N, (u / (u + ((k : K) + 1) * ((k : K) + 2))) ^ (r + 2) < 1 := by
  refine lt_of_le_of_lt (sum_sq_le u hu r N) ?_
  rwa [div_lt_one (by positivity)]

/-- A geometric bound for the quadratic reciprocal-power tail. -/
theorem sum_sq_sharp (u : K) (hu : 0 < u) (r N : ℕ)
    (hcond : u + 2 ≤ 4 * ((r : K) + 1)) :
    ∑ k ∈ range N, (u / (u + ((k : K) + 1) * ((k : K) + 2))) ^ (r + 2)
      ≤ 2 * (u / (u + 2)) ^ (r + 2) := by
  have hvpos : (0 : K) < u + 2 := by linarith
  have hterm : ∀ k ∈ range N,
      (u / (u + ((k : K) + 1) * ((k : K) + 2))) ^ (r + 2)
        ≤ (u / (u + 2)) ^ (r + 2)
            * ((u + 2) / ((u + 2) + 4 * (k : K))) ^ (r + 2) := by
    intro k _
    have hk : (k : K) ≤ (k : K) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have hd : (u + 2) + 4 * (k : K) ≤ u + ((k : K) + 1) * ((k : K) + 2) := by nlinarith
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc _ ≤ u / ((u + 2) + 4 * (k : K)) :=
          div_le_div_of_nonneg_left hu.le (by positivity) hd
      _ = _ := by field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ k ∈ range N,
      ((u + 2) / ((u + 2) + 4 * (k : K))) ^ (r + 2) ≤ 2 := by
    cases N with
    | zero => simp
    | succ M =>
        rw [Finset.sum_range_succ']
        have h := sum_le_w (u + 2) 4 hvpos (by norm_num) r M
        have hle1 : (u + 2) / (4 * ((r : K) + 1)) ≤ 1 := by rwa [div_le_one (by positivity)]
        simp only [Nat.cast_zero, mul_zero, add_zero, div_self hvpos.ne', one_pow]
        push_cast
        linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hgeo (by positivity)

end RealRooted.Analysis.PowerTail
