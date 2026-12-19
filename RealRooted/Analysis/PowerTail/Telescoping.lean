module

import RealRooted.Analysis.PowerTail.Bernoulli
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Finite telescoping bounds for reciprocal-power tails

This layer turns the positive-spacing one-step inequality into a bound for a
finite reciprocal-power tail.
-/

public section

namespace RealRooted.Analysis.PowerTail

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A finite reciprocal-power tail is bounded by its telescoping first term. -/
theorem sum_le_w (v w : K) (hv : 0 < v) (hw : 0 < w) (r N : ℕ) :
    ∑ k ∈ range N, (v / (v + w * ((k : K) + 1))) ^ (r + 2)
      ≤ v / (w * ((r : K) + 1)) := by
  set f : ℕ → K := fun k => 1 / (v + w * (k : K)) ^ (r + 1) with hf
  have hc : (0 : K) < v ^ (r + 2) / (w * ((r : K) + 1)) := by positivity
  have hfN : 0 < f N := by positivity
  calc _ ≤ ∑ k ∈ range N, v ^ (r + 2) / (w * ((r : K) + 1)) * (f k - f (k + 1)) :=
        sum_le_sum fun k _ => by
          have h := step_ineq_w (A := v + w * (k : K)) (by positivity) hw r
          rw [show v + w * (k : K) + w = v + w * ((k : K) + 1) by ring] at h
          calc _ = v ^ (r + 2) / (w * ((r : K) + 1)) *
                  (w * ((r : K) + 1) / (v + w * ((k : K) + 1)) ^ (r + 2)) := by
                rw [div_pow]; field_simp
            _ ≤ _ := by simpa only [hf, Nat.cast_add, Nat.cast_one] using
                mul_le_mul_of_nonneg_left h hc.le
    _ = v ^ (r + 2) / (w * ((r : K) + 1)) * (f 0 - f N) := by
        rw [← mul_sum, sum_range_sub']
    _ ≤ v ^ (r + 2) / (w * ((r : K) + 1)) * f 0 :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = _ := by simp only [hf, Nat.cast_zero, mul_zero, add_zero, pow_succ]; field_simp

end RealRooted.Analysis.PowerTail
