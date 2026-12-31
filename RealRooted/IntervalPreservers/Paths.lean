module

public import RealRooted.IntervalPreservers.Endpoint
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Tested paths between endpoint inputs

We prove the binomial path identity `e:path` from the interval-preserver manuscript.
The operator may have a kernel, and no output degree bound is assumed here.
-/

open Polynomial Finset

namespace RealRooted.IntervalPreservers

noncomputable section

public section

variable {K : Type*} [Field K]

/-- The tested input has the endpoint expansion in `e:path`. -/
theorem test_expansion (i j m : ℕ) (t : K) :
    X ^ i * (X - 1) ^ j * (X - C t) ^ m =
      ∑ h ∈ Finset.range (m + 1),
        ((m.choose h : K) * (1 - t) ^ (m - h) * t ^ h) •
          (endpoint (i + j + m) (j + h) : K[X]) := by
  rw [show (X - C t : K[X]) = C t * (X - 1) + C (1 - t) * X by simp [mul_sub, sub_mul], add_pow,
    mul_sum]
  refine sum_congr rfl fun h hh => ?_
  simp only [endpoint, show i + j + m - (j + h) = i + (m - h) by grind, smul_eq_C_mul,
    map_mul, map_pow, map_natCast, map_sub, map_one, mul_pow]
  ring

/-- Applying a linear map gives the tested column path `e:path`. -/
theorem map_test_expansion {V : Type*} [AddCommGroup V] [Module K V]
    (T : K[X] →ₗ[K] V) (i j m : ℕ) (t : K) :
    T (X ^ i * (X - 1) ^ j * (X - C t) ^ m) =
      ∑ h ∈ Finset.range (m + 1),
        ((m.choose h : K) * (1 - t) ^ (m - h) * t ^ h) •
          T (endpoint (i + j + m) (j + h)) := by
  rw [test_expansion]
  simp only [map_sum, map_smul]

end

end

end RealRooted.IntervalPreservers
