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
  have hlin : (X - C t : K[X]) = C t * (X - 1) + C (1 - t) * X := by
    rw [C_sub, C_1]
    ring
  rw [hlin, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hm : h ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hh
  have hsub : i + j + m - (j + h) = i + (m - h) := by lia
  simp only [endpoint, hsub, smul_eq_C_mul, map_mul, map_pow, map_natCast, C_sub, C_1,
    mul_pow, pow_add]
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
