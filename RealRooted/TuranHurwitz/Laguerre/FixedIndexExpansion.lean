module

public import RealRooted.TuranHurwitz.Laguerre.ApproximantCoefficients
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A fixed-index expansion of the recurrence family

This finite expansion is the limit of the binomial approximants. We derive
it from the checked Laguerre normalization rather than a new recurrence.
-/

public section

open Polynomial

namespace RealRooted.TuranHurwitz

/-- The recurrence row has an explicit finite expansion in powers of the shifted variable. -/
theorem laguerreFamily_eq_sum {c : LaguerreParameters} (hc : c.Admissible) (j : ℕ) :
    laguerreFamily c j = C (rising (c.a₂ / c.a₁) j / rising (1 / c.sigma) j) *
      ∑ r ∈ Finset.range (j + 1),
        C ((j.choose r : ℝ) * (c.a₁ / c.sigma) ^ (j - r) *
          (c.b₂ / c.sigma) ^ r / rising (c.a₂ / c.a₁) r) * laguerreShift c ^ r := by
  have h := congrArg (fun p : ℝ[X] =>
      C (laguerreScale c j * rising (c.a₂ / c.a₁) j) * p.comp (laguerreVariable c))
    (normalized_generalizedLaguerre_eq_sum hc.ratio_pos j)
  simp only [mul_comp, C_comp, sum_comp, pow_comp, X_comp] at h
  rw [← mul_assoc, ← map_mul, mul_inv_cancel_right₀ (rising_pos hc.ratio_pos j).ne',
    ← laguerreFamily_eq_generalizedLaguerre hc] at h
  rw [h]
  simp only [Finset.mul_sum, laguerreVariable, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  congr 2
  simp only [laguerreScale, Nat.add_sub_cancel_left]
  have h1 : (c.a₁ / c.sigma) ^ r * (c.b₂ / c.a₁) ^ r = (c.b₂ / c.sigma) ^ r := by
    rw [← mul_pow]
    congr 1
    field_simp [hc.a₁_pos.ne', hc.sigma_pos.ne']
  rw [pow_add, ← h1]
  ring

/-- Factorial normalization rewrites the same expansion as a finite Cauchy limit. -/
theorem laguerreFamily_eq_factorial_sum {c : LaguerreParameters} (hc : c.Admissible) (j : ℕ) :
    laguerreFamily c j =
      C (rising (c.a₂ / c.a₁) j / rising (1 / c.sigma) j * (j.factorial : ℝ)) *
        ∑ r ∈ Finset.range (j + 1),
          C ((1 / ((j - r).factorial : ℝ)) * (c.a₁ / c.sigma) ^ (j - r) *
            (1 / (r.factorial : ℝ) / rising (c.a₂ / c.a₁) r) *
              (c.b₂ / c.sigma) ^ r) * laguerreShift c ^ r := by
  rw [laguerreFamily_eq_sum hc]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [Nat.cast_choose ℝ hrj]
  congr 2
  ring

end RealRooted.TuranHurwitz
