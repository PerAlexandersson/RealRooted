module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The A339000 rows and their square-root numerator

This file holds the parameter-free algebraic data shared by the A339000 row family and its
parameter family `RealRooted.CubicFamily`: the square-root numerator `sqrtRow` with its
recurrence and degree bound, the canonical rows `polynomial`, the recurrence interface
`eq_polynomial_of_recurrence`, and the fractional substitution `point`.

The recurrence identification is adapted from `ProofsOeis/A339000.lean`,
commit 9686881, and the unpublished short-proof report for A339000.
See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial

namespace RealRooted.A339000

/-- The auxiliary row family of the A339000 Chebyshev-average argument, defined by its
three-term recurrence. -/
noncomputable def sqrtRow : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -(1 + X)
  | m + 2 =>
      C (1 / ((m : ℝ) + 2)) *
        ((1 + X) * C (2 * (m : ℝ) + 1) * sqrtRow (m + 1) -
          (1 - X) ^ 2 * C ((m : ℝ) - 1) * sqrtRow m)

/-- The square-root numerator recurrence with its denominator cleared. -/
theorem sqrtRow_rec (m : ℕ) :
    C ((m : ℝ) + 2) * sqrtRow (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * sqrtRow (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * sqrtRow m := by
  rw [sqrtRow, ← mul_assoc, ← C_mul]
  have hm : ((m : ℝ) + 2) * (1 / ((m : ℝ) + 2)) = 1 := by
    have : ((m : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  rw [hm, C_1, one_mul]

/-- The second square-root numerator. -/
theorem sqrtRow_two : sqrtRow 2 = -(2 * X) := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, sqrtRow, sqrtRow, sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_zero]
  norm_num
  ring

/-- The third square-root numerator. -/
theorem sqrtRow_three : sqrtRow 3 = -(2 * X) - 2 * X ^ 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, sqrtRow, sqrtRow_two, sqrtRow]
  apply Polynomial.funext
  intro s
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_neg,
    eval_ofNat, Nat.cast_one]
  norm_num
  ring

/-- The square-root numerator has degree at most its row index. -/
theorem sqrtRow_natDegree_le (n : ℕ) : (sqrtRow n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sqrtRow]
  | one => simp only [sqrtRow]; compute_degree
  | more n ih ih1 =>
    rw [sqrtRow]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact (natDegree_mul_le_of_le (by compute_degree) ih1).trans_eq (by lia)
    · exact (natDegree_mul_le_of_le (by compute_degree) ih).trans_eq (by lia)

/-- The A339000 rows, defined by their square-root numerator and quadratic denominator. -/
noncomputable def polynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 2 * X
  | n + 2 => (2 + 3 * X) * polynomial (n + 1) -
      (1 - X) ^ 2 * polynomial n + sqrtRow (n + 2)

/-- A native row sequence with the same numerator and denominator recurrences
is the canonical A339000 family. This interface retains only algebraic obligations. -/
theorem eq_polynomial_of_recurrence {P Q : ℕ → ℝ[X]}
    (hP0 : P 0 = 1) (hP1 : P 1 = 1 + 2 * X)
    (hQ0 : Q 0 = 1) (hQ1 : Q 1 = -(1 + X))
    (hQ : ∀ m : ℕ, C ((m : ℝ) + 2) * Q (m + 2) =
      (1 + X) * C (2 * (m : ℝ) + 1) * Q (m + 1) -
        (1 - X) ^ 2 * C ((m : ℝ) - 1) * Q m)
    (hP : ∀ m : ℕ, P (m + 2) =
      (2 + 3 * X) * P (m + 1) - (1 - X) ^ 2 * P m + Q (m + 2)) :
    ∀ n, P n = polynomial n := by
  have hQeq (n : ℕ) : Q n = sqrtRow n := by
    refine Nat.twoStepInduction hQ0 hQ1 (fun n ih ih1 => ?_) n
    refine mul_left_cancel₀ (C_ne_zero.mpr (by positivity : ((n : ℝ) + 2) ≠ 0)) ?_
    rw [hQ, sqrtRow_rec, ih, ih1]
  intro n
  refine Nat.twoStepInduction hP0 hP1 (fun n ih ih1 => ?_) n
  rw [hP, polynomial, ih, ih1, hQeq]

/-- The evaluation point attached to the angle `w`. -/
noncomputable def point (w : ℝ) : ℝ := -(4 * Real.sin w ^ 2) / (5 - 4 * Real.sin w ^ 2)

end RealRooted.A339000
