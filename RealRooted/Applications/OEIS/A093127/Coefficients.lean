/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A093127.GeneratingFunction
import RealRooted.Applications.OEIS.A093127.Identification
public import RealRooted.JacobiDeformation.Pochhammer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# The guarded factorial coefficient formula for A093127

Subtracting the two Lagrange coefficients gives the formula in issue #2242.
The exceptional row zero and the cancellation on `n = 2k-1` are handled
explicitly. No row-recurrence coefficient casework is needed.
-/

public noncomputable section

namespace RealRooted.A093127

open Polynomial PowerSeries

/-- Every row has constant coefficient one. -/
@[simp] theorem coeff_zero_row (n : ℕ) : (row n).coeff 0 = 1 := by
  by_cases hn : n = 0
  · subst n
    rw [row_zero, Polynomial.coeff_one, ite_eq_left rfl]
  · rw [row_eq_auxiliarySeries hn, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
      sub_zero, coeff_coeff_auxiliarySeries (by lia : n + 2 ≠ 0), ite_eq_left (by lia)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    simpa using (div_self (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0))

/-- The subtraction of two adjacent Narayana coefficients in the support interior. -/
private theorem lagrange_difference_factorial (j r : ℕ) :
    ((j + r + 3).choose (j + 1) : ℝ) * ((j + r + 3).choose (j + 2) : ℝ) / (j + r + 3) -
      ((j + r + 2).choose j : ℝ) * ((j + r + 2).choose (j + 1) : ℝ) / (j + r + 2) =
      (2 * j + r + 4 : ℝ) * ((j + r + 1).factorial : ℝ) * (j + r + 2).factorial /
        ((r.factorial : ℝ) * (r + 2).factorial * (j + 1).factorial * (j + 2).factorial) := by
  rw [Nat.cast_choose ℝ (by lia : j + 1 ≤ j + r + 3),
    Nat.cast_choose ℝ (by lia : j + 2 ≤ j + r + 3),
    Nat.cast_choose ℝ (by lia : j ≤ j + r + 2),
    Nat.cast_choose ℝ (by lia : j + 1 ≤ j + r + 2)]
  rw [show j + r + 3 - (j + 1) = r + 2 by lia,
    show j + r + 3 - (j + 2) = r + 1 by lia,
    show j + r + 2 - j = r + 2 by lia,
    show j + r + 2 - (j + 1) = r + 1 by lia,
    show j + r + 3 = (j + r + 2) + 1 by lia,
    Nat.factorial_succ (j + r + 2),
    show j + r + 2 = (j + r + 1) + 1 by lia,
    Nat.factorial_succ (j + r + 1), Nat.factorial_succ (r + 1),
    Nat.factorial_succ r, Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  have hF (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hr : (r : ℝ) + 1 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hA : (j : ℝ) + r + 1 + 1 ≠ 0 := by positivity
  have hB : (j : ℝ) + r + 1 + 1 + 1 ≠ 0 := by positivity
  field_simp [hF, hj, hj2, hr, hr2, hA, hB]
  ring

/-- The guarded factorial formula for every coefficient of every algebraic row. -/
theorem coeff_row (n k : ℕ) :
    (row n).coeff k = if 2 * k ≤ n then
      (n + 2 : ℝ) * ((n - k).factorial : ℝ) * (n - k + 1).factorial /
        (((n - 2 * k).factorial : ℝ) * (n - 2 * k + 2).factorial *
          k.factorial * (k + 1).factorial)
    else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [coeff_zero_row, ite_eq_left (by lia)]
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · by_cases hn : n = 0
    · subst n
      rw [row_zero, Polynomial.coeff_one, ite_eq_right hk, ite_eq_right (by lia)]
    · rw [coeff_row_eq_lagrange hn hk]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      by_cases hkn : 2 * (j + 1) ≤ n
      · obtain ⟨r, rfl⟩ : ∃ r, n = 2 * (j + 1) + r := ⟨n - 2 * (j + 1), by lia⟩
        rw [ite_eq_left (by lia), coeff_coeff_auxiliarySeries (by lia),
          coeff_coeff_auxiliarySeries (by lia), ite_eq_left (by lia), ite_eq_left (by lia)]
        rw [show 2 * (j + 1) + r + 2 - (j + 1) = j + r + 3 by lia,
          show 2 * (j + 1) + r - j = j + r + 2 by lia,
          show 2 * (j + 1) + r - (j + 1) = j + r + 1 by lia,
          show 2 * (j + 1) + r - 2 * (j + 1) = r by lia]
        push_cast
        convert lagrange_difference_factorial j r using 1
        ring
      · rw [ite_eq_right hkn]
        by_cases hb : n + 1 = 2 * (j + 1)
        · have hn' : n = 2 * j + 1 := by lia
          subst n
          rw [coeff_coeff_auxiliarySeries (by lia), coeff_coeff_auxiliarySeries (by lia),
            ite_eq_left (by lia), ite_eq_left (by lia)]
          rw [show 2 * j + 1 + 2 - (j + 1) = j + 2 by lia,
            show 2 * j + 1 - j = j + 1 by lia,
            Nat.choose_succ_self_right, Nat.choose_self, Nat.choose_succ_self_right,
            Nat.choose_self]
          push_cast
          field_simp
          ring
        · rw [coeff_coeff_auxiliarySeries (by lia), coeff_coeff_auxiliarySeries hn,
            ite_eq_right (by lia), ite_eq_right (by lia), sub_self]

/-- The guarded falling-factorial form used by native A093127 implementations. -/
theorem coeff_row_eq_fallingFactorial (n k : ℕ) :
    (row n).coeff k = if n < 2 * k then 0 else if k = 0 then 1 else
      ((n : ℝ) + 2) / ((k.factorial : ℝ) * (k + 1).factorial) *
        JacobiDeformation.fallingFactorial ((n : ℝ) - k) k *
        JacobiDeformation.fallingFactorial ((n : ℝ) - k + 1) (k - 1) := by
  by_cases hnk : n < 2 * k
  · rw [coeff_row, ite_eq_right (by lia), ite_eq_left hnk]
  · rw [ite_eq_right hnk]
    by_cases hk : k = 0
    · subst k
      rw [ite_eq_left rfl, coeff_zero_row]
    · rw [ite_eq_right hk, coeff_row, ite_eq_left (by lia)]
      have hkn : k ≤ n := by lia
      have hfirst := congrArg (fun a : ℕ ↦ (a : ℝ))
        (Nat.factorial_mul_descFactorial (n := n - k) (k := k) (by lia))
      have hsecond := congrArg (fun a : ℕ ↦ (a : ℝ))
        (Nat.factorial_mul_descFactorial (n := n - k + 1) (k := k - 1) (by lia))
      rw [Nat.cast_mul, show n - k - k = n - 2 * k by lia] at hfirst
      rw [Nat.cast_mul, show n - k + 1 - (k - 1) = n - 2 * k + 2 by lia] at hsecond
      have hfall : JacobiDeformation.fallingFactorial ((n : ℝ) - k) k =
          ((n - k).descFactorial k : ℝ) := by
        rw [← Nat.cast_sub hkn, JacobiDeformation.fallingFactorial_natCast]
      have hfall' : JacobiDeformation.fallingFactorial ((n : ℝ) - k + 1) (k - 1) =
          ((n - k + 1).descFactorial (k - 1) : ℝ) := by
        rw [← Nat.cast_sub hkn, ← Nat.cast_add_one,
          JacobiDeformation.fallingFactorial_natCast]
      rw [hfall, hfall', ← hfirst, ← hsecond]
      field_simp

end RealRooted.A093127
