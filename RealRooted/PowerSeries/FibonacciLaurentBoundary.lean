/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.FibonacciLaurentRows
public import RealRooted.NarayanaTransformation.Coefficients
import Mathlib.Tactic

/-!
# The zero horizontal-weight boundary

The boundary in Theorem 1 of the unpublished, refereed short proof of A114690
has zero odd time coefficients and Narayana even time coefficients. We identify
it with the existing Narayana polynomial, rather than introduce another family.
-/

public section

namespace RealRooted.FibonacciLaurent

open _root_.Polynomial

/-- At horizontal weight zero, every odd time coefficient vanishes. -/
theorem row_zero_even (m : ℕ) : row 0 (2 * m) = 0 := by
  ext k
  rw [coeff_row, coeff_zero, rowCoefficient]
  have hs : ∑ j ∈ Finset.range ((2 * m + 1) / 2 + 1),
      ((2 * m + 1 - j).choose j : ℝ) * (0 : ℝ) ^ (2 * m + 1 - 2 * j) *
        (j.choose k : ℝ) * ((2 * m - j).choose k : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; lia
    rw [zero_pow (by lia : 2 * m + 1 - 2 * j ≠ 0), mul_zero, zero_mul, zero_mul]
  rw [hs, zero_div]

/-- The nonzero boundary coefficients are the Narayana binomial coefficients. -/
theorem coeff_row_zero_odd (m k : ℕ) :
    (row 0 (2 * m + 1)).coeff k =
      ((m + 1).choose k : ℝ) * (m.choose k : ℝ) / (k + 1 : ℝ) := by
  rw [coeff_row, rowCoefficient]
  have he : (2 * m + 1 + 1) / 2 + 1 = m + 2 := by lia
  rw [he, Finset.sum_eq_single (m + 1)]
  · rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by lia,
      show 2 * m + 1 + 1 - 2 * (m + 1) = 0 by lia,
      show 2 * m + 1 - (m + 1) = m by lia,
      pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
  · intro j hj hjm
    have hjle : j ≤ m := by have := Finset.mem_range.mp hj; lia
    rw [zero_pow (by lia : 2 * m + 1 + 1 - 2 * j ≠ 0), mul_zero, zero_mul, zero_mul]
  · simp

/-- At horizontal weight zero, even time coefficients are the existing Narayana rows. -/
theorem row_zero_odd_eq_narayanaPolynomial (m : ℕ) :
    row 0 (2 * m + 1) = narayanaPolynomial 1 m := by
  ext k
  rw [coeff_row_zero_odd]
  by_cases hk : k ≤ m
  · rw [coeff_narayanaPolynomial_of_le hk, narayanaTransformCoeff]
    rw [Nat.add_comm 1 k, Nat.choose_succ_self_right]
    push_cast
    ring
  · rw [coeff_narayanaPolynomial_of_lt (by lia : m < k),
      Nat.choose_eq_zero_of_lt (by lia : m < k), Nat.cast_zero, mul_zero, zero_div]

end RealRooted.FibonacciLaurent
