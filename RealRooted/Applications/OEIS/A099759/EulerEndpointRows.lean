module

public import RealRooted.Applications.OEIS.A099759.EulerSeeds
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

import RealRooted.Applications.OEIS.A099759.EulerRows

/-!
# Degree and reciprocity of the A099759 endpoint deformation

Changing both endpoints to the same positive weight preserves the degree and
reflection symmetry. These algebraic facts are separate from root restoration.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The constant coefficient of an endpoint-deformed row. -/
theorem endpointRow_eval_zero (n : ℕ) (c : ℝ) : (endpointRow n c).eval 0 = c := by
  cases n with
  | zero => simp [endpointRow]
  | succ n => simp [endpointRow]

/-- A positive endpoint weight preserves the degree. -/
theorem endpointRow_degree {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 < c) :
    (endpointRow n c).natDegree = n := by
  rw [endpointRow_eq hn]
  have hle : (row n + C (c - 1) * (1 + X ^ n)).natDegree ≤ n := by
    apply natDegree_add_le_of_degree_le
    · exact (row_degree_monic n).1.le
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_add_le_of_degree_le
      · simp
      · simp
  apply natDegree_eq_of_le_of_coeff_ne_zero hle
  simp only [coeff_add, row_coeff_top, coeff_C_mul, coeff_one, ite_eq_right hn,
    coeff_X_pow_self, zero_add]
  linarith

/-- The endpoint deformation retains reflection symmetry. -/
theorem endpointRow_reverse {n : ℕ} (hn : n ≠ 0) {c : ℝ} (hc : 0 < c) :
    (endpointRow n c).reverse = endpointRow n c := by
  have hd := endpointRow_degree hn hc
  have href : (row n).reflect n = row n := by
    simpa only [reverse, (row_degree_monic n).1] using row_reverse n
  rw [reverse, hd, endpointRow_eq hn, reflect_add, href, reflect_C_mul]
  congr 1
  rw [reflect_add, reflect_one, reflect_monomial, revAt_le le_rfl]
  simp only [Nat.sub_self, pow_zero]
  ring

end RealRooted.Applications.OEIS.A099759
