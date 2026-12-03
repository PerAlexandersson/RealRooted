module

public import RealRooted.Basic.Coefficients
public import RealRooted.Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# The endpoint-forced Euler rows of A099759

The first-order recurrence and endpoint deflation from the unpublished A099759
short-proof manuscript. This module contains algebraic identities only.
The ordinary rows have constant and leading coefficients one; their interior
rows are reciprocal and satisfy an Euler recurrence with polynomial forcing.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A099759

/-- The A099759 rows in their first-order endpoint-forced Euler form. -/
def row : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 1 + X ^ (n + 1) + C (2 * (n : ℝ)) * X * row n +
      C 2 * X * (1 - X) * (row n).derivative

/-- The interior row after deleting the two endpoints and dividing by `X`. -/
def interiorRow (n : ℕ) : ℝ[X] := (row n - X ^ n).divX

/-- The constant coefficient of every row is one. -/
theorem row_coeff_zero (n : ℕ) : (row n).coeff 0 = 1 := by
  cases n with
  | zero => simp [row]
  | succ n =>
    rw [coeff_zero_eq_eval_zero]
    simp [row]

/-- The coefficient update, including its endpoint contribution. -/
theorem row_coeff_succ (n k : ℕ) :
    (row (n + 1)).coeff (k + 1) =
      (if k = n then 1 else 0) + 2 * ((n : ℝ) - k) * (row n).coeff k +
        2 * ((k : ℝ) + 1) * (row n).coeff (k + 1) := by
  have hform : row (n + 1) = 1 + X ^ (n + 1) +
      ((C 2 * X + C (-2) * X ^ 2) * (row n).derivative +
        (C 0 + C (2 * (n : ℝ)) * X) * row n) := by
    rw [row]
    simp only [C_0, zero_add, map_neg, map_ofNat]
    ring
  rw [hform, coeff_add, coeff_add,
    coeff_quadratic_derivative_add_linear_mul_succ]
  simp only [coeff_one, Nat.succ_ne_zero, ite_false, zero_add, coeff_X_pow,
    Nat.add_right_cancel_iff]
  ring

/-- Exact degree and leading coefficient of every A099759 row. -/
theorem row_degree_monic (n : ℕ) : (row n).natDegree = n ∧ (row n).Monic := by
  induction n with
  | zero => exact ⟨natDegree_one, monic_one⟩
  | succ n ih =>
    have htop : (row (n + 1)).coeff (n + 1) = 1 := by
      have hz : (row n).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
      rw [row_coeff_succ, ite_eq_left rfl, sub_self, hz]
      ring
    have hle : (row (n + 1)).natDegree ≤ n + 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : k ≠ 0)
      rw [row_coeff_succ, ite_eq_right (by lia),
        coeff_eq_zero_of_natDegree_lt (by lia),
        coeff_eq_zero_of_natDegree_lt (by lia)]
      ring
    have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; norm_num)
    exact ⟨hd, by rw [Monic.def, leadingCoeff, hd, htop]⟩

/-- The leading endpoint coefficient of each row is one. -/
theorem row_coeff_top (n : ℕ) : (row n).coeff n = 1 := by
  have h := (row_degree_monic n).2.leadingCoeff
  change (row n).coeff (row n).natDegree = 1 at h
  rwa [(row_degree_monic n).1] at h

/-- Nonnegative coefficients of the A099759 rows. -/
theorem row_hasNonnegCoeffs (n : ℕ) : HasNonnegCoeffs (row n) := by
  induction n with
  | zero => exact hasNonnegCoeffs_one
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [row_coeff_zero]; positivity
    | succ k =>
      rw [row_coeff_succ]
      by_cases hk : k ≤ n
      · have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
        exact add_nonneg
          (add_nonneg (by split_ifs <;> positivity)
            (mul_nonneg (by linarith) (ih k)))
          (mul_nonneg (by positivity) (ih (k + 1)))
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [(row_degree_monic n).1]; lia),
          coeff_eq_zero_of_natDegree_lt (by rw [(row_degree_monic n).1]; lia),
          ite_eq_right (by lia)]
        norm_num

/-- Reflection symmetry of the row coefficients. -/
theorem row_coeff_symm (n k : ℕ) (hk : k ≤ n) :
    (row n).coeff k = (row n).coeff (n - k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by lia
    subst k
    rfl
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst k
      rw [row_coeff_zero, Nat.sub_zero, row_coeff_top]
    by_cases hktop : k = n + 1
    · subst k
      rw [Nat.sub_self, row_coeff_zero, row_coeff_top]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hj : j < n := by lia
    rw [row_coeff_succ, ite_eq_right (by lia)]
    have hsub : n + 1 - (j + 1) = (n - j - 1) + 1 := by lia
    rw [hsub, row_coeff_succ, ite_eq_right (by lia), ih j (by lia), ih (j + 1) (by lia)]
    have hcast : ((n - j - 1 : ℕ) : ℝ) = (n : ℝ) - j - 1 := by
      rw [Nat.cast_sub (by lia), Nat.cast_sub (by lia), Nat.cast_one]
    rw [show n - (j + 1) = n - j - 1 by lia,
      show n - j - 1 + 1 = n - j by lia, hcast]
    ring

/-- Every A099759 row is reciprocal. -/
theorem row_reverse (n : ℕ) : (row n).reverse = row n := by
  ext k
  rw [coeff_reverse, (row_degree_monic n).1]
  by_cases hk : k ≤ n
  · rw [revAt_le hk]
    exact (row_coeff_symm n k hk).symm
  · rw [revAt_eq_self_of_lt (by lia)]

/-- The defining factorization of the interior row, at positive rank. -/
theorem row_eq_endpoints_add_X_mul {n : ℕ} (hn : n ≠ 0) :
    row n = 1 + X ^ n + X * interiorRow n := by
  have h := X_mul_divX_add (row n - X ^ n)
  have h0 : (row n - X ^ n).coeff 0 = 1 := by
    rw [coeff_sub, row_coeff_zero, coeff_X_pow, ite_eq_right (Ne.symm hn), sub_zero]
  rw [h0, C_1] at h
  dsimp only [interiorRow]
  linear_combination -h

/-- The deflated polynomial recurrence, including the first positive-rank transition. -/
theorem interiorRow_succ {n : ℕ} (hn : n ≠ 0) :
    interiorRow (n + 1) =
      (C 2 + C (2 * ((n : ℝ) - 1)) * X) * interiorRow n +
        C 2 * X * (1 - X) * (interiorRow n).derivative +
          C (2 * (n : ℝ)) * (1 + X ^ (n - 1)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
  have hnew := row_eq_endpoints_add_X_mul (n := n + 1) (by lia)
  rw [row, row_eq_endpoints_add_X_mul hn] at hnew
  have hpow : n - 1 + 1 = n := by lia
  simp only [derivative_add, derivative_one, derivative_mul, derivative_X,
    derivative_pow, zero_add, one_mul] at hnew
  rw [show X ^ (n + 1) = X ^ n * X from pow_succ _ _,
    show X ^ n = X ^ (n - 1) * X by rw [← pow_succ, hpow]] at hnew
  simp only [map_sub, map_mul, map_one, map_ofNat] at hnew ⊢
  linear_combination -hnew

/-- Interior coefficients are the corresponding non-endpoint row coefficients. -/
theorem interiorRow_coeff (n k : ℕ) :
    (interiorRow n).coeff k = (row n).coeff (k + 1) - if k + 1 = n then 1 else 0 := by
  simp only [interiorRow, coeff_divX, coeff_sub, coeff_X_pow]

/-- The interior rows have nonnegative coefficients. -/
theorem interiorRow_hasNonnegCoeffs (n : ℕ) : HasNonnegCoeffs (interiorRow n) := by
  intro k
  rw [interiorRow_coeff]
  split_ifs with hk
  · rw [hk, row_coeff_top, sub_self]
  · simpa only [sub_zero] using row_hasNonnegCoeffs n (k + 1)

/-- The first interior seed. -/
theorem interiorRow_two : interiorRow 2 = C 4 := by
  have he := interiorRow_succ (n := 1) (by decide)
  have hr1 : row 1 = 1 + X := by simp [row]
  have h1 : interiorRow 1 = 0 := by
    rw [interiorRow, hr1, pow_one, add_sub_cancel_right, divX_one]
  rw [h1] at he
  norm_num [map_ofNat] at he ⊢
  exact he

end RealRooted.Applications.OEIS.A099759
