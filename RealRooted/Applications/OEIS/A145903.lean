module

public import RealRooted.NarayanaTransformation.ModifiedStep
import Mathlib.Tactic
import RealRooted.NarayanaTransformation.Recurrences.Identities
import RealRooted.NarayanaTransformation.Rectangular.Preservation
import RealRooted.Recurrence.RowModel
import RealRooted.Recurrence.Uniqueness

/-!
# Type D Narayana polynomials (OEIS A145903)

Row `n ≥ 2` of A145903 is the `h`-polynomial of the type D associahedron of rank `n`, with
coefficients `n.choose k ^ 2 - n / (n - 1) * (n - 1).choose (k - 1) * (n - 1).choose k`.  With the
type B Narayana polynomials `B n = ∑ k, n.choose k ^ 2 * X ^ k` it equals

`(3 * n - 2) / (2 * n) * (1 + X) * B (n - 1) - (n - 2) / (2 * n) * (1 - X) ^ 2 * B (n - 2)`,

a modified step of the type B recurrence, so it has only real roots and is interlaced by
`B (n - 1)`.  The transfer theorem covers every sequence with the recurrence of A145903.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A145903

/-- The `h`-polynomials of the type D associahedra, with the rows `1` and `1 + X` in ranks `0` and
`1`.  Row `n + 2` is a step of the type B Narayana recurrence with other constants. -/
def typeDNarayanaPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 =>
      C ((3 * (n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) * ((1 + X) * narayanaPolynomial 0 (n + 1)) -
      C ((n : ℝ) / (2 * ((n : ℝ) + 2))) * ((1 - X) ^ 2 * narayanaPolynomial 0 n)

/-- The type B row of rank `n + 1` is in proper position with the type D row of rank `n + 2`. -/
theorem strictInterl_typeDNarayanaPolynomial (n : ℕ) :
    StrictInterl (narayanaPolynomial 0 (n + 1)) (typeDNarayanaPolynomial (n + 2)) := by
  apply strictInterl_modified_narayanaPolynomial_step
  · positivity
  · gcongr
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- Every type D Narayana polynomial has only real roots. -/
theorem typeDNarayanaPolynomial_splits (n : ℕ) : (typeDNarayanaPolynomial n).Splits := by
  rcases n with _ | _ | n
  · exact Splits.one
  · exact Splits.of_natDegree_le_one (by rw [typeDNarayanaPolynomial]; compute_degree)
  · exact (strictInterl_typeDNarayanaPolynomial n).2.1.2

/-! ## Coefficients -/

private lemma choose_succ_eq (m j : ℕ) :
    (m.choose (j + 1) : ℝ) = ((m : ℝ) - j) / (j + 1) * m.choose j := by
  have h : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
    rw [Nat.choose_succ_right_eq]
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  rcases le_or_gt j m with hm | hm
  · push_cast [Nat.cast_sub hm] at h
    field_simp
    linarith
  · simp [Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt (by lia : m < j + 1)]

private lemma coeff_zero_param (n k : ℕ) :
    (narayanaPolynomial 0 n).coeff k = (n.choose k : ℝ) ^ 2 := by
  rcases le_or_gt k n with h | h
  · rw [coeff_narayanaPolynomial_of_le h]
    simp [narayanaTransformCoeff, sq]
  · rw [coeff_narayanaPolynomial_of_lt h, Nat.choose_eq_zero_of_lt h]
    simp

/-- The type D Narayana numbers:
`(n.choose k) ^ 2 - n / (n - 1) * (n - 1).choose (k - 1) * (n - 1).choose k` in rank `n ≥ 2`. -/
theorem coeff_typeDNarayanaPolynomial (n k : ℕ) :
    (typeDNarayanaPolynomial (n + 2)).coeff (k + 1) =
      ((n + 2).choose (k + 1) : ℝ) ^ 2 -
        ((n : ℝ) + 2) / ((n : ℝ) + 1) * ((n + 1).choose k * (n + 1).choose (k + 1)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hexp : typeDNarayanaPolynomial (n + 2) =
      C ((3 * (n : ℝ) + 4) / (2 * ((n : ℝ) + 2))) *
        (narayanaPolynomial 0 (n + 1) + X * narayanaPolynomial 0 (n + 1)) -
      C ((n : ℝ) / (2 * ((n : ℝ) + 2))) * (narayanaPolynomial 0 n -
        C 2 * (X * narayanaPolynomial 0 n) + X * (X * narayanaPolynomial 0 n)) := by
    rw [typeDNarayanaPolynomial, C_ofNat]
    ring
  rw [hexp]
  rcases k with _ | k
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, coeff_zero_param,
      Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right]
    push_cast
    field_simp
    ring
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_zero_param,
      Nat.choose_succ_succ' (n + 1), Nat.choose_succ_succ' n, Nat.cast_add,
      choose_succ_eq n (k + 1), choose_succ_eq n k]
    push_cast
    field_simp
    ring

/-! ## A145903 -/

/-- The recurrence operator of A145903. -/
@[expose] def nextRowA145903 (n : ℕ) (p q r s : ℝ[X]) : ℝ[X] :=
  C ((2 + 17 * (n : ℝ) + 5 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * p
    + C ((2 + 17 * (n : ℝ) + 5 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X * p
    + C ((2 + (n : ℝ) - (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * q
    + C ((32 + 44 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X * q
    + C ((2 + (n : ℝ) - (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2 * q
    - C ((5 * (n : ℝ) + (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * r
    + C ((3 * (n : ℝ) - 3 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X * r
    + C ((3 * (n : ℝ) - 3 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2 * r
    - C ((5 * (n : ℝ) + (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 3 * r
    - C ((2 - 2 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X * s
    + C ((4 - 4 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2 * s
    - C ((2 - 2 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 3 * s

private lemma eval_narayanaPolynomial_add_two (n : ℕ) (x : ℝ) :
    (narayanaPolynomial 0 (n + 2)).eval x =
      ((2 * (n : ℝ) + 3) * ((1 + x) * (narayanaPolynomial 0 (n + 1)).eval x) -
        ((n : ℝ) + 1) * ((1 - x) ^ 2 * (narayanaPolynomial 0 n).eval x)) / ((n : ℝ) + 2) := by
  have h := congrArg (eval x) (narayanaPolynomial_pure_rec 0 n)
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_one, eval_X, Nat.cast_zero,
    mul_zero, add_zero] at h
  rw [eq_div_iff (by positivity)]
  linarith

private lemma eval_typeDNarayanaPolynomial_add_two (n : ℕ) (x : ℝ) :
    (typeDNarayanaPolynomial (n + 2)).eval x =
      ((3 * (n : ℝ) + 4) * ((1 + x) * (narayanaPolynomial 0 (n + 1)).eval x) -
        (n : ℝ) * ((1 - x) ^ 2 * (narayanaPolynomial 0 n).eval x)) / (2 * ((n : ℝ) + 2)) := by
  rw [typeDNarayanaPolynomial]
  simp only [eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_one, eval_X]
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private lemma eval_rows (x : ℝ) :
    (typeDNarayanaPolynomial 2).eval x = 1 + 2 * x + x ^ 2 ∧
      (typeDNarayanaPolynomial 3).eval x = 1 + 6 * x + 6 * x ^ 2 + x ^ 3 ∧
      (typeDNarayanaPolynomial 4).eval x = 1 + 12 * x + 24 * x ^ 2 + 12 * x ^ 3 + x ^ 4 ∧
      (typeDNarayanaPolynomial 5).eval x =
        1 + 20 * x + 70 * x ^ 2 + 70 * x ^ 3 + 20 * x ^ 4 + x ^ 5 := by
  have b0 : (narayanaPolynomial 0 0).eval x = 1 := by simp
  have b1 : (narayanaPolynomial 0 1).eval x = 1 + x := by
    simp [narayanaPolynomial_one, add_comm]
  have b2 := eval_narayanaPolynomial_add_two 0 x
  have b3 := eval_narayanaPolynomial_add_two 1 x
  have b4 := eval_narayanaPolynomial_add_two 2 x
  have d2 := eval_typeDNarayanaPolynomial_add_two 0 x
  have d3 := eval_typeDNarayanaPolynomial_add_two 1 x
  have d4 := eval_typeDNarayanaPolynomial_add_two 2 x
  have d5 := eval_typeDNarayanaPolynomial_add_two 3 x
  norm_num only [Nat.zero_add, Nat.reduceAdd, b0, b1] at b2 b3 b4 d2 d3 d4 d5
  rw [b2] at b3 d3 b4 d4
  rw [b3] at b4 d4 d5
  rw [b4] at d5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d2]
    ring
  · rw [d3]
    ring
  · rw [d4]
    ring
  · rw [d5]
    ring

private lemma typeDNarayanaPolynomial_step (n : ℕ) :
    typeDNarayanaPolynomial (n + 4) =
      nextRowA145903 n (typeDNarayanaPolynomial (n + 3)) (typeDNarayanaPolynomial (n + 2))
        (typeDNarayanaPolynomial (n + 1)) (typeDNarayanaPolynomial n) := by
  apply Polynomial.funext
  intro x
  simp only [nextRowA145903, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  obtain ⟨h2, h3, h4, h5⟩ := eval_rows x
  have h1 : (typeDNarayanaPolynomial 1).eval x = 1 + x := by simp [typeDNarayanaPolynomial]
  have h0 : (typeDNarayanaPolynomial 0).eval x = 1 := by simp [typeDNarayanaPolynomial]
  rcases n with _ | _ | n
  · norm_num only [Nat.zero_add, Nat.cast_zero, h0, h1, h2, h3, h4]
    ring
  · norm_num only [Nat.zero_add, Nat.reduceAdd, Nat.cast_one, h1, h2, h3, h4, h5]
    ring
  · simp only [eval_typeDNarayanaPolynomial_add_two, eval_narayanaPolynomial_add_two]
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 2 + 2 ≠ 0 := by positivity
    have h5 : (n : ℝ) + 3 + 2 ≠ 0 := by positivity
    have h6 : (n : ℝ) + 4 + 2 ≠ 0 := by positivity
    have hd : 4 + 13 * ((n : ℝ) + 1 + 1) + 3 * ((n : ℝ) + 1 + 1) ^ 2 ≠ 0 := by positivity
    generalize (narayanaPolynomial 0 n).eval x = u
    generalize (narayanaPolynomial 0 (n + 1)).eval x = v
    push_cast
    field_simp
    ring

/-- A sequence with the initial rows and recurrence of A145903 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrenceA145903 {P : ℕ → ℝ[X]} (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (htwo : P 2 = 1 + 2 * X + X ^ 2) (hthree : P 3 = 1 + 6 * X + 6 * X ^ 2 + X ^ 3)
    (hrec : ∀ n : ℕ, P (n + 4) = nextRowA145903 n (P (n + 3)) (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_four_recurrence (Q := typeDNarayanaPolynomial) nextRowA145903
    hzero hone ?_ ?_ hrec typeDNarayanaPolynomial_step n]
  · exact typeDNarayanaPolynomial_splits n
  · rw [htwo]
    exact Polynomial.funext fun x => by simp [(eval_rows x).1]
  · rw [hthree]
    exact Polynomial.funext fun x => by simp [(eval_rows x).2.1]

end RealRooted.Applications.OEIS.A145903
