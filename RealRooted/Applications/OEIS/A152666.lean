module

public import RealRooted.Hadamard.BinomialProduct
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Recurrence.RowModel

/-!
# Permutations by runs of odd entries (OEIS A152666)

With the binomial product polynomials `∑ k, n.choose (k + 1) * m.choose k * X ^ k`, the rows are

* `a! (a + 1)! * X * ∑ k, (a + 1).choose (k + 1) * a.choose k * X ^ k` in rank `2 a + 1`,
* `(a + 1)! ^ 2 * X * ∑ k, (a + 2).choose (k + 1) * a.choose k * X ^ k` in rank `2 a + 2`,

so they have only real roots.  The transfer theorem covers every sequence with the recurrence of
A152666.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A152666

/-- The recurrence operator of A152666. -/
@[expose] def nextRow (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (1 / 2) * p + C (1 / 4 * (n : ℝ) + 1 / 4 * (n : ℝ) ^ 2) * q
    + C (3 / 2 + 9 / 4 * (n : ℝ) + 3 / 4 * (n : ℝ) ^ 2) * X * q
    + (C (3 / 2 + (n : ℝ)) * X - C (3 / 2 + (n : ℝ)) * X ^ 2) * q.derivative

/-- The row of rank `2 a + 1`. -/
def oddPolynomial (a : ℕ) : ℝ[X] :=
  C ((a.factorial : ℝ) * (a + 1).factorial) * (X * binomialProductPolynomial (a + 1) a 1)

/-- The row of rank `2 a + 2`. -/
def evenPolynomial (a : ℕ) : ℝ[X] :=
  C (((a + 1).factorial : ℝ) ^ 2) * (X * binomialProductPolynomial (a + 2) a 1)

/-- The rows of odd rank split. -/
theorem oddPolynomial_splits (a : ℕ) : (oddPolynomial a).Splits :=
  (Splits.C _).mul (Splits.X.mul (binomialProductPolynomial_splits _ _ _))

/-- The rows of even rank split. -/
theorem evenPolynomial_splits (a : ℕ) : (evenPolynomial a).Splits :=
  (Splits.C _).mul (Splits.X.mul (binomialProductPolynomial_splits _ _ _))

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

private lemma coeff_zero_oddPolynomial (a : ℕ) : (oddPolynomial a).coeff 0 = 0 := by
  rw [oddPolynomial, coeff_C_mul, coeff_X_mul_zero, mul_zero]

private lemma coeff_zero_evenPolynomial (a : ℕ) : (evenPolynomial a).coeff 0 = 0 := by
  rw [evenPolynomial, coeff_C_mul, coeff_X_mul_zero, mul_zero]

/-- The coefficients in odd rank. -/
theorem coeff_succ_oddPolynomial (a k : ℕ) :
    (oddPolynomial a).coeff (k + 1) =
      (a.factorial : ℝ) * (a + 1).factorial * ((a + 1).choose (k + 1) * a.choose k) := by
  rw [oddPolynomial, coeff_C_mul, coeff_X_mul, coeff_binomialProductPolynomial]

/-- The coefficients in even rank. -/
theorem coeff_succ_evenPolynomial (a k : ℕ) :
    (evenPolynomial a).coeff (k + 1) =
      ((a + 1).factorial : ℝ) ^ 2 * ((a + 2).choose (k + 1) * a.choose k) := by
  rw [evenPolynomial, coeff_C_mul, coeff_X_mul, coeff_binomialProductPolynomial]

private lemma coeff_zero_nextRow (n : ℕ) {p q : ℝ[X]} (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0) :
    (nextRow n p q).coeff 0 = 0 := by
  simp [nextRow, mul_coeff_zero, hp, hq]

private lemma coeff_succ_nextRow (n k : ℕ) (p q : ℝ[X]) :
    (nextRow n p q).coeff (k + 1) =
      1 / 2 * p.coeff (k + 1) +
        (1 / 4 * (n : ℝ) + 1 / 4 * (n : ℝ) ^ 2 + (3 / 2 + n) * (k + 1)) * q.coeff (k + 1) +
        (3 / 2 + 9 / 4 * (n : ℝ) + 3 / 4 * (n : ℝ) ^ 2 - (3 / 2 + n) * k) * q.coeff k := by
  have h : nextRow n p q = C (1 / 2) * p + C (1 / 4 * (n : ℝ) + 1 / 4 * (n : ℝ) ^ 2) * q
      + C (3 / 2 + 9 / 4 * (n : ℝ) + 3 / 4 * (n : ℝ) ^ 2) * (X * q)
      + C (3 / 2 + (n : ℝ)) * (X * q.derivative)
      - C (3 / 2 + (n : ℝ)) * (X * (X * q.derivative)) := by
    rw [nextRow]
    ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, Polynomial.coeff_X_mul_derivative,
    coeff_derivative]
  ring

private lemma oddPolynomial_succ (a : ℕ) :
    oddPolynomial (a + 1) = nextRow (2 * a + 1) (evenPolynomial a) (oddPolynomial a) := by
  ext k
  rcases k with _ | _ | k
  · rw [coeff_zero_oddPolynomial, coeff_zero_nextRow _ (coeff_zero_evenPolynomial a)
      (coeff_zero_oddPolynomial a)]
  · rw [coeff_succ_nextRow, coeff_succ_oddPolynomial, coeff_succ_oddPolynomial,
      coeff_succ_evenPolynomial, coeff_zero_oddPolynomial]
    simp only [Nat.factorial_succ, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right]
    push_cast
    ring
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [coeff_succ_nextRow]
    simp only [coeff_succ_oddPolynomial, coeff_succ_evenPolynomial, Nat.factorial_succ,
      Nat.choose_succ_succ' (a + 1), Nat.choose_succ_succ' a, Nat.cast_add, Nat.cast_mul,
      choose_succ_eq a (k + 1), choose_succ_eq a k]
    push_cast
    field_simp
    ring

private lemma evenPolynomial_succ (a : ℕ) :
    evenPolynomial (a + 1) =
      nextRow (2 * a + 2) (oddPolynomial (a + 1)) (evenPolynomial a) := by
  ext k
  rcases k with _ | _ | k
  · rw [coeff_zero_evenPolynomial, coeff_zero_nextRow _ (coeff_zero_oddPolynomial _)
      (coeff_zero_evenPolynomial a)]
  · rw [coeff_succ_nextRow, coeff_succ_oddPolynomial, coeff_succ_evenPolynomial,
      coeff_succ_evenPolynomial, coeff_zero_evenPolynomial]
    simp only [Nat.factorial_succ, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right]
    push_cast
    ring
  · rw [coeff_succ_nextRow]
    simp only [coeff_succ_oddPolynomial, coeff_succ_evenPolynomial, Nat.factorial_succ]
    rcases k with _ | k
    · simp only [Nat.zero_add, Nat.choose_succ_succ' _ 1, Nat.choose_one_right,
        Nat.choose_zero_right, Nat.cast_add, Nat.cast_mul, choose_succ_eq a 1]
      push_cast
      ring
    · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      have hk3 : (k : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
      simp only [Nat.choose_succ_succ' (a + 2), Nat.choose_succ_succ' (a + 1),
        Nat.choose_succ_succ' a, Nat.cast_add, Nat.cast_mul, choose_succ_eq a (k + 1 + 1),
        choose_succ_eq a (k + 1), choose_succ_eq a k]
      push_cast
      field_simp
      ring

/-- A sequence with the initial rows and recurrence of A152666 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (hzero : P 0 = 1) (hone : P 1 = X)
    (hrec : ∀ n : ℕ, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  have h1 : P 1 = oddPolynomial 0 := by
    ext k
    rcases k with _ | k
    · rw [hone, coeff_zero_oddPolynomial, coeff_X_zero]
    · rw [hone, coeff_succ_oddPolynomial]
      rcases k with _ | k
      · simp
      · simp [coeff_X]
  have h2 : P 2 = evenPolynomial 0 := by
    ext k
    rcases k with _ | k
    · rw [hrec 0, hone, hzero, coeff_zero_evenPolynomial]
      simp [nextRow, mul_coeff_zero]
    · rw [hrec 0, hone, hzero, coeff_succ_nextRow, coeff_succ_evenPolynomial]
      rcases k with _ | k
      · norm_num [coeff_one, coeff_X]
      · simp [coeff_one, coeff_X]
  have hmodel (a : ℕ) :
      P (2 * a + 1) = oddPolynomial a ∧ P (2 * a + 2) = evenPolynomial a := by
    induction a with
    | zero => exact ⟨h1, h2⟩
    | succ a ih =>
        have hodd : P (2 * (a + 1) + 1) = oddPolynomial (a + 1) := by
          rw [oddPolynomial_succ, ← ih.1, ← ih.2]
          exact hrec (2 * a + 1)
        refine ⟨hodd, ?_⟩
        rw [evenPolynomial_succ, ← ih.2, ← hodd]
        exact hrec (2 * a + 2)
  rcases n.even_or_odd' with ⟨a, rfl | rfl⟩
  · rcases a with _ | a
    · rw [Nat.mul_zero, hzero]
      exact Splits.one
    · rw [show 2 * (a + 1) = 2 * a + 2 by lia, (hmodel a).2]
      exact evenPolynomial_splits a
  · rw [(hmodel a).1]
    exact oddPolynomial_splits a

end RealRooted.Applications.OEIS.A152666
