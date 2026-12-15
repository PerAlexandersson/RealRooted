module

public import RealRooted.Hadamard.BinomialProduct
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Recurrence.RowModel
import RealRooted.Recurrence.Uniqueness

/-!
# Fuss--Narayana row polynomials (OEIS A108767, A120986, A243660, A243662)

Row `n` of A108767 is `∑ k, (n + 1).choose (k + 1) * (2 * n + 2).choose k / (n + 1) * X ^ k`,
the Fuss--Narayana polynomial with parameter `2`.  Row `n` of A120986 is its reversal.  The rows
of A243660 and A243662 are those of A108767 and A120986 evaluated at `X + 1`.  The general
binomial product theorem gives the splitting of every row, and the transfer theorems cover every
sequence with the same initial row and recurrence.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.FussNarayana

/-- The common denominator of the three recurrences. -/
@[expose] def denominator (n : ℕ) : ℝ := 20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2

private lemma denominator_ne_zero (n : ℕ) : denominator n ≠ 0 := by
  unfold denominator
  positivity

private lemma choose_succ_eq (m j : ℕ) :
    (m.choose (j + 1) : ℝ) = ((m : ℝ) - j) / (j + 1) * m.choose j := by
  have h : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
    rw [Nat.choose_succ_right_eq]
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  rcases le_or_gt j m with hm | hm
  · push_cast [Nat.cast_sub hm] at h
    field_simp
    linarith
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt (by lia)]
    simp

private lemma choose_add_two (m j : ℕ) :
    ((m + 2).choose (j + 2) : ℝ) = m.choose j + 2 * m.choose (j + 1) + m.choose (j + 2) := by
  rw [Nat.choose_succ_succ' (m + 1), Nat.choose_succ_succ' m, Nat.choose_succ_succ' m]
  push_cast
  ring

/-! ## A108767 -/

/-- The recurrence operator of A108767. -/
@[expose] def nextRowA108767 (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  p + C ((40 + 62 * (n : ℝ) + 22 * (n : ℝ) ^ 2) / denominator n) * X * p +
    C (((n : ℝ) + (n : ℝ) ^ 2) / denominator n) * X ^ 2 * p +
    C ((14 + 8 * (n : ℝ)) / denominator n) * X * p.derivative -
    C ((13 + 7 * (n : ℝ)) / denominator n) * X ^ 2 * p.derivative -
    C ((1 + (n : ℝ)) / denominator n) * X ^ 3 * p.derivative

/-- The row polynomials of A108767. -/
def polynomialA108767 (n : ℕ) : ℝ[X] :=
  C (1 / ((n : ℝ) + 1)) * binomialProductPolynomial (n + 1) (2 * n + 2) 1

/-- The coefficients of A108767. -/
theorem coeff_polynomialA108767 (n k : ℕ) :
    (polynomialA108767 n).coeff k =
      1 / ((n : ℝ) + 1) * (((n + 1).choose (k + 1) : ℝ) * (2 * n + 2).choose k) := by
  rw [polynomialA108767, coeff_C_mul, coeff_binomialProductPolynomial]

/-- Every A108767 row splits over the reals. -/
theorem polynomialA108767_splits (n : ℕ) : (polynomialA108767 n).Splits :=
  (Splits.C _).mul (binomialProductPolynomial_splits _ _ _)

private lemma polynomialA108767_zero : polynomialA108767 0 = 1 := by
  ext k
  rw [coeff_polynomialA108767, coeff_one]
  rcases k with _ | k
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by lia : 0 + 1 < k + 1 + 1)]
    simp

private lemma polynomialA108767_recurrence (n : ℕ) :
    C (denominator n) * polynomialA108767 (n + 1) =
      C (denominator n) * polynomialA108767 n +
        C (40 + 62 * (n : ℝ) + 22 * (n : ℝ) ^ 2) * (X * polynomialA108767 n) +
        C ((n : ℝ) + (n : ℝ) ^ 2) * (X * (X * polynomialA108767 n)) +
        C (14 + 8 * (n : ℝ)) * (X * (polynomialA108767 n).derivative) -
        C (13 + 7 * (n : ℝ)) * (X * (X * (polynomialA108767 n).derivative)) -
        C (1 + (n : ℝ)) * (X * (X * (X * (polynomialA108767 n).derivative))) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  ext k
  rcases k with _ | _ | k
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_polynomialA108767,
      Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right]
    push_cast
    field_simp
    ring
  · simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
      coeff_derivative, coeff_polynomialA108767, Nat.zero_add, Nat.choose_one_right,
      Nat.choose_zero_right, choose_succ_eq _ 1, denominator]
    push_cast
    field_simp
    ring
  · have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
    have h1 : ((n + 1 + 1).choose (k + 1 + 1 + 1) : ℝ) =
        (n + 1).choose (k + 1 + 1) + (n + 1).choose (k + 1 + 1 + 1) := by
      rw [Nat.choose_succ_succ' (n + 1)]
      push_cast
      ring
    have h2 : ((2 * (n + 1) + 2).choose (k + 1 + 1) : ℝ) =
        (2 * n + 2).choose k + 2 * (2 * n + 2).choose (k + 1) +
          (2 * n + 2).choose (k + 1 + 1) := by
      rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by lia]
      exact choose_add_two _ _
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
      Polynomial.coeff_X_mul_derivative, coeff_derivative, coeff_polynomialA108767, denominator,
      h1, h2, choose_succ_eq (n + 1) (k + 1 + 1), choose_succ_eq (n + 1) (k + 1),
      choose_succ_eq (2 * n + 2) (k + 1),
      choose_succ_eq (2 * n + 2) k]
    push_cast
    field_simp
    ring

private lemma polynomialA108767_step (n : ℕ) :
    polynomialA108767 (n + 1) = nextRowA108767 n (polynomialA108767 n) := by
  have hd := denominator_ne_zero n
  apply mul_left_cancel₀ (C_ne_zero.mpr hd)
  rw [polynomialA108767_recurrence]
  apply Polynomial.funext
  intro x
  simp only [nextRowA108767, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  field_simp

/-- A sequence with the initial row and recurrence of A108767 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrenceA108767 {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hrec : ∀ n : ℕ, P (n + 1) = nextRowA108767 n (P n)) (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_one_recurrence (Q := polynomialA108767) nextRowA108767
    (hzero.trans polynomialA108767_zero.symm) hrec polynomialA108767_step n]
  exact polynomialA108767_splits n

/-! ## A243660 -/

/-- The recurrence operator of A243660. -/
@[expose] def nextRowA243660 (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C ((60 + 81 * (n : ℝ) + 27 * (n : ℝ) ^ 2) / denominator n) * p +
    C ((40 + 64 * (n : ℝ) + 24 * (n : ℝ) ^ 2) / denominator n) * X * p +
    C (((n : ℝ) + (n : ℝ) ^ 2) / denominator n) * X ^ 2 * p -
    C ((15 + 9 * (n : ℝ)) / denominator n) * X * p.derivative -
    C ((16 + 10 * (n : ℝ)) / denominator n) * X ^ 2 * p.derivative -
    C ((1 + (n : ℝ)) / denominator n) * X ^ 3 * p.derivative

/-- The row polynomials of A243660. -/
def polynomialA243660 (n : ℕ) : ℝ[X] := (polynomialA108767 n).comp (X + C 1)

/-- Every A243660 row splits over the reals. -/
theorem polynomialA243660_splits (n : ℕ) : (polynomialA243660 n).Splits :=
  (polynomialA108767_splits n).comp_X_add_C 1

private lemma polynomialA243660_zero : polynomialA243660 0 = 1 := by
  rw [polynomialA243660, polynomialA108767_zero, one_comp]

private lemma polynomialA243660_step (n : ℕ) :
    polynomialA243660 (n + 1) = nextRowA243660 n (polynomialA243660 n) := by
  have hd := denominator_ne_zero n
  rw [polynomialA243660, polynomialA108767_step]
  apply Polynomial.funext
  intro x
  simp only [nextRowA243660, nextRowA108767, polynomialA243660, derivative_comp, derivative_add,
    derivative_X, derivative_C, eval_comp, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_one, eval_zero]
  field_simp
  unfold denominator
  ring

/-- A sequence with the initial row and recurrence of A243660 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrenceA243660 {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hrec : ∀ n : ℕ, P (n + 1) = nextRowA243660 n (P n)) (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_one_recurrence (Q := polynomialA243660) nextRowA243660
    (hzero.trans polynomialA243660_zero.symm) hrec polynomialA243660_step n]
  exact polynomialA243660_splits n

/-! ## A120986 -/

/-- The recurrence operator of A120986. -/
@[expose] def nextRowA120986 (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C ((40 + 49 * (n : ℝ) + 15 * (n : ℝ) ^ 2) / denominator n) * p +
    C ((20 + 32 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / denominator n) * X * p +
    C ((1 + (n : ℝ)) / denominator n) * p.derivative +
    C ((13 + 7 * (n : ℝ)) / denominator n) * X * p.derivative -
    C ((14 + 8 * (n : ℝ)) / denominator n) * X ^ 2 * p.derivative

/-- The row polynomials of A120986. -/
def polynomialA120986 (n : ℕ) : ℝ[X] :=
  C (1 / ((n : ℝ) + 1)) * binomialProductPolynomial (2 * n + 2) (n + 1) (n + 2)

/-- The coefficients of A120986. -/
theorem coeff_polynomialA120986 (n k : ℕ) :
    (polynomialA120986 n).coeff k =
      1 / ((n : ℝ) + 1) * (((2 * n + 2).choose (k + (n + 2)) : ℝ) * (n + 1).choose k) := by
  rw [polynomialA120986, coeff_C_mul, coeff_binomialProductPolynomial]

/-- Every A120986 row splits over the reals. -/
theorem polynomialA120986_splits (n : ℕ) : (polynomialA120986 n).Splits :=
  (Splits.C _).mul (binomialProductPolynomial_splits _ _ _)

private lemma polynomialA120986_zero : polynomialA120986 0 = 1 := by
  ext k
  rw [coeff_polynomialA120986, coeff_one]
  rcases k with _ | k
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by lia : 2 * 0 + 2 < k + 1 + (0 + 2))]
    simp

private lemma polynomialA120986_recurrence (n : ℕ) :
    C (denominator n) * polynomialA120986 (n + 1) =
      C (40 + 49 * (n : ℝ) + 15 * (n : ℝ) ^ 2) * polynomialA120986 n +
        C (20 + 32 * (n : ℝ) + 12 * (n : ℝ) ^ 2) * (X * polynomialA120986 n) +
        C (1 + (n : ℝ)) * (polynomialA120986 n).derivative +
        C (13 + 7 * (n : ℝ)) * (X * (polynomialA120986 n).derivative) -
        C (14 + 8 * (n : ℝ)) * (X * (X * (polynomialA120986 n).derivative)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have h2 (j : ℕ) : ((2 * (n + 1) + 2).choose (j + 1 + 1) : ℝ) =
      (2 * n + 2).choose j + 2 * (2 * n + 2).choose (j + 1) +
        (2 * n + 2).choose (j + 1 + 1) := by
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 2 by lia]
    exact choose_add_two _ _
  ext k
  rcases k with _ | k
  · have hn3 : (n : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_derivative,
      coeff_polynomialA120986, denominator, show 0 + (n + 1 + 2) = n + 1 + 1 + 1 by lia,
      show 0 + (n + 2) = n + 1 + 1 by lia, show 0 + 1 + (n + 2) = n + 1 + 1 + 1 by lia, h2,
      choose_succ_eq (2 * n + 2) (n + 1 + 1), choose_succ_eq (2 * n + 2) (n + 1),
      Nat.choose_zero_right, Nat.zero_add, Nat.choose_one_right]
    push_cast
    field_simp
    ring
  · obtain ⟨m, hm⟩ : ∃ m, m = k + n + 2 := ⟨_, rfl⟩
    have hmk : (m : ℝ) = k + n + 2 := by exact_mod_cast hm
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hm1 : (k : ℝ) + n + 2 + 1 ≠ 0 := by positivity
    have hm2 : (k : ℝ) + n + 2 + 1 + 1 ≠ 0 := by positivity
    have h1 : ((n + 1 + 1).choose (k + 1) : ℝ) = (n + 1).choose k + (n + 1).choose (k + 1) := by
      rw [Nat.choose_succ_succ' (n + 1)]
      push_cast
      ring
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative,
      Polynomial.coeff_X_mul_derivative, coeff_polynomialA120986, denominator,
      show k + 1 + (n + 1 + 2) = m + 1 + 1 by lia, show k + 1 + (n + 2) = m + 1 by lia,
      show k + 1 + 1 + (n + 2) = m + 1 + 1 by lia, show k + (n + 2) = m by lia, h1, h2,
      choose_succ_eq (n + 1) (k + 1), choose_succ_eq (n + 1) k,
      choose_succ_eq (2 * n + 2) (m + 1), choose_succ_eq (2 * n + 2) m]
    push_cast
    rw [hmk]
    field_simp
    ring

private lemma polynomialA120986_step (n : ℕ) :
    polynomialA120986 (n + 1) = nextRowA120986 n (polynomialA120986 n) := by
  have hd := denominator_ne_zero n
  apply mul_left_cancel₀ (C_ne_zero.mpr hd)
  rw [polynomialA120986_recurrence]
  apply Polynomial.funext
  intro x
  simp only [nextRowA120986, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  field_simp

/-- A sequence with the initial row and recurrence of A120986 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrenceA120986 {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hrec : ∀ n : ℕ, P (n + 1) = nextRowA120986 n (P n)) (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_one_recurrence (Q := polynomialA120986) nextRowA120986
    (hzero.trans polynomialA120986_zero.symm) hrec polynomialA120986_step n]
  exact polynomialA120986_splits n

/-! ## A243662 -/

/-- The recurrence operator of A243662. -/
@[expose] def nextRowA243662 (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  C ((60 + 81 * (n : ℝ) + 27 * (n : ℝ) ^ 2) / denominator n) * p +
    C ((20 + 32 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / denominator n) * X * p -
    C ((15 + 9 * (n : ℝ)) / denominator n) * X * p.derivative -
    C ((14 + 8 * (n : ℝ)) / denominator n) * X ^ 2 * p.derivative

/-- The row polynomials of A243662. -/
def polynomialA243662 (n : ℕ) : ℝ[X] := (polynomialA120986 n).comp (X + C 1)

/-- Every A243662 row splits over the reals. -/
theorem polynomialA243662_splits (n : ℕ) : (polynomialA243662 n).Splits :=
  (polynomialA120986_splits n).comp_X_add_C 1

private lemma polynomialA243662_zero : polynomialA243662 0 = 1 := by
  rw [polynomialA243662, polynomialA120986_zero, one_comp]

private lemma polynomialA243662_step (n : ℕ) :
    polynomialA243662 (n + 1) = nextRowA243662 n (polynomialA243662 n) := by
  have hd := denominator_ne_zero n
  rw [polynomialA243662, polynomialA120986_step]
  apply Polynomial.funext
  intro x
  simp only [nextRowA243662, nextRowA120986, polynomialA243662, derivative_comp, derivative_add,
    derivative_X, derivative_C, eval_comp, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_one, eval_zero]
  field_simp
  ring

/-- A sequence with the initial row and recurrence of A243662 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrenceA243662 {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hrec : ∀ n : ℕ, P (n + 1) = nextRowA243662 n (P n)) (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_one_recurrence (Q := polynomialA243662) nextRowA243662
    (hzero.trans polynomialA243662_zero.symm) hrec polynomialA243662_step n]
  exact polynomialA243662_splits n

end RealRooted.Applications.OEIS.FussNarayana
