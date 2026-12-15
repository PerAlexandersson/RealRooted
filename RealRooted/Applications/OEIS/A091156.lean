module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic
import RealRooted.ParkingFunctions.ToricContribution.ContributionReversal
import RealRooted.Recurrence.RowModel
import RealRooted.Recurrence.Uniqueness

/-!
# The row polynomials of OEIS A091156

The rows count Dyck paths of semilength `n` by long ascents, and 321-avoiding permutations
of `[n]` by descents.  They are the Kazhdan--Lusztig polynomials of the thagomizer matroids
(Gedeon), and

`P n = ∑ j, (n - j).choose j * catalan (n - j) * (X - 1) ^ j`.

This is the toric contribution polynomial with parameters `n / 2`, `n % 2` and `n / 2`, so
its zeros are real by `toricContribution_strictInterl_of_lt`.  Zhang (arXiv:2608.02303,
Theorem 1.2) gives another proof.  The transfer theorem covers every sequence with the same
first rows and lag-three recurrence.
-/

public section

open Polynomial RealRooted.ParkingFunctions.ToricContribution

noncomputable section

namespace RealRooted.Applications.OEIS.A091156

/-- The lag-three recurrence operator for A091156. -/
@[expose] def nextRow (n : ℕ) (p q r : ℝ[X]) : ℝ[X] :=
  (C ((14 + 5 * (n : ℝ)) / (4 + (n : ℝ))) - X) * p +
    C ((14 + 8 * (n : ℝ)) / (4 + (n : ℝ))) * (X - 1) * q +
    C ((4 + 4 * (n : ℝ)) / (4 + (n : ℝ))) * (X - 1) ^ 2 * r

/-- The coefficient of `(X - 1) ^ j` in row `n`. -/
private def shiftedCoeff (n j : ℕ) : ℝ :=
  (((n - j).choose j * catalan (n - j) : ℕ) : ℝ)

/-- The rows in powers of `X - 1`. -/
private def shifted (n : ℕ) : ℝ[X] :=
  shiftedToricContribution (n / 2) (n % 2) (n / 2)

private lemma coeff_shifted (n j : ℕ) : (shifted n).coeff j = shiftedCoeff n j := by
  rw [shifted, coeff_shiftedToricContribution, shiftedCoeff]
  split_ifs with h
  · rw [shiftedToricContributionCoeff, show 2 * (n / 2) + n % 2 - j = n - j by lia,
      show n / 2 + n % 2 + n / 2 - j = n - j by lia]
  · rw [Nat.choose_eq_zero_of_lt (by lia), zero_mul, Nat.cast_zero]

private lemma catalan_step (m : ℕ) :
    ((m : ℝ) + 2) * catalan (m + 1) = (4 * m + 2) * catalan m := by
  have h1 := succ_mul_catalan_eq_centralBinom m
  have h2 := succ_mul_catalan_eq_centralBinom (m + 1)
  have h3 := Nat.succ_mul_centralBinom_succ m
  have h : (m + 1) * ((m + 2) * catalan (m + 1)) = (m + 1) * ((4 * m + 2) * catalan m) := by
    rw [show m + 2 = m + 1 + 1 by rfl, h2, h3, ← h1]
    ring
  exact_mod_cast Nat.eq_of_mul_eq_mul_left m.succ_pos h

private lemma choose_step (m j : ℕ) :
    ((j : ℝ) + 1) * m.choose (j + 1) = ((m : ℝ) - j) * m.choose j := by
  have h : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
    rw [Nat.choose_succ_right_eq]
  rcases le_or_gt j m with hj | hj
  · push_cast [Nat.cast_sub hj] at h
    linarith
  · rw [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (by lia)]
    simp

private lemma shiftedCoeff_zero (n : ℕ) :
    ((n : ℝ) + 4) * shiftedCoeff (n + 3) 0 = (4 * n + 10) * shiftedCoeff (n + 2) 0 := by
  have h := catalan_step (n + 2)
  simp only [shiftedCoeff, Nat.choose_zero_right, one_mul, Nat.sub_zero]
  push_cast at h
  linear_combination h

private lemma shiftedCoeff_one (n : ℕ) :
    ((n : ℝ) + 4) * shiftedCoeff (n + 3) 1 =
      (4 * n + 10) * shiftedCoeff (n + 2) 1 - (n + 4) * shiftedCoeff (n + 2) 0 +
        (8 * n + 14) * shiftedCoeff (n + 1) 0 := by
  have h := catalan_step (n + 1)
  simp only [shiftedCoeff, Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.choose_one_right,
    show n + 3 - 1 = n + 2 by lia, show n + 2 - 1 = n + 1 by lia]
  push_cast at h ⊢
  linear_combination ((n : ℝ) + 4) * h

private lemma shiftedCoeff_add_two (n j : ℕ) :
    ((n : ℝ) + 4) * shiftedCoeff (n + 3) (j + 2) =
      (4 * n + 10) * shiftedCoeff (n + 2) (j + 2) - (n + 4) * shiftedCoeff (n + 2) (j + 1) +
        (8 * n + 14) * shiftedCoeff (n + 1) (j + 1) + (4 * n + 4) * shiftedCoeff n j := by
  rcases le_or_gt j n with hj | hj
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [shiftedCoeff, show j + m + 3 - (j + 2) = m + 1 by lia,
      show j + m + 2 - (j + 2) = m by lia, show j + m + 2 - (j + 1) = m + 1 by lia,
      show j + m + 1 - (j + 1) = m by lia, show j + m - j = m by lia,
      Nat.choose_succ_succ' m]
    have hc := catalan_step m
    have h1 := choose_step m j
    have h2 := choose_step m (j + 1)
    have hm : (m : ℝ) + 2 ≠ 0 := by positivity
    push_cast at hc h1 h2 ⊢
    apply mul_left_cancel₀ hm
    linear_combination
      ((j : ℝ) + m + 4) *
          (m.choose j + 2 * m.choose (j + 1) + m.choose (j + 2)) * hc -
        6 * catalan m * h2 - 6 * catalan m * h1
  · simp only [shiftedCoeff, Nat.choose_eq_zero_of_lt (show n + 3 - (j + 2) < j + 2 by lia),
      Nat.choose_eq_zero_of_lt (show n + 2 - (j + 2) < j + 2 by lia),
      Nat.choose_eq_zero_of_lt (show n + 2 - (j + 1) < j + 1 by lia),
      Nat.choose_eq_zero_of_lt (show n + 1 - (j + 1) < j + 1 by lia),
      Nat.choose_eq_zero_of_lt (show n - j < j by lia)]
    simp

private lemma shifted_recurrence (n : ℕ) :
    C ((n : ℝ) + 4) * shifted (n + 3) =
      C (4 * (n : ℝ) + 10) * shifted (n + 2) - C ((n : ℝ) + 4) * (X * shifted (n + 2)) +
        C (8 * (n : ℝ) + 14) * (X * shifted (n + 1)) +
        C (4 * (n : ℝ) + 4) * (X * (X * shifted n)) := by
  ext j
  rcases j with _ | _ | j
  · simpa only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_shifted, mul_zero,
      sub_zero, add_zero] using shiftedCoeff_zero n
  · simpa only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, coeff_shifted,
      mul_zero, add_zero] using shiftedCoeff_one n
  · simpa only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_shifted] using
      shiftedCoeff_add_two n j

/-- The A091156 row polynomials, as toric contribution polynomials. -/
def polynomial (n : ℕ) : ℝ[X] :=
  toricContribution (n / 2) (n % 2) (n / 2)

private lemma polynomial_eq (n : ℕ) : polynomial n = (shifted n).comp (X - 1) := rfl

/-- Row `n` in powers of `X - 1`. -/
theorem polynomial_eq_sum (n : ℕ) :
    polynomial n = ∑ j ∈ Finset.range (n / 2 + 1),
      C (((n - j).choose j * catalan (n - j) : ℕ) : ℝ) * (X - 1) ^ j := by
  rw [polynomial, toricContribution_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shiftedToricContributionCoeff, show 2 * (n / 2) + n % 2 - j = n - j by lia,
    show n / 2 + n % 2 + n / 2 - j = n - j by lia]

private lemma polynomial_step (n : ℕ) :
    polynomial (n + 3) =
      nextRow n (polynomial (n + 2)) (polynomial (n + 1)) (polynomial n) := by
  have h := congrArg (fun p : ℝ[X] => p.comp (X - 1)) (shifted_recurrence n)
  simp only [add_comp, sub_comp, mul_comp, C_comp, X_comp, ← polynomial_eq] at h
  have hn : (n : ℝ) + 4 ≠ 0 := by positivity
  have hn' : 4 + (n : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (C_ne_zero.mpr hn)
  rw [h]
  apply Polynomial.funext
  intro x
  simp only [nextRow, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  field_simp
  ring

private lemma polynomial_zero : polynomial 0 = 1 := by
  simp [polynomial_eq_sum]

private lemma polynomial_one : polynomial 1 = 1 := by
  simp [polynomial_eq_sum]

private lemma polynomial_two : polynomial 2 = 1 + X := by
  simp [polynomial_eq_sum, Finset.sum_range_succ, catalan_two]
  ring

/-- Every A091156 row splits over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits := by
  match n with
  | 0 => simp [polynomial_zero]
  | 1 => simp [polynomial_one]
  | n + 2 =>
    exact (toricContribution_strictInterl_of_lt ((n + 2) / 2) ((n + 2) % 2) 0 ((n + 2) / 2)
      (by lia) (by lia) (by lia) le_rfl).1.2

/-- A sequence with the A091156 initial rows and recurrence has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence
    {P : ℕ → ℝ[X]}
    (hzero : P 0 = 1)
    (hone : P 1 = 1)
    (htwo : P 2 = 1 + X)
    (hrec : ∀ n : ℕ, P (n + 3) = nextRow n (P (n + 2)) (P (n + 1)) (P n))
    (n : ℕ) :
    (P n).Splits := by
  rw [sequence_eq_of_same_lag_three_recurrence (Q := polynomial) nextRow
    (hzero.trans polynomial_zero.symm) (hone.trans polynomial_one.symm)
    (htwo.trans polynomial_two.symm) hrec polynomial_step n]
  exact polynomial_splits n

end RealRooted.Applications.OEIS.A091156
