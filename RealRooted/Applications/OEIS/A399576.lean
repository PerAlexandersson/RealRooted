module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import RealRooted.Basic.ProperPosition
import Mathlib.Tactic
import RealRooted.DerivativeRecurrence.QuadraticLagStrict
import RealRooted.Linear
import RealRooted.Recurrence.RowModel

/-!
# Permutations without ascending runs of length one (OEIS A399576)

Row `n` counts the permutations of `n` letters without ascending runs of length one by the number
of ascending runs.  The rows `1` and `0` in ranks `0` and `1` are exceptional.  From rank `3` on
every row is `X` times a polynomial of half-growing degree with positive coefficients, and these
quotients satisfy a derivative recurrence with one lag to which the strict interlacing theorem for
half growth applies.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A399576

/-- The recurrence operator of A399576. -/
@[expose] def nextRow (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C (2 + 2 * (n : ℝ)) * X * p + (X - 4 * X ^ 2) * p.derivative + C (1 + (n : ℝ)) * X * q

/-- Row `n + 3` of A399576 divided by `X`. -/
def quotientPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + C 5 * X
  | n + 2 => (1 + C (2 * (n : ℝ) + 4) * X) * quotientPolynomial (n + 1)
      + (X - C 4 * X ^ 2) * (quotientPolynomial (n + 1)).derivative
      + C ((n : ℝ) + 4) * X * quotientPolynomial n

private lemma coeff_zero_add_two (n : ℕ) :
    (quotientPolynomial (n + 2)).coeff 0 = (quotientPolynomial (n + 1)).coeff 0 := by
  rw [quotientPolynomial]
  simp [mul_coeff_zero]

private lemma coeff_succ_add_two (n k : ℕ) :
    (quotientPolynomial (n + 2)).coeff (k + 1) =
      ((k : ℝ) + 2) * (quotientPolynomial (n + 1)).coeff (k + 1) +
        (2 * (n : ℝ) + 4 - 4 * k) * (quotientPolynomial (n + 1)).coeff k +
        ((n : ℝ) + 4) * (quotientPolynomial n).coeff k := by
  have h : quotientPolynomial (n + 2) = quotientPolynomial (n + 1)
      + C (2 * (n : ℝ) + 4) * (X * quotientPolynomial (n + 1))
      + X * (quotientPolynomial (n + 1)).derivative
      - C 4 * (X * (X * (quotientPolynomial (n + 1)).derivative))
      + C ((n : ℝ) + 4) * (X * quotientPolynomial n) := by
    rw [quotientPolynomial]
    ring
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
  rcases k with _ | k
  · simp only [coeff_X_mul_zero, Nat.cast_zero]
    ring
  · simp only [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The coefficients are positive up to degree `(n + 1) / 2` and vanish above it. -/
private lemma coeff_pos_and_eq_zero (n : ℕ) :
    (∀ k ≤ (n + 1) / 2, 0 < (quotientPolynomial n).coeff k) ∧
      ∀ k, (n + 1) / 2 < k → (quotientPolynomial n).coeff k = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · obtain rfl : k = 0 := by lia
        simp [quotientPolynomial]
      · rw [quotientPolynomial, coeff_one, ite_eq_right (by lia)]
  | one =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · obtain rfl | rfl : k = 0 ∨ k = 1 := by lia
        · simp [quotientPolynomial]
        · simp [quotientPolynomial, coeff_one]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by lia⟩
        simp [quotientPolynomial, coeff_one]
  | more n h0 h1 =>
      have hnonneg (k : ℕ) : 0 ≤ (quotientPolynomial (n + 1)).coeff k := by
        rcases le_or_gt k ((n + 1 + 1) / 2) with hk | hk
        · exact (h1.1 k hk).le
        · exact (h1.2 k hk).ge
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rcases k with _ | k
        · rw [coeff_zero_add_two]
          exact h1.1 0 (by lia)
        · rw [coeff_succ_add_two]
          have hcast : 2 * (k : ℝ) ≤ n + 2 := by
            exact_mod_cast (by lia : 2 * k ≤ n + 2)
          have hmul := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 4 - 4 * k) (hnonneg k)
          have hpos := mul_pos (by positivity : (0 : ℝ) < n + 4) (h0.1 k (by lia))
          have hnext := mul_nonneg (by positivity : (0 : ℝ) ≤ k + 2) (hnonneg (k + 1))
          linarith
      · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
        rw [coeff_succ_add_two, h0.2 k (by lia), h1.2 (k + 1) (by lia)]
        rcases lt_or_ge ((n + 1 + 1) / 2) k with hk' | hk'
        · rw [h1.2 k hk']
          ring
        · have hcast : 2 * (k : ℝ) = n + 2 := by
            exact_mod_cast (by lia : 2 * k = n + 2)
          rw [show 2 * (n : ℝ) + 4 - 4 * k = 0 by linarith]
          ring

private lemma natDegree_quotientPolynomial (n : ℕ) :
    (quotientPolynomial n).natDegree = 0 + (n + 1) / 2 := by
  have h := coeff_pos_and_eq_zero n
  rw [Nat.zero_add]
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr h.2)
    (h.1 _ le_rfl).ne'

private lemma hasNonnegCoeffs_quotientPolynomial (n : ℕ) :
    HasNonnegCoeffs (quotientPolynomial n) := fun k => by
  rcases le_or_gt k ((n + 1) / 2) with hk | hk
  · exact ((coeff_pos_and_eq_zero n).1 k hk).le
  · exact ((coeff_pos_and_eq_zero n).2 k hk).ge

/-- Consecutive quotient rows are in proper position. -/
theorem strictInterl_quotientPolynomial (n : ℕ) :
    StrictInterl (quotientPolynomial n) (quotientPolynomial (n + 1)) := by
  refine derivLag_strictInterl_of_nonnegCoeffs_half (D₀ := 0) (e := 1) (fun _ => rfl)
    natDegree_quotientPolynomial (by lia) (fun n => ?_) hasNonnegCoeffs_quotientPolynomial
    (fun n => ?_) (fun n x hx => ?_) (fun n x hx => ?_) ?_ (fun r _ => ?_) n
  · rw [leadingCoeff, natDegree_quotientPolynomial, Nat.zero_add]
    exact (coeff_pos_and_eq_zero n).1 _ le_rfl
  · rw [← coeff_zero_eq_eval_zero]
    exact (coeff_pos_and_eq_zero n).1 0 (by lia)
  · simp only [eval_sub, eval_X, eval_mul, eval_C, eval_pow]
    nlinarith [sq_nonneg x]
  · simp only [eval_mul, eval_C, eval_X]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le
  · refine (interlaces_one_linear ?_).toStrictInterl
    exact (natDegree_quotientPolynomial 1).trans (by lia)
  · simp [quotientPolynomial]

/-- A sequence with the initial rows and recurrence of A399576 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (hzero : P 0 = 1) (hone : P 1 = 0)
    (hrec : ∀ n : ℕ, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  have h2 : P 2 = X := by
    rw [hrec 0, hone, hzero, nextRow]
    simp
  have h3 : P 3 = X := by
    rw [hrec 1, h2, hone, nextRow]
    norm_num [map_ofNat]
    ring
  have h4 : P 4 = X * quotientPolynomial 1 := by
    rw [hrec 2, h3, h2, nextRow, quotientPolynomial]
    norm_num [map_ofNat]
    ring
  have hmodel (m : ℕ) : P (m + 3) = X * quotientPolynomial m := by
    induction m using Nat.twoStepInduction with
    | zero => rw [h3, quotientPolynomial, mul_one]
    | one => exact h4
    | more m h0 h1 =>
        rw [hrec (m + 3), h1, h0, nextRow, quotientPolynomial]
        simp only [derivative_mul, derivative_X]
        push_cast
        simp only [C_add, C_mul, C_ofNat, C_1]
        ring
  rcases n with _ | _ | _ | n
  · rw [hzero]
    exact Splits.one
  · rw [hone]
    exact Splits.zero
  · rw [h2]
    exact Splits.X
  · rw [hmodel]
    exact Splits.X.mul (strictInterl_quotientPolynomial n).1.2

end RealRooted.Applications.OEIS.A399576
