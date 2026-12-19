module

public import RealRooted.Basic.Coefficients
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic

/-!
# Ternary increasing-run recurrence

This file defines the polynomial family in the normalized differential-
recurrence form used for the ternary-word application in arXiv:2609.07325.
Its algebraic degree, leading-coefficient, coefficient-positivity, and support
properties do not depend on the combinatorial interpretation.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.EulerianVariations

/-- The polynomial family determined by the ternary increasing-run
differential recurrence. -/
def ternaryRunPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
      (C (3 / ((n : ℝ) + 1)) * X + C (-3 / ((n : ℝ) + 1)) * X ^ 2) *
          (ternaryRunPolynomial n).derivative +
        (C (-(n : ℝ) / ((n : ℝ) + 1)) +
          C ((4 * (n : ℝ) + 3) / ((n : ℝ) + 1)) * X) *
            ternaryRunPolynomial n

/-- The normalized differential recurrence for the ternary-run family. -/
lemma ternaryRunPolynomial_succ (n : ℕ) :
    ternaryRunPolynomial (n + 1) =
      (C (3 / ((n : ℝ) + 1)) * X + C (-3 / ((n : ℝ) + 1)) * X ^ 2) *
          (ternaryRunPolynomial n).derivative +
        (C (-(n : ℝ) / ((n : ℝ) + 1)) +
          C ((4 * (n : ℝ) + 3) / ((n : ℝ) + 1)) * X) *
            ternaryRunPolynomial n :=
  rfl

@[simp] theorem ternaryRunPolynomial_zero :
    ternaryRunPolynomial 0 = 1 :=
  rfl

theorem ternaryRunPolynomial_one :
    ternaryRunPolynomial 1 = C 3 * X := by
  norm_num [ternaryRunPolynomial]

private theorem ternaryRunPolynomial_degree_and_leadingCoeff (n : ℕ) :
    (ternaryRunPolynomial n).natDegree = n ∧
      (ternaryRunPolynomial n).leadingCoeff =
        (Finset.range n).prod (fun k : ℕ =>
          (-3 / ((k : ℝ) + 1)) * (k : ℝ) +
            (4 * (k : ℝ) + 3) / ((k : ℝ) + 1)) := by
  have hrec : ∀ k, ternaryRunPolynomial (k + 1) =
      (C (3 / ((k : ℝ) + 1)) * X + C (-3 / ((k : ℝ) + 1)) * X ^ 2) *
          (ternaryRunPolynomial k).derivative +
        (C (-(k : ℝ) / ((k : ℝ) + 1)) +
          C ((4 * (k : ℝ) + 3) / ((k : ℝ) + 1)) * X) *
            ternaryRunPolynomial k + 0 := by
    intro k
    rw [ternaryRunPolynomial_succ]
    ring
  have hseed : ternaryRunPolynomial 0 ≠ 0 := by simp [ternaryRunPolynomial]
  have hrem : ∀ k, (0 : ℝ[X]).natDegree ≤
      (ternaryRunPolynomial 0).natDegree + k := by
    intro k
    simp
  have hfactor : ∀ k : ℕ,
      (-3 / ((k : ℝ) + 1)) * (k : ℝ) +
        (4 * (k : ℝ) + 3) / ((k : ℝ) + 1) ≠ 0 := by
    intro k
    apply ne_of_gt
    rw [show (-3 / ((k : ℝ) + 1)) * (k : ℝ) +
        (4 * (k : ℝ) + 3) / ((k : ℝ) + 1) =
          ((k : ℝ) + 3) / ((k : ℝ) + 1) by
            field_simp
            ring]
    positivity
  have hresult :=
    Polynomial.natDegree_and_leadingCoeff_quadratic_derivative_recurrence_of_ne_zero
      ternaryRunPolynomial (fun _ => 0)
        (fun k => 3 / ((k : ℝ) + 1))
        (fun k => -3 / ((k : ℝ) + 1))
        (fun k => -(k : ℝ) / ((k : ℝ) + 1))
        (fun k => (4 * (k : ℝ) + 3) / ((k : ℝ) + 1))
        hrec hseed hrem (by
          intro k
          simpa [ternaryRunPolynomial] using hfactor k) n
  simpa [ternaryRunPolynomial] using hresult

/-- The ternary-run recurrence polynomial at rank `n` has degree `n`. -/
theorem natDegree_ternaryRunPolynomial (n : ℕ) :
    (ternaryRunPolynomial n).natDegree = n :=
  (ternaryRunPolynomial_degree_and_leadingCoeff n).1

/-- The ternary-run recurrence polynomial has positive leading coefficient. -/
theorem ternaryRunPolynomial_pos_leadingCoeff (n : ℕ) :
    HasPosLeadingCoeff (ternaryRunPolynomial n) := by
  rw [HasPosLeadingCoeff, (ternaryRunPolynomial_degree_and_leadingCoeff n).2]
  apply Finset.prod_pos
  intro k _
  rw [show (-3 / ((k : ℝ) + 1)) * (k : ℝ) +
      (4 * (k : ℝ) + 3) / ((k : ℝ) + 1) =
        ((k : ℝ) + 3) / ((k : ℝ) + 1) by
          field_simp
          ring]
  positivity

private lemma coeff_zero_ternaryRunPolynomial_succ (n : ℕ) :
    (ternaryRunPolynomial (n + 1)).coeff 0 =
      (-(n : ℝ) / ((n : ℝ) + 1)) * (ternaryRunPolynomial n).coeff 0 := by
  rw [ternaryRunPolynomial_succ]
  simp

private lemma coeff_succ_ternaryRunPolynomial_succ (n k : ℕ) :
    (ternaryRunPolynomial (n + 1)).coeff (k + 1) =
      ((3 * ((k : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) + 1)) *
          (ternaryRunPolynomial n).coeff (k + 1) +
        ((4 * (n : ℝ) + 3 - 3 * (k : ℝ)) / ((n : ℝ) + 1)) *
          (ternaryRunPolynomial n).coeff k := by
  rw [ternaryRunPolynomial_succ,
    Polynomial.coeff_quadratic_derivative_add_linear_mul_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem ternaryRunPolynomial_two :
    ternaryRunPolynomial 2 = C 3 * X + C 6 * X ^ 2 := by
  ext k
  cases k with
  | zero =>
      rw [coeff_zero_ternaryRunPolynomial_succ]
      norm_num [ternaryRunPolynomial_one]
  | succ k =>
      rw [coeff_succ_ternaryRunPolynomial_succ, ternaryRunPolynomial_one]
      by_cases hk0 : k = 0
      · subst k
        norm_num [Polynomial.coeff_X]
      by_cases hk1 : k = 1
      · subst k
        norm_num [Polynomial.coeff_X]
      have hk1' : 1 ≠ k := Ne.symm hk1
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, hk0, hk1, hk1']

theorem ternaryRunPolynomial_three :
    ternaryRunPolynomial 3 = C 1 * X + C 16 * X ^ 2 + C 10 * X ^ 3 := by
  ext k
  cases k with
  | zero =>
      rw [coeff_zero_ternaryRunPolynomial_succ]
      norm_num [ternaryRunPolynomial_two]
  | succ k =>
      rw [coeff_succ_ternaryRunPolynomial_succ, ternaryRunPolynomial_two]
      by_cases hk0 : k = 0
      · subst k
        norm_num [Polynomial.coeff_X]
      by_cases hk1 : k = 1
      · subst k
        norm_num [Polynomial.coeff_X]
      by_cases hk2 : k = 2
      · subst k
        norm_num [Polynomial.coeff_X]
      have hk1' : 1 ≠ k := Ne.symm hk1
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow, hk0, hk1, hk1', hk2]

/-- Coefficients are nonnegative, and coefficients strictly below one third
of the rank vanish. -/
theorem ternaryRunPolynomial_coeff_nonneg_and_support (n k : ℕ) :
    0 ≤ (ternaryRunPolynomial n).coeff k ∧
      (3 * k < n → (ternaryRunPolynomial n).coeff k = 0) := by
  induction n generalizing k with
  | zero =>
      rw [ternaryRunPolynomial_zero, Polynomial.coeff_one]
      exact ⟨by split_ifs <;> norm_num, fun h => by lia⟩
  | succ n ih =>
      cases k with
      | zero =>
          have hzero : (ternaryRunPolynomial (n + 1)).coeff 0 = 0 := by
            rw [coeff_zero_ternaryRunPolynomial_succ]
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · simp
            · rw [(ih 0).2 (by lia), mul_zero]
          exact ⟨hzero.ge, fun _ => hzero⟩
      | succ k =>
          rw [coeff_succ_ternaryRunPolynomial_succ]
          obtain ⟨a0, a1⟩ := ih (k + 1)
          obtain ⟨b0, b1⟩ := ih k
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hz1 : 3 * (k + 1) ≤ n →
              ((3 * ((k : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) + 1)) *
                (ternaryRunPolynomial n).coeff (k + 1) = 0 := by
            intro h
            rcases h.lt_or_eq with h | h
            · rw [a1 h, mul_zero]
            · have : 3 * ((k : ℝ) + 1) = n := by exact_mod_cast h
              rw [this, sub_self, zero_div, zero_mul]
          refine ⟨add_nonneg ?_ ?_, fun h => ?_⟩
          · by_cases h : 3 * (k + 1) ≤ n
            · rw [hz1 h]
            · have : (n : ℝ) ≤ 3 * ((k : ℝ) + 1) := by
                exact_mod_cast (by lia : n ≤ 3 * (k + 1))
              exact mul_nonneg (div_nonneg (by linarith) hn.le) a0
          · by_cases h : n < k
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
                (by rwa [natDegree_ternaryRunPolynomial]), mul_zero]
            · have : 3 * (k : ℝ) ≤ 4 * (n : ℝ) + 3 := by
                exact_mod_cast (by lia : 3 * k ≤ 4 * n + 3)
              exact mul_nonneg (div_nonneg (by linarith) hn.le) b0
          · rw [hz1 (by lia), b1 (by lia), mul_zero, add_zero]

/-- Every ternary-run recurrence polynomial has nonnegative coefficients. -/
theorem ternaryRunPolynomial_hasNonnegCoeffs (n : ℕ) :
    HasNonnegCoeffs (ternaryRunPolynomial n) :=
  fun k => (ternaryRunPolynomial_coeff_nonneg_and_support n k).1

end RealRooted.Applications.EulerianVariations
