/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.FibonacciLaurentTransform
import RealRooted.CombinatorialExamples.PathPowerClique
import RealRooted.PFPolynomial.Closure
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# The PF rows of the Fibonacci Laurent kernel

The finite binomial formula in the unpublished, refereed short proof of
A114690 is PF for every nonnegative horizontal-step weight. We use the
existing path-power Fibonacci polynomials and rank-two matching theorem.
-/

@[expose] public section

noncomputable section

namespace RealRooted.FibonacciLaurent

open _root_.Polynomial

/-- The coefficient sum for time degree `n+1` in the weak-ascent Motzkin series. -/
def rowCoefficient (h : ℝ) (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range ((n + 1) / 2 + 1),
    ((n + 1 - j).choose j : ℝ) * h ^ (n + 1 - 2 * j) *
      (j.choose k : ℝ) * ((n - j).choose k : ℝ)) / (k + 1 : ℝ)

/-- The row of time degree `n+1` given by the Laurent coefficient formula. -/
def row (h : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (rowCoefficient h n k)

/-- Every coefficient of the row is given by the finite binomial formula. -/
theorem coeff_row (h : ℝ) (n k : ℕ) : (row h n).coeff k = rowCoefficient h n k := by
  simp only [row, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    apply (div_eq_zero_iff).mpr
    left
    apply Finset.sum_eq_zero
    intro j _
    rw [Nat.choose_eq_zero_of_lt (by lia : n - j < k), Nat.cast_zero, mul_zero]

/-- Coefficients depend continuously on the horizontal-step weight. -/
theorem continuous_coeff_row (n k : ℕ) : Continuous fun h : ℝ => (row h n).coeff k := by
  simp only [coeff_row, rowCoefficient]
  fun_prop

private theorem degree_fibonacciInput (h : ℝ) (n : ℕ) :
    ((pathPowerCliquePolynomial 2 (n + 1)).comp (C ((h ^ 2)⁻¹) * X)).natDegree ≤
      (n + 1) / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [comp_C_mul_X_coeff, coeff_pathPowerCliquePolynomial]
  rw [Nat.choose_eq_zero_of_lt (by simp only [Nat.reduceSub, one_mul]; lia),
    Nat.cast_zero, zero_mul]

private theorem row_eq_binomialTransform {h : ℝ} (hh : 0 < h) (n : ℕ) :
    row h n = C (h ^ (n + 1)) * binomialTransform n
      ((pathPowerCliquePolynomial 2 (n + 1)).comp (C ((h ^ 2)⁻¹) * X)) := by
  ext k
  rw [coeff_row, coeff_C_mul,
    coeff_binomialTransform_of_natDegree_le _ _ (degree_fibonacciInput h n), rowCoefficient,
    ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [comp_C_mul_X_coeff, coeff_pathPowerCliquePolynomial]
  simp only [Nat.reduceSub, one_mul]
  have hjN : 2 * j ≤ n + 1 := by have := Finset.mem_range.mp hj; lia
  have he : h ^ (n + 1) * ((h ^ 2)⁻¹) ^ j = h ^ (n + 1 - 2 * j) := by
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv]
    exact (pow_sub₀ h hh.ne' hjN).symm
  linear_combination -((n + 1 - j).choose j : ℝ) *
    (j.choose k : ℝ) * ((n - j).choose k : ℝ) * he

private theorem row_isPF_of_pos {h : ℝ} (hh : 0 < h) (n : ℕ) :
    IsPFPolynomial (row h n) := by
  rw [row_eq_binomialTransform hh]
  apply IsPFPolynomial.const_mul (pow_pos hh _)
  apply binomialTransform_isPF
  · simpa only [map_zero, add_zero] using
      (isPFPolynomial_pathPowerCliquePolynomial 2 (n + 1)).comp_C_mul_X_add_C
        (inv_pos.mpr (sq_pos_of_pos hh)) (show (0 : ℝ) ≤ 0 from le_rfl)
  · rw [comp_C_mul_X_coeff, pow_zero, mul_one, pathPowerCliquePolynomial_coeff_zero]
  · exact (degree_fibonacciInput h n).trans (by lia)

/-- Every row is PF for every nonnegative horizontal-step weight, including zero. -/
theorem row_isPF {h : ℝ} (hh : 0 ≤ h) (n : ℕ) : IsPFPolynomial (row h n) := by
  have hc := isClosed_isPFPolynomial (fun h : ℝ => row h n) (continuous_coeff_row n)
  have hs : Set.Ioi (0 : ℝ) ⊆ {h : ℝ | IsPFPolynomial (row h n)} := by
    intro h hh
    exact row_isPF_of_pos hh n
  have hcl := closure_minimal hs hc
  rw [closure_Ioi] at hcl
  exact hcl hh

/-- The constant coefficient is at least the contribution of the all-horizontal path. -/
theorem pow_le_coeff_zero_row {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h ^ (n + 1) ≤ (row h n).coeff 0 := by
  rw [coeff_row, rowCoefficient]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero, zero_add, div_one]
  have hs := Finset.single_le_sum (f := fun j =>
    ((n + 1 - j).choose j : ℝ) * h ^ (n + 1 - 2 * j))
    (s := Finset.range ((n + 1) / 2 + 1)) (a := 0)
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh _)) (by simp)
  simpa only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    mul_zero] using hs

/-- For positive horizontal weight every row is nonzero and real-rooted. -/
theorem row_ne_zero_and_splits {h : ℝ} (hh : 0 < h) (n : ℕ) :
    row h n ≠ 0 ∧ (row h n).Splits := by
  have hc : 0 < (row h n).coeff 0 :=
    (pow_pos hh _).trans_le (pow_le_coeff_zero_row hh.le n)
  exact ⟨fun hz => by rw [hz, coeff_zero] at hc; exact (lt_irrefl 0) hc,
    (row_isPF hh.le n).splits⟩

/-- With positive horizontal weight, every root is strictly negative. -/
theorem roots_row_neg {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∀ r ∈ (row h n).roots, r < 0 := by
  apply roots_neg_of_hasNonnegCoeffs_of_coeff_zero_ne (row_isPF hh.le n).hasNonnegCoeffs
  exact ne_of_gt ((pow_pos hh _).trans_le (pow_le_coeff_zero_row hh.le n))

/-- The time-`n+1` row has degree at most `⌊n/2⌋`, for every real weight. -/
theorem natDegree_row_le (h : ℝ) (n : ℕ) : (row h n).natDegree ≤ n / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_row, rowCoefficient]
  have hs : ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
      ((n + 1 - j).choose j : ℝ) * h ^ (n + 1 - 2 * j) *
        (j.choose k : ℝ) * ((n - j).choose k : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j < k
    · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, zero_mul]
    · rw [Nat.choose_eq_zero_of_lt (by lia : n - j < k), Nat.cast_zero, mul_zero]
  rw [hs, zero_div]

/-- With positive horizontal weight the degree bound is attained. -/
theorem natDegree_row {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (row h n).natDegree = n / 2 := by
  apply Nat.le_antisymm (natDegree_row_le h n)
  apply le_natDegree_of_ne_zero
  apply ne_of_gt
  rw [coeff_row, rowCoefficient]
  apply div_pos _ (by positivity)
  apply Finset.sum_pos'
  · intro j _
    positivity
  · refine ⟨n / 2, Finset.mem_range.mpr (by lia), ?_⟩
    have hfirst : 0 < ((n + 1 - n / 2).choose (n / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by lia : n / 2 ≤ n + 1 - n / 2)
    have hlast : 0 < ((n - n / 2).choose (n / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by lia : n / 2 ≤ n - n / 2)
    have hself : 0 < ((n / 2).choose (n / 2) : ℝ) := by simp
    positivity

/-- Counting roots with multiplicity, a positive-weight time-`n+1` row has `⌊n/2⌋` roots. -/
theorem card_roots_row {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (row h n).roots.card = n / 2 := by
  rw [← (row_ne_zero_and_splits hh n).2.natDegree_eq_card_roots, natDegree_row hh]

end RealRooted.FibonacciLaurent
