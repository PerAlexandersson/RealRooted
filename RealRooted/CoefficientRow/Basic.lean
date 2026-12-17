module

public import RealRooted.EulerOperator.Polar
public import RealRooted.GarloffWagner.SchurProductPF
public import RealRooted.Hadamard.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.Coeff

/-!
# Polynomials given by a coefficient formula

Identities and splitting criteria for rows `∑ k ∈ Finset.range N, monomial k (a k)`:

* `sum_range_monomial_eq_of_coeff`: such a row equals a polynomial `q` of degree at most `n` whose
  coefficients agree with `a` up to `n`;
* `sum_range_monomial_mul_eq_hadamardProduct`: a product of coefficient formulas is a Hadamard
  product of rows;
* `splits_sum_range_monomial_succ`, `splits_sum_range_monomial_of_apply_zero`: dropping or adding a
  vanishing constant coefficient preserves splitting;
* `splits_sum_range_monomial_polar`: a descending weight `D - k` is the polar derivative
  `polarTheta D`, which preserves splitting in its degree box.

Ported from `sqrt-of-2/real-rooted-oeis-proofs`, files
`ProofsOeis/Tactic/SplitsCoefficients.lean`, `SplitsCoefficientClosure.lean` and
`SplitsPolar.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A coefficient row equals a polynomial of degree at most `n` with the same coefficients. -/
theorem sum_range_monomial_eq_of_coeff (n : ℕ) (a : ℕ → ℝ) (q : ℝ[X])
    (hd : q.natDegree ≤ n) (ha : ∀ k ≤ n, a k = q.coeff k) :
    (∑ k ∈ Finset.range (n + 1), monomial k (a k)) = q := by
  ext k
  rw [coeff_sum_range_monomial]
  by_cases hk : k ≤ n
  · rw [ite_eq_left (by lia)]
    exact ha k hk
  · rw [ite_eq_right (by lia)]
    exact (coeff_eq_zero_of_natDegree_lt (by lia)).symm

/-- A product of two coefficient formulas is the Hadamard product of their rows. -/
theorem sum_range_monomial_mul_eq_hadamardProduct (a b : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, monomial k (a k * b k)) =
      hadamardProduct (∑ k ∈ Finset.range N, monomial k (a k))
        (∑ k ∈ Finset.range N, monomial k (b k)) := by
  ext k
  simp only [coeff_hadamardProduct, coeff_sum_range_monomial]
  by_cases hk : k < N <;> simp [hk]

/-- Multiplying the row of the shifted coefficients `a (k + 1)` by `X` restores the row of `a`
when `a 0 = 0`. -/
theorem X_mul_sum_range_monomial_succ (a : ℕ → ℝ) (N : ℕ) (h0 : a 0 = 0) :
    X * (∑ k ∈ Finset.range N, monomial k (a (k + 1))) =
      ∑ k ∈ Finset.range (N + 1), monomial k (a k) := by
  ext k
  cases k with
  | zero =>
      rw [coeff_X_mul_zero, coeff_sum_range_monomial]
      simp [h0]
  | succ k =>
      rw [coeff_X_mul, coeff_sum_range_monomial, coeff_sum_range_monomial]
      simp only [Nat.succ_lt_succ_iff]

/-- The row of the shifted coefficients `a (k + 1)` splits when the row of `a` splits and
`a 0 = 0`. -/
theorem splits_sum_range_monomial_succ (a : ℕ → ℝ) (N : ℕ) (h0 : a 0 = 0)
    (h : (∑ k ∈ Finset.range (N + 1), monomial k (a k)).Splits) :
    (∑ k ∈ Finset.range N, monomial k (a (k + 1))).Splits := by
  rw [← X_mul_sum_range_monomial_succ a N h0] at h
  simpa using h

/-- The row of `a` splits when `a 0 = 0` and the row of the shifted coefficients splits. -/
theorem splits_sum_range_monomial_of_apply_zero (a : ℕ → ℝ) (N : ℕ) (h0 : a 0 = 0)
    (h : (∑ k ∈ Finset.range N, monomial k (a (k + 1))).Splits) :
    (∑ k ∈ Finset.range (N + 1), monomial k (a k)).Splits := by
  rw [← X_mul_sum_range_monomial_succ a N h0]
  exact Polynomial.Splits.X.mul h

/-- A descending coefficient weight `D - k` is the polar derivative `polarTheta D` within the
degree box `N ≤ D + 1`. -/
theorem sum_range_monomial_polar (a : ℕ → ℝ) (N D : ℕ) (hD : N ≤ D + 1) :
    (∑ k ∈ Finset.range N, monomial k (((D - k : ℕ) : ℝ) * a k)) =
      polarTheta D (∑ k ∈ Finset.range N, monomial k (a k)) := by
  ext k
  rw [coeff_sum_range_monomial, coeff_polarTheta, coeff_sum_range_monomial]
  by_cases hk : k < N
  · simp only [ite_eq_left hk, Nat.cast_sub (by lia : k ≤ D)]
  · simp only [ite_eq_right hk, mul_zero]

/-- A descending coefficient weight `D - k` preserves splitting within the degree box
`N ≤ D + 1`. -/
theorem splits_sum_range_monomial_polar (a : ℕ → ℝ) (N D : ℕ) (hD : N ≤ D + 1)
    (h : (∑ k ∈ Finset.range N, monomial k (a k)).Splits) :
    (∑ k ∈ Finset.range N, monomial k (((D - k : ℕ) : ℝ) * a k)).Splits := by
  rw [sum_range_monomial_polar a N D hD]
  apply polarTheta_splits_of_splits h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sum_range_monomial, ite_eq_right (by lia)]

/-- A coefficient row with nonnegative coefficients has nonnegative coefficients. -/
theorem hasNonnegCoeffs_sum_range_monomial (a : ℕ → ℝ) (N : ℕ) (ha : ∀ k, 0 ≤ a k) :
    HasNonnegCoeffs (∑ k ∈ Finset.range N, monomial k (a k)) := by
  intro k
  rw [coeff_sum_range_monomial]
  split_ifs
  · exact ha k
  · exact le_rfl

end RealRooted
