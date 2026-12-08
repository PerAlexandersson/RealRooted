/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.FibonacciLaurentCoefficients
public import RealRooted.PowerSeries.FibonacciLaurentRows
import Mathlib.Tactic

/-!
# Real-rootedness of the Fibonacci Laurent family

Theorem 1 of the unpublished, refereed short proof of A114690: every
positive time coefficient of `H=(1+H)(ht+t²(1+xH))` is PF for `h ≥ 0`.
For `h > 0`, its constant coefficient is positive and all roots are negative.
We reuse the general Laurent identity already formalized for A114580.
-/

public section

namespace RealRooted.FibonacciLaurent

open PowerSeries

/-- The coefficient of time degree `n+1` is the finite binomial row. -/
theorem coeff_generatingFunction_succ (h : ℝ) (n : ℕ) :
    coeff (n + 1) (generatingFunction h) = row h n := by
  ext k
  rw [coeff_coeff_generatingFunction h (by lia : n + 1 ≠ 0), coeff_row, rowCoefficient]
  congr 2

/-- Every solution of the fixed-point equation has the stated finite coefficients. -/
theorem coeff_succ_of_fixedPoint {h : ℝ} {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    (n : ℕ) : coeff (n + 1) H = row h n := by
  rw [eq_generatingFunction hH, coeff_generatingFunction_succ]

/-- The full nonnegative-parameter theorem, allowing zero rows at the boundary. -/
theorem coeff_isPF_of_fixedPoint {h : ℝ} (hh : 0 ≤ h) {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : IsPFPolynomial (coeff N H) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [coeff_succ_of_fixedPoint hH]
  exact row_isPF hh n

/-- Positive horizontal weight gives the quantitative constant-coefficient bound. -/
theorem pow_le_coeff_zero_of_fixedPoint {h : ℝ} (hh : 0 ≤ h)
    {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : h ^ N ≤ (coeff N H).coeff 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [coeff_succ_of_fixedPoint hH]
  exact pow_le_coeff_zero_row hh n

/-- With positive horizontal weight, every positive time coefficient is nonzero and splits. -/
theorem coeff_ne_zero_and_splits_of_fixedPoint {h : ℝ} (hh : 0 < h)
    {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : coeff N H ≠ 0 ∧ (coeff N H).Splits := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [coeff_succ_of_fixedPoint hH]
  exact row_ne_zero_and_splits hh n

/-- With positive horizontal weight, all zeros of every positive time coefficient are negative. -/
theorem roots_coeff_neg_of_fixedPoint {h : ℝ} (hh : 0 < h)
    {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : ∀ r ∈ (coeff N H).roots, r < 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [coeff_succ_of_fixedPoint hH]
  exact roots_row_neg hh n

/-- The positive-weight coefficient of time degree `N` has degree `⌊(N-1)/2⌋`. -/
theorem natDegree_coeff_of_fixedPoint {h : ℝ} (hh : 0 < h)
    {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : (coeff N H).natDegree = (N - 1) / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [coeff_succ_of_fixedPoint hH, natDegree_row hh, Nat.succ_sub_one]

/-- The positive-weight coefficient has `⌊(N-1)/2⌋` roots, counted with multiplicity. -/
theorem card_roots_coeff_of_fixedPoint {h : ℝ} (hh : 0 < h)
    {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H)))
    {N : ℕ} (hN : N ≠ 0) : (coeff N H).roots.card = (N - 1) / 2 := by
  rw [← (coeff_ne_zero_and_splits_of_fixedPoint hh hH hN).2.natDegree_eq_card_roots,
    natDegree_coeff_of_fixedPoint hh hH hN]

end RealRooted.FibonacciLaurent
