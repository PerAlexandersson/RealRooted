module

import RealRooted.CoefficientRow.Narayana
import RealRooted.CoefficientRow.Stirling
import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for coefficient formulas in the `structural` row route

Rows `∑ k ∈ Finset.range (n + 1), monomial k (a k)` with binomial, Narayana and Stirling
coefficients, products, powers, convolutions and descending weights.  Then rows from the OEIS, and
rows that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

example (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C ((Nat.choose n k : ℝ) * 5) * X ^ k).Splits := by
  rr_row_splits

example (n : ℕ) : (∑ k ∈ Finset.range (n + 1),
    monomial k (3 * (Nat.stirlingSecond n k : ℝ) * 2 ^ k)).Splits := by
  rr_row_splits

example (n : ℕ) : (∑ k ∈ Finset.range (n + 1),
    monomial k ((k.factorial : ℝ) * Nat.stirlingSecond n k)).Splits := by
  rr_row_splits

example (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), monomial k ((Nat.choose n k : ℝ) ^ 3)).Splits := by
  rr_row_splits

example (n : ℕ) : (∑ k ∈ Finset.range (n + 1), monomial k
    (∑ j ∈ Finset.Icc k n, (Nat.choose n j : ℝ) * Nat.stirlingSecond j k)).Splits := by
  rr_row_splits

example (n : ℕ) : (∑ k ∈ Finset.range (n + 1),
    monomial k (((n + 2 - k : ℕ) : ℝ) * Nat.choose n k)).Splits := by
  rr_row_splits

/-! Rows from the OEIS. -/

-- A090181: Narayana numbers, defined by cases on the row index.
private def a090181Coeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (Nat.choose n k : ℝ) * Nat.choose (n + 1) k / ((k : ℝ) + 1)

private def a090181 (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (a090181Coeff n k)

example (n : ℕ) : (a090181 n).Splits := by
  rr_row_splits

-- A090683: A Hadamard product of a binomial and a Stirling row.
private def a090683 (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k ((Nat.choose n k : ℝ) * (Nat.stirlingSecond n k : ℝ))

example (n : ℕ) : (a090683 n).Splits := by
  rr_row_splits

-- A202750: The fourth Hadamard power of a binomial row.
example (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C ((Nat.choose n k : ℝ) ^ 4) * X ^ k).Splits := by
  rr_row_splits

-- A253180: A scaled Touchard row.
private def a253180 (m : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ((catalan m * Nat.stirlingSecond m k : ℕ) : ℝ) * X ^ k

example (m : ℕ) : (a253180 m).Splits := by
  rr_row_splits

/-! Rows that must be rejected: `1 + X + ⋯ + X ^ n`, and a formula without a model. -/

example : True := by
  fail_if_success
    have : ∀ n, (∑ k ∈ Finset.range (n + 1), monomial k (1 : ℝ)).Splits := by
      rr_row_splits (via := structural)
  fail_if_success
    have : (∑ k ∈ Finset.range 3, monomial k (1 : ℝ)).Splits := by
      rr_row_splits (via := structural)
  fail_if_success
    have : ∀ n, (∑ k ∈ Finset.range (n + 1),
        monomial k ((Nat.choose n k : ℝ) ^ 2 + 1)).Splits := by
      rr_row_splits (via := structural)
  trivial
