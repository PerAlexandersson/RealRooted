module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.ComputeDegree
import RealRooted.QuadraticRoot

/-!
# Growing powers with hypergeometric constants

This file treats rows `c n * B * y ^ n * G n`, where consecutive constants `c n` have a
prescribed ratio and every cofactor `G n` splits.  Only the ratios of the constants occur, so the
constants themselves may grow as polynomials of any degree, or faster.

* `RealRooted.HypergeometricPower.eq_row_of_step`: seeds and one local step identity, for an
  arbitrary common factor, identify every row of a sequence with the closed form.
* `RealRooted.HypergeometricPower.splits_of_step`: consequently every row splits as soon as the
  base, the growing factor and each cofactor split.
* `linear_splits` and `quadratic_splits`: the two standard cofactor shapes.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowHypergeometricPower.lean`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.HypergeometricPower

/-- The closed-form row `C (scalar * ∏ j < n, ratio j) * base * y ^ n * cofactor n`; the constant
is given by its successive ratios. -/
def row (scalar : ℝ) (base y : ℝ[X]) (ratio : ℕ → ℝ) (cofactor : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  C (scalar * ∏ j ∈ Finset.range n, ratio j) * base * y ^ n * cofactor n

/-- One local identity of order `order`, for an arbitrary common factor `u * B`, together with the
first `order` rows, identifies every row with the closed form. -/
theorem eq_row_of_step {P : ℕ → ℝ[X]} (order : ℕ) (scalar : ℝ) (base y : ℝ[X])
    (ratio : ℕ → ℝ) (cofactor : ℕ → ℝ[X])
    (hseed : ∀ i < order, P i = row scalar base y ratio cofactor i)
    (hstep : ∀ (n : ℕ) (u : ℝ) (B : ℝ[X]),
      (∀ i < order, P (n + i) =
        C (u * ∏ j ∈ Finset.range i, ratio (n + j)) * B * y ^ i * cofactor (n + i)) →
      P (n + order) =
        C (u * ∏ j ∈ Finset.range order, ratio (n + j)) * B * y ^ order * cofactor (n + order))
    (n : ℕ) : P n = row scalar base y ratio cofactor n := by
  have split (m i : ℕ) : row scalar base y ratio cofactor (m + i) =
      C ((scalar * ∏ j ∈ Finset.range m, ratio j) * ∏ j ∈ Finset.range i, ratio (m + j)) *
        (base * y ^ m) * y ^ i * cofactor (m + i) := by
    rw [row, Finset.prod_range_add, pow_add, ← mul_assoc scalar]
    ring
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hn : n < order
      · exact hseed n hn
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hn)
        rw [split]
        apply hstep
        intro i hi
        rw [ih (m + i) (by lia), split]

/-- Splitting of every row needs only the base, the growing factor and each cofactor to split,
given the seeds and the local step identity of `eq_row_of_step`. -/
theorem splits_of_step {P : ℕ → ℝ[X]} (order : ℕ) (scalar : ℝ) (base y : ℝ[X])
    (ratio : ℕ → ℝ) (cofactor : ℕ → ℝ[X])
    (hbase : base.Splits) (hy : y.Splits) (hcofactor : ∀ n, (cofactor n).Splits)
    (hseed : ∀ i < order, P i = row scalar base y ratio cofactor i)
    (hstep : ∀ (n : ℕ) (u : ℝ) (B : ℝ[X]),
      (∀ i < order, P (n + i) =
        C (u * ∏ j ∈ Finset.range i, ratio (n + j)) * B * y ^ i * cofactor (n + i)) →
      P (n + order) =
        C (u * ∏ j ∈ Finset.range order, ratio (n + j)) * B * y ^ order * cofactor (n + order))
    (n : ℕ) : (P n).Splits := by
  rw [eq_row_of_step order scalar base y ratio cofactor hseed hstep n, row]
  exact (((Splits.C _).mul hbase).mul (hy.pow n)).mul (hcofactor n)

/-- Cofactors of degree at most one always split. -/
theorem linear_splits (a b : ℕ → ℝ) (n : ℕ) : (C (a n) * X + C (b n)).Splits :=
  Splits.of_natDegree_le_one (by compute_degree)

/-- Monic quadratic cofactors split when a nonnegative function gives every discriminant. -/
theorem quadratic_splits (a b d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hdiscriminant : ∀ n, a n ^ 2 - 4 * b n = d n) (n : ℕ) :
    (X ^ 2 + C (a n) * X + C (b n)).Splits := by
  refine splits_of_natDegree_eq_two_of_discrim_nonneg (by compute_degree!) ?_
  have h := hd n
  rw [← hdiscriminant n] at h
  simpa [discrim, coeff_X, coeff_C] using h

end RealRooted.HypergeometricPower
