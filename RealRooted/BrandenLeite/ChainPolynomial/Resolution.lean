module

public import RealRooted.BrandenLeite.ChainPolynomial.Algebra
public import RealRooted.BrandenLeite.Resolvable

/-!
# Resolution algebra for chain polynomials

This module bridges generic resolvability data to the chain-polynomial
subdivision operator.  The interlacing induction is deliberately separate.
-/

public section

open Polynomial BigOperators

noncomputable section

namespace RealRooted.BrandenLeite

/-- The subdivision recursion written in terms of one resolving row. -/
theorem chainPolynomial_succ_eq_resolution_sum
    {S : Type*} [CommRing S] [LE S]
    {R : LowerTriangularMatrix S} (resolution : Resolution R) (n : ℕ) :
    chainPolynomial R (n + 1) =
      X * ∑ j ∈ Finset.range (n + 1),
        C (resolution.lambda n j) *
          subdivisionOperator R (resolution.polynomial n j) := by
  have h := subdivisionOperator_X_pow_succ_eq resolution.lowerUnitriangular n
  rw [resolution.rowPolynomial_eq_pow_add_sum, add_sub_cancel_left, map_sum] at h
  simp only [subdivisionOperator_C_mul] at h
  rw [← h]
  simp

/-- The exact generated-family bridge used in the chain-polynomial induction. -/
theorem subdivisionOperator_resolution_recurrence
    {S : Type*} [CommRing S] [LE S]
    {R : LowerTriangularMatrix S} (resolution : Resolution R)
    {n k : ℕ} (hk : k ≤ n + 1) :
    subdivisionOperator R (resolution.polynomial (n + 1) k) =
      X * ∑ j ∈ Finset.range k,
          C (resolution.lambda n j) *
            subdivisionOperator R (resolution.polynomial n j) +
        (1 + X) * ∑ j ∈ Finset.Ico k (n + 1),
          C (resolution.lambda n j) *
            subdivisionOperator R (resolution.polynomial n j) := by
  rw [resolution.polynomial_eq_pow_add_sum hk, map_add, subdivisionOperator_X_pow, map_sum,
    chainPolynomial_succ_eq_resolution_sum resolution,
    ← Finset.sum_range_add_sum_Ico _ hk]
  simp only [subdivisionOperator_C_mul]
  ring

end RealRooted.BrandenLeite
