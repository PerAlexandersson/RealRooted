module

public import RealRooted.CoefficientDominance.Symmetric.Finite
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial coefficients of elementary-symmetric generating products
-/

public section

namespace RealRooted.CoefficientDominance.Symmetric

open Finset

variable {K : Type*} [CommSemiring K]

/-- The coefficients of `∏ (1 + x i X)` are the finite elementary symmetric
functions of the entries. -/
theorem coeff_prod_one_add (x : ℕ → K) (n j : ℕ) :
    (∏ i ∈ range n, (1 + Polynomial.C (x i) * Polynomial.X)).coeff j = esym x n j := by
  induction n generalizing j with
  | zero =>
      cases j <;> simp [esym_eq_sum, Polynomial.coeff_one,
        Finset.powersetCard_eq_empty.2 (Finset.card_empty ▸ Nat.succ_pos _)]
  | succ n ih =>
      rw [Finset.prod_range_succ, mul_add, mul_one, mul_left_comm, Polynomial.coeff_add,
        Polynomial.coeff_C_mul]
      cases j with
      | zero => simp [ih]
      | succ i => rw [Polynomial.coeff_mul_X, ih, ih, esym_succ]

end RealRooted.CoefficientDominance.Symmetric
