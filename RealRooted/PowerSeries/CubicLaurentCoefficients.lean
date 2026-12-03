/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # Coefficients in commuting polynomial and Laurent variables

These coefficient identities are used in the Laurent logarithm proof of
A114580 (RealRooted issue #2231).
-/

public section

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The coefficient of `u⁻¹` in `(1+u⁻¹)^r u^m` is a binomial coefficient. -/
theorem coeff_one_add_T_neg_pow_mul_T (r m : ℕ) :
    (((1 + T (-1)) ^ r * T m : LaurentPolynomial R).coeff (-1)) =
      (r.choose (m + 1) : R) := by
  have he : (1 + T (-1) : LaurentPolynomial R) ^ r =
      invert (Polynomial.toLaurent ((1 + Polynomial.X : Polynomial R) ^ r)) := by
    simp
  rw [he, T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, invert_apply]
  rw [show -(-1 + -(m : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [coeff_toLaurent]
  exact (Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective
    _ (m + 1)).trans (Polynomial.coeff_one_add_X_pow R r (m + 1))

/-- Swapping a polynomial variable with a Laurent variable swaps their coefficient indices. -/
theorem coeff_coeff_commRingEquiv (p : Polynomial (LaurentPolynomial R)) (i : ℕ) (j : ℤ) :
    ((AddMonoidAlgebra.commRingEquiv p : LaurentPolynomial (Polynomial R)).coeff j).coeff i =
      (p.coeff i).coeff j := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | single n a =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [AddMonoidAlgebra.single_add, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ha, hb]
    | single k a =>
      rw [AddMonoidAlgebra.commRingEquiv_single_single]
      by_cases hn : n = i <;> by_cases hk : k = j <;>
        simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hn, hk,
          ite_true, ite_false, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end LaurentPolynomial
