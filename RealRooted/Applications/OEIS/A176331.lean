/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Legendre.CubicBinomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
import RealRooted.Legendre.Cubic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# The binomial model for OEIS A176331

We identify the coefficient formula used by the downstream proofs repository
with the alternating binomial-section model of Theorem 1 in the unpublished
manuscript `short-proofs/A176331/REPORT.md`, with the referee's normalizations.

The downstream declarations `A176331_eq_core` and
`A176331Core.A176331_eq_formulaModel` identify the four-lag recurrence with
this formula. This file does not repeat that recurrence-identification proof.
See RealRooted issue #2238 for its separate generating-function replacement.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Applications.OEIS.A176331

/-- The binomial coefficient formula defining OEIS A176331. -/
def coefficient (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1),
    (-1 : ℝ) ^ (n - j) * (Nat.choose j (n - k) : ℝ) * Nat.choose j k

/-- The literal binomial row model used in the downstream A176331 proof. -/
def polynomial (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), monomial k (coefficient n k)

/-- The coefficients of the row inside its degree box. -/
theorem coeff_polynomial (n k : ℕ) (hk : k ≤ n) :
    (polynomial n).coeff k = coefficient n k := by
  simp [polynomial, coeff_monomial, Finsupp.single_apply, hk]

/-- Coefficients above the row index vanish. -/
theorem coeff_polynomial_eq_zero (n k : ℕ) (hk : n < k) :
    (polynomial n).coeff k = 0 := by
  simp [polynomial, coeff_monomial, Finsupp.single_apply, hk.not_ge]

/-- Reversing the finite index identifies the literal A176331 model with the
constant-one specialization of the weighted binomial sections. -/
theorem polynomial_eq_weighted (n : ℕ) :
    polynomial n = LegendrePerturbation.polynomial n (fun _ => 1) := by
  ext k
  by_cases hk : k ≤ n
  · rw [coeff_polynomial n k hk, LegendrePerturbation.coeff_polynomial n k _ hk]
    rw [coefficient, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := mem_range.mp hj; lia
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjn, mul_one]
    ring
  · rw [coeff_polynomial_eq_zero n k (by lia)]
    exact (coeff_eq_zero_of_natDegree_lt
      ((LegendrePerturbation.natDegree_polynomial_le n _).trans_lt (by lia))).symm

/-- Every literal A176331 row has the expected degree. -/
theorem natDegree_polynomial (n : ℕ) : (polynomial n).natDegree = n := by
  rw [polynomial_eq_weighted]
  exact LegendrePerturbation.natDegree_polynomial n (by norm_num)

/-- The literal A176331 binomial rows are monic. -/
theorem monic_polynomial (n : ℕ) : (polynomial n).Monic := by
  rw [polynomial_eq_weighted]
  exact LegendrePerturbation.monic_polynomial n rfl

/-- The constant coefficient of every literal A176331 row is one. -/
theorem coeff_polynomial_zero (n : ℕ) : (polynomial n).coeff 0 = 1 := by
  rw [polynomial_eq_weighted, LegendrePerturbation.coeff_polynomial_zero]

/-- Every literal A176331 binomial row is nonzero. -/
theorem polynomial_ne_zero (n : ℕ) : polynomial n ≠ 0 :=
  (monic_polynomial n).ne_zero

/-- Every A176331 row has exactly `n` distinct strictly negative real roots. -/
theorem polynomial_roots (n : ℕ) :
    (polynomial n).natDegree = n ∧ (polynomial n).Splits ∧
      (polynomial n).roots.Nodup ∧ (polynomial n).roots.card = n ∧
      ∀ x, (polynomial n).IsRoot x → x < 0 := by
  rw [polynomial_eq_weighted]
  exact LegendrePerturbation.polynomial_roots n (q := 1) (by norm_num) le_rfl
    rfl rfl (by norm_num) (by intro j _; norm_num)

/-- Every literal A176331 binomial row splits over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits :=
  (polynomial_roots n).2.1

/-- Splitness in the literal formula-model form used by the downstream proof.
After the existing recurrence-identification rewrites, this theorem is a direct call. -/
theorem formula_splits (n : ℕ) :
    (∑ k ∈ range (n + 1), monomial k
      (∑ j ∈ range (n + 1),
        (-1 : ℝ) ^ (n - j) * (Nat.choose j (n - k) : ℝ) * Nat.choose j k)).Splits :=
  polynomial_splits n

end RealRooted.Applications.OEIS.A176331
