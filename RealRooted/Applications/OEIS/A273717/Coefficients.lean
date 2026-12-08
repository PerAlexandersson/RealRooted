/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import RealRooted.Applications.OEIS.A273717.CubicLaurent
import RealRooted.PowerSeries.FibonacciLaurentCoefficients
import RealRooted.PowerSeries.CubicLaurentCoefficients
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

/-!
# Exact coefficients of the A273717 Catalan branch

We use the checked Laurent logarithm of the Catalan branch and expand its
quadratic time kernel. Parameter extraction selects one time summand; Laurent
extraction then gives the factorial sum in RealRooted issue #2235, equation (2).
This argument does not use a coefficient recurrence or a factorial telescope.
-/

public noncomputable section

namespace RealRooted.A273717

open PowerSeries

/-- The quadratic time kernel, with the parameter outside the Laurent variable. -/
private def logarithmKernel : PowerSeries (Polynomial (LaurentPolynomial ℝ)) :=
  1 - X * (C (Polynomial.C (2 + LaurentPolynomial.T (-1))) +
    C (Polynomial.X * Polynomial.C (1 + LaurentPolynomial.T 1)) * X)

/-- Swapping the two coefficient variables gives the normalized Laurent denominator. -/
private theorem map_logarithmKernel :
    map AddMonoidAlgebra.commRingEquiv.toRingHom logarithmKernel =
      map LaurentPolynomial.C (quadraticLinear (Polynomial.X : Polynomial ℝ)) -
        laurentMonomial (C Polynomial.X * X ^ 2) 1 - laurentMonomial X (-1) := by
  have hT (j : ℤ) :
      AddMonoidAlgebra.commRingEquiv.toRingHom
        (Polynomial.C (LaurentPolynomial.T j : LaurentPolynomial ℝ)) =
          (LaurentPolynomial.T j : LaurentPolynomial (Polynomial ℝ)) := by
    change AddMonoidAlgebra.commRingEquiv
      (AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single j (1 : ℝ))) =
        AddMonoidAlgebra.single j 1
    rw [AddMonoidAlgebra.commRingEquiv_single_single]
    rfl
  have hX : AddMonoidAlgebra.commRingEquiv.toRingHom
      (Polynomial.X : Polynomial (LaurentPolynomial ℝ)) =
        LaurentPolynomial.C (Polynomial.X : Polynomial ℝ) := by
    change AddMonoidAlgebra.commRingEquiv
      (AddMonoidAlgebra.single 1 (AddMonoidAlgebra.single 0 (1 : ℝ))) =
        AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 1 1)
    exact AddMonoidAlgebra.commRingEquiv_single_single _ _ _
  simp only [logarithmKernel, quadraticLinear, laurentMonomial, map_sub, map_mul,
    map_add, map_one, map_ofNat, map_pow, map_C, map_X, hT, hX]
  ring

/-- The normalized Laurent logarithm is `t` times the Catalan generating function. -/
private theorem laurentCoeff_map_logarithmKernel :
    laurentCoeff (-1)
      (map AddMonoidAlgebra.commRingEquiv.toRingHom (-logOf logarithmKernel)) =
        X * generatingFunction (Polynomial.X : Polynomial ℝ) := by
  rw [map_neg, map_logOf _ _ (by simp [logarithmKernel]), map_logarithmKernel]
  exact laurentCoeff_neg_logOf_eq _

/-- A weighted negative Laurent binomial has the usual binomial coefficients. -/
private theorem coeff_two_add_T_neg_pow_mul_T (r j : ℕ) :
    (((2 + LaurentPolynomial.T (-1)) ^ r * LaurentPolynomial.T j :
      LaurentPolynomial ℝ).coeff (-1)) =
      (r.choose (j + 1) : ℝ) * 2 ^ (r - (j + 1)) := by
  have he : (2 + LaurentPolynomial.T (-1) : LaurentPolynomial ℝ) ^ r =
      LaurentPolynomial.invert
        (Polynomial.toLaurent ((Polynomial.X + Polynomial.C 2 : Polynomial ℝ) ^ r)) := by
    simp only [map_pow, map_add, Polynomial.toLaurent_X, 
      LaurentPolynomial.invert_T, map_ofNat]
    ring
  rw [he, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
    LaurentPolynomial.invert_apply]
  rw [show -(-1 + -(j : ℤ)) = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [LaurentPolynomial.coeff_toLaurent]
  change (Finsupp.mapDomain (⇑Nat.castEmbedding)
    ((Polynomial.X + Polynomial.C 2 : Polynomial ℝ) ^ r).coeff)
      (Nat.castEmbedding (j + 1)) = _
  rw [Finsupp.mapDomain_apply_of_injective (Nat.castEmbedding : ℕ ↪ ℤ).injective
    _ (j + 1), Polynomial.coeff_X_add_C_pow]
  ring

/-- The remaining Laurent coefficient is a finite sum of binomial products. -/
private theorem coeff_laurent_binomial (r k : ℕ) :
    (((2 + LaurentPolynomial.T (-1)) ^ r * (1 + LaurentPolynomial.T 1) ^ k :
      LaurentPolynomial ℝ).coeff (-1)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (r.choose (j + 1) : ℝ) * 2 ^ (r - (j + 1)) := by
  rw [add_comm (1 : LaurentPolynomial ℝ),
    add_pow (LaurentPolynomial.T 1 : LaurentPolynomial ℝ) 1 k, Finset.mul_sum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he : (2 + LaurentPolynomial.T (-1) : LaurentPolynomial ℝ) ^ r *
      (LaurentPolynomial.T 1 ^ j * 1 ^ (k - j) * (k.choose j : LaurentPolynomial ℝ)) =
      LaurentPolynomial.C (k.choose j : ℝ) *
        ((2 + LaurentPolynomial.T (-1)) ^ r * LaurentPolynomial.T j) := by
    simp only [one_pow, mul_one, LaurentPolynomial.T_pow, map_natCast]
    ring
  rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul,
    coeff_two_add_T_neg_pow_mul_T, mul_assoc]

/-- Each time summand is a monomial in the parameter. -/
private theorem coeff_logarithmTerm (N m k : ℕ) :
    ((algebraMap ℚ (Polynomial (LaurentPolynomial ℝ)) (1 / (m : ℚ)) *
      (m.choose (N - m) : Polynomial (LaurentPolynomial ℝ)) *
      Polynomial.C (2 + LaurentPolynomial.T (-1)) ^ (m - (N - m)) *
      (Polynomial.X * Polynomial.C (1 + LaurentPolynomial.T 1)) ^ (N - m)).coeff k) =
      if k = N - m then
        LaurentPolynomial.C ((1 / (m : ℝ)) * (m.choose (N - m) : ℝ)) *
          ((2 + LaurentPolynomial.T (-1)) ^ (m - (N - m)) *
            (1 + LaurentPolynomial.T 1) ^ (N - m)) else 0 := by
  have he : algebraMap ℚ (Polynomial (LaurentPolynomial ℝ)) (1 / (m : ℚ)) *
      (m.choose (N - m) : Polynomial (LaurentPolynomial ℝ)) *
      Polynomial.C (2 + LaurentPolynomial.T (-1)) ^ (m - (N - m)) *
      (Polynomial.X * Polynomial.C (1 + LaurentPolynomial.T 1)) ^ (N - m) =
      Polynomial.C (LaurentPolynomial.C
        ((1 / (m : ℝ)) * (m.choose (N - m) : ℝ)) *
          ((2 + LaurentPolynomial.T (-1)) ^ (m - (N - m)) *
            (1 + LaurentPolynomial.T 1) ^ (N - m))) * Polynomial.X ^ (N - m) := by
    simp only [Polynomial.algebraMap_apply, LaurentPolynomial.algebraMap_apply,
      map_div₀, map_one, map_natCast, map_mul, map_pow, mul_pow]
    ring
  rw [he, Polynomial.coeff_C_mul_X_pow]

/-- The coefficient of the parameter selects exactly one term of the time expansion. -/
private theorem coeff_logarithmKernel (N k : ℕ) (hk : k ≤ N) :
    (coeff N (-logOf logarithmKernel)).coeff k =
      LaurentPolynomial.C ((1 / ((N - k : ℕ) : ℝ)) * ((N - k).choose k : ℝ)) *
        ((2 + LaurentPolynomial.T (-1)) ^ (N - k - k) *
          (1 + LaurentPolynomial.T 1) ^ k) := by
  rw [logarithmKernel, coeff_neg_logOf_one_sub_X_mul, Polynomial.finsetSum_coeff]
  simp_rw [coeff_logarithmTerm]
  rw [Finset.sum_eq_single (N - k)]
  · rw [Nat.sub_sub_self hk, ite_eq_left rfl]
  · intro m hm hmk
    rw [ite_eq_right (by have := Finset.mem_range.mp hm; lia)]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (by lia)))

/-- Time and parameter coefficients of the Catalan branch, in binomial form. -/
theorem coeff_coeff_generatingFunction_binomial (n k : ℕ) (hk : k ≤ n + 1) :
    (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k =
      (1 / ((n + 1 - k : ℕ) : ℝ)) * ((n + 1 - k).choose k : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ((n + 1 - k - k).choose (j + 1) : ℝ) *
            2 ^ (n + 1 - k - k - (j + 1)) := by
  have he := congrArg (coeff (n + 1)) laurentCoeff_map_logarithmKernel
  rw [coeff_laurentCoeff, coeff_map, coeff_succ_X_mul] at he
  rw [← he]
  change ((AddMonoidAlgebra.commRingEquiv
    (coeff (n + 1) (-logOf logarithmKernel))).coeff (-1)).coeff k = _
  rw [LaurentPolynomial.coeff_coeff_commRingEquiv,
    coeff_logarithmKernel (n + 1) k (by lia), ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single_zero_mul, coeff_laurent_binomial]

/-- There are no parameter coefficients beyond the time degree of the kernel. -/
private theorem coeff_logarithmKernel_eq_zero (N k : ℕ) (hk : N < k) :
    (coeff N (-logOf logarithmKernel)).coeff k = 0 := by
  rw [logarithmKernel, coeff_neg_logOf_one_sub_X_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m _
  rw [coeff_logarithmTerm, ite_eq_right (by lia : k ≠ N - m)]

/-- Coefficients strictly above the natural half-degree support vanish. -/
theorem coeff_coeff_generatingFunction_eq_zero (n k : ℕ) (hk : n < 2 * k) :
    (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k = 0 := by
  by_cases hkn : k ≤ n + 1
  · rw [coeff_coeff_generatingFunction_binomial n k hkn]
    by_cases h : n + 1 < 2 * k
    · rw [Nat.choose_eq_zero_of_lt (by lia : n + 1 - k < k),
        Nat.cast_zero, mul_zero, zero_mul]
    · have he : n + 1 - k - k = 0 := by lia
      simp only [he, Nat.zero_sub, Nat.choose_eq_zero_of_lt (by lia : 0 < _ + 1),
        Nat.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero, mul_zero]
  · have he := congrArg (coeff (n + 1)) laurentCoeff_map_logarithmKernel
    rw [coeff_laurentCoeff, coeff_map, coeff_succ_X_mul] at he
    rw [← he]
    change ((AddMonoidAlgebra.commRingEquiv
      (coeff (n + 1) (-logOf logarithmKernel))).coeff (-1)).coeff k = _
    rw [LaurentPolynomial.coeff_coeff_commRingEquiv,
      coeff_logarithmKernel_eq_zero (n + 1) k (by lia)]
    rfl

/-- A supported binomial summand is the literal factorial summand of equation (2). -/
private theorem binomialTerm_eq_factorial (n k j : ℕ) (hk : 2 * k ≤ n) (hj : j ≤ k) :
    (1 / ((n + 1 - k : ℕ) : ℝ)) * ((n + 1 - k).choose k : ℝ) *
      ((k.choose j : ℝ) * ((n + 1 - k - k).choose (j + 1) : ℝ) *
        2 ^ (n + 1 - k - k - (j + 1))) =
      if 2 * k + j ≤ n then
        (n - k).factorial * (2 : ℝ) ^ (n - 2 * k - j) /
          (j.factorial * (j + 1).factorial * (k - j).factorial *
            (n - 2 * k - j).factorial) else 0 := by
  by_cases h : 2 * k + j ≤ n
  · rw [ite_eq_left h, Nat.cast_choose ℝ (by lia : k ≤ n + 1 - k),
      Nat.cast_choose ℝ hj, Nat.cast_choose ℝ (by lia : j + 1 ≤ n + 1 - k - k)]
    rw [show n + 1 - k - k - (j + 1) = n - 2 * k - j by lia,
      show n + 1 - k = (n - k) + 1 by lia, Nat.factorial_succ]
    push_cast
    have hfac (a : ℕ) : (a.factorial : ℝ) ≠ 0 := by positivity
    have hn : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hn]
  · rw [ite_eq_right h,
      Nat.choose_eq_zero_of_lt (by lia : n + 1 - k - k < j + 1),
      Nat.cast_zero, mul_zero, zero_mul, mul_zero]

/-- All time and parameter coefficients of `H⁻¹ Cat(xt³/H²)`, with support explicit. -/
theorem coeff_coeff_generatingFunction (n k : ℕ) :
    (coeff n (generatingFunction (Polynomial.X : Polynomial ℝ))).coeff k =
      ∑ j ∈ Finset.range (k + 1), if 2 * k + j ≤ n then
        (n - k).factorial * (2 : ℝ) ^ (n - 2 * k - j) /
          (j.factorial * (j + 1).factorial * (k - j).factorial *
            (n - 2 * k - j).factorial) else 0 := by
  by_cases hk : 2 * k ≤ n
  · rw [coeff_coeff_generatingFunction_binomial n k (by lia), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact binomialTerm_eq_factorial n k j hk (by have := Finset.mem_range.mp hj; lia)
  · rw [coeff_coeff_generatingFunction_eq_zero n k (by lia)]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (by lia : ¬2 * k + j ≤ n)]

end RealRooted.A273717
