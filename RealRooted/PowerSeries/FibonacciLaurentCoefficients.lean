/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.CubicLaurentLogarithm
import RealRooted.PowerSeries.CubicLogarithmCoefficients
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
import RealRooted.PowerSeries.CubicLaurentCoefficients
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic

/-!
# The Fibonacci Laurent kernel

We expand the logarithm of `1-t(1+u⁻¹)(h+t(1+xu))` in its time variable.
Together with the existing normalized Laurent identity this gives the
coefficient formula of Theorem 1 in the unpublished, refereed short proof
of A114690. The earlier Lagrange route is recorded in RealRooted issue #2216.
-/

@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The time coefficients of a quadratic logarithm, as a finite binomial sum. -/
theorem coeff_neg_logOf_one_sub_X_mul (a b : R) (N : ℕ) :
    coeff N (-logOf (1 - X * (C a + C b * X))) =
      ∑ m ∈ Finset.range (N + 1), algebraMap ℚ R (1 / (m : ℚ)) *
        (m.choose (N - m) : R) * a ^ (m - (N - m)) * b ^ (N - m) := by
  let s : PowerSeries R := X * (C a + C b * X)
  have hs : HasSubst s := HasSubst.of_constantCoeff_zero' (by simp [s])
  have ht : subst s (-X : PowerSeries R) = -s := by
    rw [← coe_substAlgHom hs, map_neg, coe_substAlgHom, subst_X hs]
  have he : -logOf (1 - s) = (-logOf (1 - X : PowerSeries R)).subst s := by
    rw [logOf_eq, sub_sub_cancel_left, logOf_eq, sub_sub_cancel_left,
      ← coe_substAlgHom hs, map_neg, coe_substAlgHom,
      subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp)) hs, ht]
  have hc (m : ℕ) : coeff m (-logOf (1 - X : PowerSeries R)) =
      algebraMap ℚ R (1 / (m : ℚ)) := by
    by_cases hm : m = 0
    · subst m
      rw [map_neg, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_logOf (by simp), neg_zero]
      simp
    · simpa only [map_one, one_mul, one_pow, mul_one] using
        coeff_neg_logOf_one_sub_mul_X (1 : R) hm
  have hpow (m : ℕ) (hm : m ≤ N) : coeff N (s ^ m) =
      (m.choose (N - m) : R) * a ^ (m - (N - m)) * b ^ (N - m) := by
    have hp : (C a + C b * X : PowerSeries R) =
        (Polynomial.C a + Polynomial.C b * Polynomial.X : Polynomial R) := by simp
    change coeff N ((X * (C a + C b * X)) ^ m) = _
    rw [mul_pow, coeff_X_pow_mul', ite_eq_left hm, hp, ← Polynomial.coe_pow,
      Polynomial.coeff_coe]
    have hp' : Polynomial.C a + Polynomial.C b * Polynomial.X =
        (Polynomial.X + Polynomial.C a).comp (Polynomial.C b * Polynomial.X) := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_comm]
    rw [hp', ← Polynomial.pow_comp, Polynomial.comp_C_mul_X_coeff,
      Polynomial.coeff_X_add_C_pow]
    ring
  rw [he, coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [hc, smul_eq_mul, hpow m (by have := Finset.mem_range.mp hm; lia)]
    ring
  · intro m hm
    by_contra hmem
    apply hm
    have hNm : N < m := by
      have : N + 1 ≤ m := by simpa only [Finset.mem_coe, Finset.mem_range, not_lt] using hmem
      lia
    change coeff m (-logOf (1 - X : PowerSeries R)) •
      coeff N ((X * (C a + C b * X)) ^ m) = 0
    rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by lia : ¬m ≤ N), smul_zero]

end PowerSeries

namespace RealRooted.FibonacciLaurent

open PowerSeries

/-- The up-step Laurent factor `1+u⁻¹`. -/
noncomputable def upFactor : LaurentPolynomial (Polynomial ℝ) :=
  1 + LaurentPolynomial.T (-1)

/-- The two-step Laurent factor `1+xu`. -/
noncomputable def pairFactor : LaurentPolynomial (Polynomial ℝ) :=
  1 + LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T 1

/-- The kernel `1-t(1+u⁻¹)(h+t(1+xu))`. -/
noncomputable def kernel (h : ℝ) : PowerSeries (LaurentPolynomial (Polynomial ℝ)) :=
  1 - X * (C (LaurentPolynomial.C (Polynomial.C h) * upFactor) +
    C (upFactor * pairFactor) * X)

/-- The zero-constant quadratic branch, defined by the Laurent logarithm. -/
noncomputable def generatingFunction (h : ℝ) : PowerSeries (Polynomial ℝ) :=
  laurentCoeff (-1) (-logOf (kernel h))

private theorem coeff_upFactor_mul_pairFactor (m j k : ℕ) :
    (((upFactor ^ m * pairFactor ^ j).coeff (-1))).coeff k =
      (j.choose k : ℝ) * (m.choose (k + 1) : ℝ) := by
  have he : (upFactor ^ m * pairFactor ^ j).coeff (-1) =
      ∑ l ∈ Finset.range (j + 1),
        Polynomial.C ((j.choose l : ℝ) * (m.choose (l + 1) : ℝ)) * Polynomial.X ^ l := by
    rw [pairFactor, add_comm, add_pow, Finset.mul_sum,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro l _
    have ht : upFactor ^ m *
        ((LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T 1) ^ l *
          1 ^ (j - l) * (j.choose l : LaurentPolynomial (Polynomial ℝ))) =
        LaurentPolynomial.C ((j.choose l : Polynomial ℝ) * Polynomial.X ^ l) *
          (upFactor ^ m * LaurentPolynomial.T l) := by
      simp only [mul_pow, one_pow, mul_one, ← map_pow, LaurentPolynomial.T_pow]
      simp only [map_mul, map_natCast]
      ring
    rw [ht, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul]
    rw [upFactor, LaurentPolynomial.coeff_one_add_T_neg_pow_mul_T]
    simp only [map_mul, Polynomial.C_eq_natCast]
    ring
  rw [he, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by lia : j < k), Nat.cast_zero, zero_mul]

/-- The Laurent kernel is the specialization of the normalized quadratic logarithm. -/
theorem kernel_eq (h : ℝ) :
    kernel h =
      map LaurentPolynomial.C (1 - C Polynomial.X * X ^ 2 - (C (Polynomial.C h) * X + X ^ 2)) -
        laurentMonomial (C Polynomial.X * X ^ 2) 1 -
        laurentMonomial (C (Polynomial.C h) * X + X ^ 2) (-1) := by
  have hT : (LaurentPolynomial.T 1 : LaurentPolynomial (Polynomial ℝ)) *
      LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num
  simp only [kernel, upFactor, pairFactor, laurentMonomial, map_sub, map_mul, map_add,
    map_one, map_pow, map_C, map_X]
  have ht := congrArg (C : LaurentPolynomial (Polynomial ℝ) →+*
    PowerSeries (LaurentPolynomial (Polynomial ℝ))) hT
  simp only [map_mul, map_one] at ht
  linear_combination -(X ^ 2 * C (LaurentPolynomial.C Polynomial.X)) * ht

/-- The Laurent branch satisfies the fixed-point equation of Theorem 1. -/
theorem generatingFunction_eq (h : ℝ) :
    generatingFunction h = (1 + generatingFunction h) *
      (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * generatingFunction h)) := by
  have hq := laurentCoeff_neg_logOf_quadratic
    (1 - C Polynomial.X * X ^ 2 - (C (Polynomial.C h) * X + X ^ 2))
    (C Polynomial.X * X ^ 2) (C (Polynomial.C h) * X + X ^ 2)
    (by simp) (by simp) (by simp)
  change _ = _ at hq
  rw [← kernel_eq h] at hq
  change C Polynomial.X * X ^ 2 * generatingFunction h ^ 2 -
    (1 - C Polynomial.X * X ^ 2 - (C (Polynomial.C h) * X + X ^ 2)) *
      generatingFunction h + (C (Polynomial.C h) * X + X ^ 2) = 0 at hq
  linear_combination -hq

/-- The selected branch has zero constant coefficient. -/
theorem constantCoeff_generatingFunction (h : ℝ) :
    constantCoeff (generatingFunction h) = 0 := by
  have h0 : coeff 0 (-logOf (kernel h)) = 0 := by
    rw [map_neg, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_logOf (by simp [kernel]), neg_zero]
  rw [← coeff_zero_eq_constantCoeff_apply, generatingFunction, coeff_laurentCoeff, h0]
  rfl

/-- The fixed-point equation uniquely determines its formal power-series solution. -/
theorem eq_generatingFunction {h : ℝ} {H : PowerSeries (Polynomial ℝ)}
    (hH : H = (1 + H) * (C (Polynomial.C h) * X + X ^ 2 * (1 + C Polynomial.X * H))) :
    H = generatingFunction h := by
  apply eq_of_quadratic_eq_zero
    (1 - C Polynomial.X * X ^ 2 - (C (Polynomial.C h) * X + X ^ 2))
    (C Polynomial.X * X ^ 2) (C (Polynomial.C h) * X + X ^ 2) H (generatingFunction h)
    (by simp) (by simp)
  · linear_combination -hH
  · have hg := generatingFunction_eq h
    linear_combination -hg

private theorem coeff_logarithmTerm (h : ℝ) (N m k : ℕ) :
    (((algebraMap ℚ (LaurentPolynomial (Polynomial ℝ)) (1 / (m : ℚ)) *
      (m.choose (N - m) : LaurentPolynomial (Polynomial ℝ)) *
      (LaurentPolynomial.C (Polynomial.C h) * upFactor) ^ (m - (N - m)) *
      (upFactor * pairFactor) ^ (N - m)).coeff (-1))).coeff k =
      (1 / (m : ℝ)) * (m.choose (N - m) : ℝ) * h ^ (m - (N - m)) *
        ((N - m).choose k : ℝ) * (m.choose (k + 1) : ℝ) := by
  by_cases hj : N - m ≤ m
  · have he : algebraMap ℚ (LaurentPolynomial (Polynomial ℝ)) (1 / (m : ℚ)) *
        (m.choose (N - m) : LaurentPolynomial (Polynomial ℝ)) *
        (LaurentPolynomial.C (Polynomial.C h) * upFactor) ^ (m - (N - m)) *
        (upFactor * pairFactor) ^ (N - m) =
        LaurentPolynomial.C (Polynomial.C
          ((1 / (m : ℝ)) * (m.choose (N - m) : ℝ) * h ^ (m - (N - m)))) *
          (upFactor ^ m * pairFactor ^ (N - m)) := by
      rw [show upFactor ^ m = upFactor ^ (m - (N - m)) * upFactor ^ (N - m) by
        rw [← pow_add, Nat.sub_add_cancel hj]]
      simp only [LaurentPolynomial.algebraMap_apply, Polynomial.algebraMap_apply,
        map_div₀, map_one, map_natCast, map_mul, map_pow, mul_pow]
      ring
    rw [he, ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single_zero_mul,
      Polynomial.coeff_C_mul, coeff_upFactor_mul_pairFactor]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by lia : m < N - m)]
    simp

private theorem logarithmTerm_eq_rowTerm (h : ℝ) (N j k : ℕ)
    (hN : N ≠ 0) :
    (1 / ((N - j : ℕ) : ℝ)) * ((N - j).choose j : ℝ) * h ^ (N - j - j) *
      (j.choose k : ℝ) * ((N - j).choose (k + 1) : ℝ) =
      ((N - j).choose j : ℝ) * h ^ (N - 2 * j) *
        (j.choose k : ℝ) * ((N - 1 - j).choose k : ℝ) / (k + 1 : ℝ) := by
  by_cases hm : N - j = 0
  · have hJ : j ≠ 0 := by lia
    rw [Nat.choose_eq_zero_of_lt (by lia : N - j < j)]
    simp
  · have hpos : 0 < N - j := Nat.pos_of_ne_zero hm
    have hb := Nat.add_one_mul_choose_eq (N - j - 1) k
    rw [Nat.sub_add_cancel hpos] at hb
    have hb' : (k + 1 : ℝ) * ((N - j).choose (k + 1) : ℝ) =
        ((N - j : ℕ) : ℝ) * ((N - j - 1).choose k : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hb.symm
    rw [show N - j - j = N - 2 * j by lia,
      show N - 1 - j = N - j - 1 by lia]
    have hmR : ((N - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm
    have hkR : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hmR, hkR]
    linear_combination ((N - j).choose j : ℝ) * h ^ (N - 2 * j) *
      (j.choose k : ℝ) * hb'

/-- The two logarithm expansions give the finite coefficient formula of Theorem 1. -/
theorem coeff_coeff_generatingFunction (h : ℝ) {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    (coeff N (generatingFunction h)).coeff k =
      (∑ j ∈ Finset.range (N / 2 + 1),
        ((N - j).choose j : ℝ) * h ^ (N - 2 * j) *
          (j.choose k : ℝ) * ((N - 1 - j).choose k : ℝ)) / (k + 1 : ℝ) := by
  rw [generatingFunction, coeff_laurentCoeff, kernel, coeff_neg_logOf_one_sub_X_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have he : ∑ m ∈ Finset.range (N + 1),
      (((algebraMap ℚ (LaurentPolynomial (Polynomial ℝ)) (1 / (m : ℚ)) *
        (m.choose (N - m) : LaurentPolynomial (Polynomial ℝ)) *
        (LaurentPolynomial.C (Polynomial.C h) * upFactor) ^ (m - (N - m)) *
        (upFactor * pairFactor) ^ (N - m)).coeff (-1))).coeff k =
      ∑ m ∈ Finset.range (N + 1),
        (1 / (m : ℝ)) * (m.choose (N - m) : ℝ) * h ^ (m - (N - m)) *
          ((N - m).choose k : ℝ) * (m.choose (k + 1) : ℝ) := by
    apply Finset.sum_congr rfl
    intro m _
    exact coeff_logarithmTerm h N m k
  rw [he, ← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have ht (j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      (1 / ((N - j : ℕ) : ℝ)) * ((N - j).choose (N - (N - j)) : ℝ) *
        h ^ (N - j - (N - (N - j))) * ((N - (N - j)).choose k : ℝ) *
        ((N - j).choose (k + 1) : ℝ) =
      ((N - j).choose j : ℝ) * h ^ (N - 2 * j) *
        (j.choose k : ℝ) * ((N - 1 - j).choose k : ℝ) / (k + 1 : ℝ) := by
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; lia
    rw [Nat.sub_sub_self hjN]
    exact logarithmTerm_eq_rowTerm h N j k hN
  rw [Finset.sum_congr rfl ht, ← Finset.sum_div]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (by lia : N / 2 + 1 ≤ N + 1))
  intro j _ hj
  have hsmall : N - j < j := by
    have : N / 2 + 1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    lia
  rw [Nat.choose_eq_zero_of_lt hsmall, Nat.cast_zero, zero_mul, zero_mul, zero_mul]

end RealRooted.FibonacciLaurent
