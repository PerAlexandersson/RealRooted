module

public import RealRooted.BinomialConvolutionMatching
import RealRooted.EvenDerivative.Basic
public import RealRooted.ExponentialRows.SubstitutionKernel
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.ExponentialRows.SubstitutionPolynomialKernel
import RealRooted.ExponentialRows.SubstitutionComposition
import RealRooted.Hermite.Poulain
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Exponential composition for the matching derivative map

The multiplication rule identifies the matching map with the exponential
substitution whose symbol is `a z + b z²`. Thus composing with `T_h` replaces
`h` by `a h + b h²`, as in RealRooted #2360, weighted-matching extension.
-/

public section

open Polynomial Finset

namespace RealRooted

private theorem evenDerivativeOperator_exp_X_mul (c : ℝ) (p : ℝ[X]) :
    evenDerivativeOperator (fun k => c ^ k / k.factorial) (X * p) =
      X * evenDerivativeOperator (fun k => c ^ k / k.factorial) p +
        C (2 * c) * X * evenDerivativeOperator (fun k => c ^ k / k.factorial) p.derivative := by
  let m := p.natDegree + 1
  have hp : p.natDegree / 2 < m := by dsimp [m]; lia
  have hXp : (X * p).natDegree / 2 < m + 1 := by
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := p)
    simp only [natDegree_X] at this
    dsimp [m]
    lia
  have hp' : p.derivative.natDegree / 2 < m := by
    have := p.natDegree_derivative
    dsimp [m]
    lia
  rw [evenDerivativeOperator_eq_sum_range hXp, evenDerivativeOperator_eq_sum_range hp,
    evenDerivativeOperator_eq_sum_range hp']
  have hder (k : ℕ) : (derivative^[2 * k]) (X * p) =
      X * (derivative^[2 * k]) p + C (2 * k : ℝ) * (derivative^[2 * k - 1]) p := by
    rw [mul_comm X p, iterate_derivative_mul_X, nsmul_eq_mul]
    simp only [map_mul, map_ofNat, map_natCast, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hder, mul_add]
  rw [sum_add_distrib]
  have hfirst : (∑ k ∈ range (m + 1), C (c ^ k / k.factorial) * X ^ k *
      (X * (derivative^[2 * k]) p)) =
      X * ∑ k ∈ range m, C (c ^ k / k.factorial) * X ^ k * (derivative^[2 * k]) p := by
    rw [sum_range_succ, iterate_derivative_eq_zero (by dsimp [m]; lia)]
    simp only [mul_zero, add_zero, mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hfirst]
  congr 1
  rw [sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have hk : 2 * (k + 1) - 1 = 2 * k + 1 := by lia
  rw [hk, Function.iterate_succ_apply, pow_succ]
  have hcoef : c ^ (k + 1) / ((k + 1).factorial : ℝ) * (2 * (k + 1) : ℝ) =
      2 * c * (c ^ k / k.factorial) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  have hcoef' := congrArg (C : ℝ →+* ℝ[X]) hcoef
  simp only [map_mul, pow_succ] at hcoef'
  simp only [Nat.cast_add, Nat.cast_one, map_mul]
  linear_combination (X ^ (k + 1) * (derivative^[2 * k]) p.derivative) * hcoef'

/-- Multiplication by the input variable intertwines the matching map with
`a X A + 2 b X A D`. -/
theorem matchingDerivativeMap_X_mul {a : ℝ} (ha : a ≠ 0) (b : ℝ) (p : ℝ[X]) :
    matchingDerivativeMap a b (X * p) = C a * X * matchingDerivativeMap a b p +
      C (2 * b) * X * matchingDerivativeMap a b p.derivative := by
  simp only [matchingDerivativeMap_apply]
  rw [evenDerivativeOperator_exp_X_mul, add_comp, mul_comp, X_comp, mul_comp, mul_comp,
    C_comp, X_comp]
  have hc : C (2 * (b / a)) * C a = (C (2 * b) : ℝ[X]) := by
    rw [← C_mul]
    congr 1
    field_simp
  linear_combination
    (X * (evenDerivativeOperator (fun k => (b / a) ^ k / k.factorial) p.derivative).comp
      (C a * X)) * hc

/-- The matching map is the exponential substitution with quadratic symbol
`a z + b z²`. -/
theorem matchingDerivativeMap_eq_exponentialSubstitution {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    matchingDerivativeMap a b = ExponentialRows.exponentialSubstitution
      ((C a * X + C b * X ^ 2 : ℝ[X]) : PowerSeries ℝ) := by
  let T := ExponentialRows.exponentialSubstitution
    ((C a * X + C b * X ^ 2 : ℝ[X]) : PowerSeries ℝ)
  have hzero : PowerSeries.constantCoeff
      ((C a * X + C b * X ^ 2 : ℝ[X]) : PowerSeries ℝ) = 0 := by
    change (C a * X + C b * X ^ 2 : ℝ[X]).coeff 0 = 0
    simp
  have hT1 : T 1 = 1 := ExponentialRows.exponentialSubstitution_one hzero
  have hA1 : matchingDerivativeMap a b 1 = 1 := by
    rw [matchingDerivativeMap_eq_sum ha]
    simp
  have hstep (p : ℝ[X]) : T (X * p) = C a * X * T p + C (2 * b) * X * T p.derivative := by
    have h := ExponentialRows.exponentialSubstitution_X_mul_polynomial
      (P := C a * X + C b * X ^ 2) p
    have hz : (C a * X + C b * X ^ 2 : ℝ[X]).coeff 0 = 0 := by simp
    have hd : (C a * X + C b * X ^ 2 : ℝ[X]).derivative = C a + C (2 * b) * X := by
      simp only [derivative_add, derivative_X, derivative_C_mul, derivative_X_pow,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, map_mul, map_ofNat]
      ring
    have hX : HermitePoulain.applyAsDifferentialOperator X p = p.derivative := by
      simpa only [mul_one, HermitePoulain.applyAsDifferentialOperator_one] using
        HermitePoulain.applyAsDifferentialOperator_X_mul 1 p
    rw [hz, map_zero, sub_zero, hd, HermitePoulain.applyAsDifferentialOperator_add,
      HermitePoulain.applyAsDifferentialOperator_C,
      HermitePoulain.applyAsDifferentialOperator_C_mul,
      hX, map_add, linearMap_C_mul, linearMap_C_mul] at h
    change T (X * p) = _ at h
    rw [h]
    ring
  have hrow : ∀ n : ℕ, matchingDerivativeMap a b (X ^ n) = T (X ^ n) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [pow_zero, hA1, hT1]
    | one =>
        rw [pow_one, show (X : ℝ[X]) = X * 1 by ring,
          matchingDerivativeMap_X_mul ha, hstep, derivative_one, map_zero, map_zero, hA1, hT1]
    | more n ih ih' =>
        rw [show (X : ℝ[X]) ^ (n + 2) = X * X ^ (n + 1) by ring,
          matchingDerivativeMap_X_mul ha, hstep, derivative_X_pow_succ,
          linearMap_C_mul, linearMap_C_mul, ih, ih']
  apply LinearMap.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul, linearMap_C_mul, hrow]

/-- Exponential composition for the matching map: `A_{a,b} T_h = T_{a h + b h²}`.
The symbol is a formal power series with zero constant coefficient. -/
theorem matchingDerivativeMap_comp_exponentialSubstitution {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    {h : PowerSeries ℝ} (hh : PowerSeries.constantCoeff h = 0) :
    (matchingDerivativeMap a b).comp (ExponentialRows.exponentialSubstitution h) =
      ExponentialRows.exponentialSubstitution (PowerSeries.C a * h + PowerSeries.C b * h ^ 2) := by
  rw [matchingDerivativeMap_eq_exponentialSubstitution ha]
  let Q : PowerSeries ℝ := ((C a * X + C b * X ^ 2 : ℝ[X]) : PowerSeries ℝ)
  have hQ : PowerSeries.constantCoeff Q = 0 := by
    change (C a * X + C b * X ^ 2 : ℝ[X]).coeff 0 = 0
    simp
  have hsub : Q.subst h = PowerSeries.C a * h + PowerSeries.C b * h ^ 2 := by
    dsimp only [Q]
    rw [PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero' hh)]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X]
    rfl
  apply LinearMap.ext
  intro p
  change ExponentialRows.exponentialSubstitution Q
    (ExponentialRows.exponentialSubstitution h p) = _
  rw [← ExponentialRows.exponentialSubstitution_subst hh hQ, hsub]

end RealRooted
