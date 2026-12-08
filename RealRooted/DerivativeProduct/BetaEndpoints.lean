module

import Mathlib.Algebra.Polynomial.Derivative
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.MaWang.EndpointMultiplicity
import RealRooted.DerivativeProduct.Basic
import RealRooted.Mathlib.Algebra.BigOperators.Group.Finset.Shift
import Mathlib.Tactic

/-!
# Endpoint formulas for generalized diamond products

The endpoint products at parameter `β` are first-order differential steps applied to the
product at parameter `β + 1`. Source: the unpublished manuscript in RealRooted issue #2369,
Theorem 3, equation (11). The formulas are polynomial identities for arbitrary inputs.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted

/-- Raising the generalized-diamond parameter transfers one rising-factorial factor. -/
theorem betaCoeff_param_succ_mul {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    β * betaCoeff β k = (β + k) * betaCoeff (β + 1) k := by
  induction k with
  | zero => simp only [betaCoeff_zero, Nat.cast_zero, add_zero, mul_one]
  | succ k ih =>
    rw [betaCoeff_succ, betaCoeff_succ]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : β + k ≠ 0 := by positivity
    have h3 : β + 1 + k ≠ 0 := by positivity
    push_cast
    field_simp
    nlinarith [ih]

private theorem betaCoeff_param_succ_shift {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    β * betaCoeff β (k + 1) * ((k : ℝ) + 1) = betaCoeff (β + 1) k := by
  rw [betaCoeff_succ]
  have he := betaCoeff_param_succ_mul hβ k
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : β + k ≠ 0 := by positivity
  field_simp
  nlinarith [he]

private def endpointTail (β e : ℝ) (u v : ℝ[X]) (k : ℕ) : ℝ[X] :=
  C (β * betaCoeff β k) * (X * (X + 1)) ^ k *
    (C ((k : ℝ) ^ 2) * (derivative^[k - 1]) u * (derivative^[k - 1]) v +
      C (k : ℝ) * (X + C e) *
        ((derivative^[k - 1]) u * (derivative^[k]) v +
          (derivative^[k]) u * (derivative^[k - 1]) v))

private theorem iterate_derivative_endpoint_mul (e : ℝ) (u : ℝ[X]) (k : ℕ) :
    (derivative^[k]) ((X + C e) * u) =
      (X + C e) * (derivative^[k]) u + (k : ℝ[X]) * (derivative^[k - 1]) u := by
  rw [add_mul, iterate_map_add, mul_comm X u, iterate_derivative_mul_X,
    iterate_derivative_C_mul, nsmul_eq_mul]
  ring

private theorem beta_endpoint_term {β e : ℝ} (hβ : 0 < β) (he : e = 0 ∨ e = 1)
    (u v : ℝ[X]) (k : ℕ) :
    C β * (C (betaCoeff β k) * (X * (X + 1)) ^ k *
        (derivative^[k]) ((X + C e) * u) * (derivative^[k]) ((X + C e) * v)) -
      (X + C e) *
        ((C (β + 1) * X + C (1 - e + β * e)) *
            (C (betaCoeff (β + 1) k) * (X * (X + 1)) ^ k *
              (derivative^[k]) u * (derivative^[k]) v) +
          X * (X + 1) * derivative
            (C (betaCoeff (β + 1) k) * (X * (X + 1)) ^ k *
              (derivative^[k]) u * (derivative^[k]) v)) =
      endpointTail β e u v k - endpointTail β e u v (k + 1) := by
  have hpow : (X * (X + 1) : ℝ[X]) * (X * (X + 1)) ^ (k - 1) * (k : ℝ[X]) =
      (X * (X + 1)) ^ k * (k : ℝ[X]) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring
  have hs : C (β * betaCoeff β (k + 1)) * ((k : ℝ[X]) + 1) =
      C (betaCoeff (β + 1) k) := by
    rw [← C_1, ← C_eq_natCast, ← C_add, ← C_mul, betaCoeff_param_succ_shift hβ]
  have hc : C β * C (betaCoeff β k) =
      (C β + (k : ℝ[X])) * C (betaCoeff (β + 1) k) := by
    rw [← C_eq_natCast, ← C_add, ← C_mul, ← C_mul, betaCoeff_param_succ_mul hβ]
  simp only [map_mul] at hs
  simp only [iterate_derivative_endpoint_mul, endpointTail, Nat.add_sub_cancel,
    derivative_mul, derivative_C, derivative_pow, derivative_X,
    derivative_one, zero_mul, zero_add, one_mul,
    ← Function.iterate_succ_apply', map_pow, map_mul, map_add, map_sub, map_one, map_natCast,
    Nat.cast_add, Nat.cast_one]
  rcases he with rfl | rfl
  · simp only [map_zero, sub_zero, add_zero] at hc hs ⊢
    linear_combination
      (-(X * C (betaCoeff (β + 1) k) * (X + X + 1) * (derivative^[k]) u *
        (derivative^[k]) v)) * hpow +
      ((X ^ 2 * (X * (X + 1)) ^ k * (derivative^[k]) u * (derivative^[k]) v)) * hc +
      ((X * (X + 1)) ^ (k + 1) *
        (((k : ℝ[X]) + 1) * (derivative^[k]) u * (derivative^[k]) v +
          X * ((derivative^[k]) u * (derivative^[k + 1]) v +
            (derivative^[k + 1]) u * (derivative^[k]) v))) * hs
  · simp only [map_one, mul_one, sub_self, zero_add] at hc hs ⊢
    linear_combination
      (-(C (betaCoeff (β + 1) k) * (X + 1) * (X + X + 1) * (derivative^[k]) u *
        (derivative^[k]) v)) * hpow +
      (((X + 1) ^ 2 * (X * (X + 1)) ^ k * (derivative^[k]) u * (derivative^[k]) v)) * hc +
      ((X * (X + 1)) ^ (k + 1) *
        (((k : ℝ[X]) + 1) * (derivative^[k]) u * (derivative^[k]) v +
          (X + 1) * ((derivative^[k]) u * (derivative^[k + 1]) v +
            (derivative^[k + 1]) u * (derivative^[k]) v))) * hs

/-- Generalized diamond endpoint identity, simultaneously for endpoints zero and minus one. -/
theorem betaProduct_endpoint_mul {β e : ℝ} (hβ : 0 < β) (he : e = 0 ∨ e = 1)
    (u v : ℝ[X]) :
    C β * betaProduct β ((X + C e) * u) ((X + C e) * v) =
      (X + C e) * MaWang.endpointStep 1 (β + 1) (1 - e + β * e)
        (betaProduct (β + 1) u v) := by
  let M := u.natDegree + 2
  have hu : u.natDegree < M + 1 := by dsimp [M]; lia
  have hmul : ((X + C e) * u).natDegree < M + 1 := by
    have := natDegree_mul_le (p := (X + C e : ℝ[X])) (q := u)
    rw [natDegree_X_add_C] at this
    dsimp [M]
    lia
  have htail : ∑ k ∈ range (M + 1), endpointTail β e u v k =
      ∑ k ∈ range (M + 1), endpointTail β e u v (k + 1) := by
    refine Finset.sum_range_shift M (by simp [endpointTail]) ?_ fun _ => rfl
    have h0 := iterate_derivative_eq_zero (by dsimp [M]; lia : u.natDegree < M)
    have h1 := iterate_derivative_eq_zero (by dsimp [M]; lia : u.natDegree < M + 1)
    simp only [endpointTail, Nat.add_sub_cancel, h0, h1, mul_zero, zero_mul, add_zero]
  apply sub_eq_zero.mp
  rw [betaProduct, derivProduct_eq_sum_range hmul, MaWang.endpointStep, betaProduct,
    derivProduct_eq_sum_range hu, derivative_sum, C_1, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [beta_endpoint_term hβ he]
  rw [Finset.sum_sub_distrib, htail, sub_self]

end RealRooted
