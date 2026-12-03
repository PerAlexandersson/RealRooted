module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.Transform
import RealRooted.DerivativeProduct.Basic
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Mathlib.Algebra.Group.BinomialInversion
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Generalized diamond endpoint characters

The endpoint characters are binomial sums of normalized derivatives. At zero they
evaluate the inverse generalized geometric transform at nonnegative integers. Reflection
gives the characters at minus one. Their multiplicativity transfers immediately to
product-power maps; finite differences give binomial inversion.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted

/-- The normalized binomial derivative character at an oriented diamond endpoint. -/
def betaEndpointCharacter (β e ε : ℝ) (j : ℕ) (u : ℝ[X]) : ℝ :=
  ∑ k ∈ range (j + 1), (j.choose k : ℝ) * ε ^ k *
    ((derivative^[k]) u).eval e / (ascPochhammer ℝ k).eval β

private theorem generalizedGeometricPolynomial_eq_pow {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    generalizedGeometricPolynomial β n =
      derivProductPow (X * (X + 1)) (betaCoeff β) (C β * X) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [generalizedGeometricPolynomial_succ, derivProductPow_succ, ← ih]
    change _ = betaProduct β (C β * X) (generalizedGeometricPolynomial β n)
    rw [betaProduct_C_mul_left, betaProduct_X_left]
    have hb : C β * C β⁻¹ = (1 : ℝ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hβ.ne', C_1]
    linear_combination -(X * (X + 1) *
      (generalizedGeometricPolynomial β n).derivative) * hb

/-- The generalized geometric transform is injective for a positive parameter. -/
theorem betaTransform_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (betaTransform β) := by
  have hne : C β * X ≠ (0 : ℝ[X]) := mul_ne_zero (C_ne_zero.mpr hβ.ne') X_ne_zero
  apply basisTransform_injective_of_natDegree_eq
  · intro n
    rw [generalizedGeometricPolynomial_eq_pow hβ,
      natDegree_derivProductPow natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero β) (betaCoeff_nonneg hβ) hne,
      natDegree_C_mul_X β hβ.ne', mul_one]
  · intro n
    rw [generalizedGeometricPolynomial_eq_pow hβ]
    exact derivProductPow_ne_zero natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hne n

/-- The inverse generalized geometric transform is also a left inverse. -/
theorem betaPreimage_betaTransform {β : ℝ} (hβ : 0 < β) (u : ℝ[X]) :
    betaPreimage β (betaTransform β u) = u := by
  apply betaTransform_injective hβ
  exact betaTransform_betaPreimage hβ (betaTransform β u)

/-- The inverse transform turns a generalized diamond product into ordinary multiplication. -/
theorem betaPreimage_betaProduct {β : ℝ} (hβ : 0 < β) (u v : ℝ[X]) :
    betaPreimage β (betaProduct β u v) = betaPreimage β u * betaPreimage β v := by
  rw [betaProduct_eq_betaTransform hβ, betaPreimage_betaTransform hβ]

/-- At zero, the endpoint character evaluates the inverse transform at its integer index. -/
theorem betaEndpointCharacter_zero_eq_eval (β : ℝ) (j : ℕ) (u : ℝ[X]) :
    betaEndpointCharacter β 0 1 j u = (betaPreimage β u).eval (j : ℝ) := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv =>
    simp only [betaEndpointCharacter, iterate_map_add, eval_add, mul_add, add_div,
      Finset.sum_add_distrib, betaPreimage_add] at *
    exact congrArg₂ (· + ·) hu hv
  | monomial n a =>
    simp only [betaEndpointCharacter, one_pow, mul_one, ← coeff_zero_eq_eval_zero,
      coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_monomial_apply, betaPreimage,
      basisTransform_monomial, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    by_cases hn : n ≤ j
    · rw [Finset.sum_eq_single n]
      · simp only [ite_true]
        ring
      · intro k _ hkn
        simp [Ne.symm hkn]
      · intro hnot
        exact False.elim (hnot (mem_range.mpr (by lia)))
    · rw [Nat.choose_eq_zero_of_lt (by lia : j < n), Nat.cast_zero, mul_zero, mul_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : n ≠ k := by have := mem_range.mp hk; lia
      simp [hkn]

/-- Every zero-endpoint character is multiplicative for the generalized diamond product. -/
theorem betaEndpointCharacter_zero_mul {β : ℝ} (hβ : 0 < β) (j : ℕ) (u v : ℝ[X]) :
    betaEndpointCharacter β 0 1 j (betaProduct β u v) =
      betaEndpointCharacter β 0 1 j u * betaEndpointCharacter β 0 1 j v := by
  simp only [betaEndpointCharacter_zero_eq_eval, betaPreimage_betaProduct hβ, eval_mul]

/-- Every endpoint character sends the unit to one. -/
theorem betaEndpointCharacter_one (β e ε : ℝ) (j : ℕ) :
    betaEndpointCharacter β e ε j 1 = 1 := by
  rw [betaEndpointCharacter, Finset.sum_range_succ']
  simp

/-- Iterated derivatives under the affine reflection about `a / 2`. -/
theorem iterate_derivative_comp_neg_X_add_C (u : ℝ[X]) (a : ℝ) (k : ℕ) :
    (derivative^[k]) (u.comp (C (-1) * X + C a)) =
      C ((-1 : ℝ) ^ k) * ((derivative^[k]) u).comp (C (-1) * X + C a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp]
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, derivative_X,
      mul_one, zero_add, add_zero, Function.iterate_succ_apply', pow_succ, map_mul]
    ring

/-- Reflection about the midpoint of the diamond interval preserves every generalized
 diamond product. -/
theorem betaProduct_comp_neg_X_sub_one (β : ℝ) (u v : ℝ[X]) :
    (betaProduct β u v).comp (C (-1) * X + C (-1)) =
      betaProduct β (u.comp (C (-1) * X + C (-1)))
        (v.comp (C (-1) * X + C (-1))) := by
  have hw : C ((-1 : ℝ)⁻¹ ^ 2) *
      (X * (X + 1) : ℝ[X]).comp (C (-1) * X + C (-1)) = X * (X + 1) := by
    simp only [mul_comp, add_comp, X_comp, one_comp]
    norm_num
    ring
  exact (derivProduct_comp_affine (X * (X + 1)) (betaCoeff β)
    (neg_ne_zero.mpr one_ne_zero) (-1) u v).trans (by rw [hw]; rfl)

/-- Reflection interchanges the two oriented endpoint characters. -/
theorem betaEndpointCharacter_comp_neg_X_sub_one (β : ℝ) (j : ℕ) (u : ℝ[X]) :
    betaEndpointCharacter β 0 1 j (u.comp (C (-1) * X + C (-1))) =
      betaEndpointCharacter β (-1) (-1) j u := by
  simp only [betaEndpointCharacter, iterate_derivative_comp_neg_X_add_C, eval_mul,
    eval_C, eval_comp, eval_add, eval_X, mul_zero, zero_add, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Both oriented endpoint characters are multiplicative. -/
theorem betaEndpointCharacter_mul {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) (j : ℕ) (u v : ℝ[X]) :
    betaEndpointCharacter β e ε j (betaProduct β u v) =
      betaEndpointCharacter β e ε j u * betaEndpointCharacter β e ε j v := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact betaEndpointCharacter_zero_mul hβ j u v
  · rw [← betaEndpointCharacter_comp_neg_X_sub_one,
      betaProduct_comp_neg_X_sub_one, betaEndpointCharacter_zero_mul hβ,
      betaEndpointCharacter_comp_neg_X_sub_one, betaEndpointCharacter_comp_neg_X_sub_one]

/-- Endpoint characters fix constants. -/
theorem betaEndpointCharacter_C (β e ε : ℝ) (j : ℕ) (a : ℝ) :
    betaEndpointCharacter β e ε j (C a) = a := by
  rw [betaEndpointCharacter, Finset.sum_range_succ']
  simp

/-- Endpoint characters are additive. -/
theorem betaEndpointCharacter_add (β e ε : ℝ) (j : ℕ) (u v : ℝ[X]) :
    betaEndpointCharacter β e ε j (u + v) =
      betaEndpointCharacter β e ε j u + betaEndpointCharacter β e ε j v := by
  simp only [betaEndpointCharacter, iterate_map_add, eval_add, mul_add, add_div,
    Finset.sum_add_distrib]

/-- Endpoint characters commute with the product-power functional calculus. -/
theorem betaEndpointCharacter_derivProductPowMap {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) (j : ℕ) (g p : ℝ[X]) :
    betaEndpointCharacter β e ε j (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p) =
      p.eval (betaEndpointCharacter β e ε j g) := by
  induction p using Polynomial.induction_on with
  | C a => rw [derivProductPowMap_C, betaEndpointCharacter_C, eval_C]
  | add p q hp hq => rw [map_add, betaEndpointCharacter_add, hp, hq, eval_add]
  | monomial n a ih =>
    have hx : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [hx, derivProductPowMap_X_mul]
    change betaEndpointCharacter β e ε j
      (betaProduct β g (derivProductPowMap (X * (X + 1)) (betaCoeff β) g (C a * X ^ n))) = _
    rw [betaEndpointCharacter_mul hβ he, ih]
    simp only [eval_mul, eval_X]

/-- Binomial inversion recovers every normalized endpoint derivative from the characters. -/
theorem sum_alternating_betaEndpointCharacter (β e ε : ℝ) (m : ℕ) (u : ℝ[X]) :
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) *
      betaEndpointCharacter β e ε j u =
        ε ^ m * ((derivative^[m]) u).eval e / (ascPochhammer ℝ m).eval β := by
  have h := Finset.sum_alternating_choose_sum_choose
    (fun k ↦ ε ^ k * ((derivative^[k]) u).eval e / (ascPochhammer ℝ k).eval β) m
  simpa only [betaEndpointCharacter, mul_div_assoc, mul_assoc] using h

/-- Every endpoint derivative of a product-power image is the finite difference of the
source evaluated on the kernel's endpoint characters. -/
theorem eval_iterate_derivative_betaProductPowMap {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) (m : ℕ) (g p : ℝ[X]) :
    ε ^ m * ((derivative^[m])
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)).eval e /
      (ascPochhammer ℝ m).eval β =
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) *
          p.eval (betaEndpointCharacter β e ε j g) := by
  rw [← sum_alternating_betaEndpointCharacter]
  simp only [betaEndpointCharacter_derivProductPowMap hβ he]

/-- Reflection of the output variable corresponds to `t ↦ -β-t` before the generalized
geometric transform. -/
theorem betaTransform_comp_neg_X_sub_C {β : ℝ} (hβ : 0 < β) (p : ℝ[X]) :
    (betaTransform β p).comp (C (-1) * X + C (-1)) =
      betaTransform β (p.comp (C (-1) * X + C (-β))) := by
  have hX : betaTransform β X = C β * X := by
    simpa only [mul_one, derivative_one, mul_zero, add_zero, betaTransform_one] using
      betaTransform_X_mul β 1
  have hL : betaTransform β (C (-1) * X + C (-β)) =
      (C β * X).comp (C (-1) * X + C (-1)) := by
    rw [betaTransform_add, betaTransform_C_mul, hX, betaTransform_C]
    simp only [mul_comp, C_comp, X_comp, map_neg, C_1]
    ring
  induction p using Polynomial.induction_on with
  | C a => simp only [betaTransform_C, C_comp]
  | add p q hp hq =>
    simp only [betaTransform_add, add_comp, hp, hq]
  | monomial n a ih =>
    have hx : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [hx, betaTransform_mul hβ, mul_comp, betaProduct_comp_neg_X_sub_one, ih,
      betaTransform_mul hβ, X_comp, hL, hX]

/-- At minus one, the endpoint character evaluates the inverse transform at `-β-j`. -/
theorem betaEndpointCharacter_neg_one_eq_eval {β : ℝ} (hβ : 0 < β)
    (j : ℕ) (u : ℝ[X]) :
    betaEndpointCharacter β (-1) (-1) j u =
      (betaPreimage β u).eval (-β - (j : ℝ)) := by
  rw [← betaEndpointCharacter_comp_neg_X_sub_one, betaEndpointCharacter_zero_eq_eval]
  have href : betaPreimage β (u.comp (C (-1) * X + C (-1))) =
      (betaPreimage β u).comp (C (-1) * X + C (-β)) := by
    apply betaTransform_injective hβ
    rw [betaTransform_betaPreimage hβ, ← betaTransform_comp_neg_X_sub_C hβ,
      betaTransform_betaPreimage hβ]
  rw [href, eval_comp]
  simp only [eval_add, eval_mul, eval_C, eval_X, neg_mul, one_mul]
  congr 1
  ring

end RealRooted
