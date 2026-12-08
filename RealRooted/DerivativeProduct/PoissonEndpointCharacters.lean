module

public import RealRooted.DerivativeProduct.Poisson
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import RealRooted.DerivativeProduct.ProductPower
import RealRooted.Mathlib.Algebra.Group.BinomialInversion
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Poisson endpoint characters and derivatives

The endpoint characters evaluate the step falling-factorial transform at `j κ`.
Their multiplicativity and binomial inversion compute every derivative of a Poisson
product-power image at zero.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.Poisson

/-- The binomial derivative character at the Poisson endpoint. -/
def endpointCharacter (κ : ℝ) (j : ℕ) (u : ℝ[X]) : ℝ :=
  ∑ k ∈ range (j + 1), (j.choose k : ℝ) * κ ^ k * ((derivative^[k]) u).eval 0

private theorem eval_stepFallingFactorial_nat_mul (κ : ℝ) (j n : ℕ) :
    (stepFallingFactorial κ n).eval ((j : ℝ) * κ) =
      κ ^ n * (descPochhammer ℝ n).eval (j : ℝ) := by
  induction n with
  | zero => simp [stepFallingFactorial]
  | succ n ih =>
    rw [stepFallingFactorial_succ, eval_mul, eval_sub, eval_X, eval_C, ih,
      descPochhammer_succ_eval, pow_succ]
    ring

/-- Poisson endpoint characters evaluate the inverse step falling-factorial transform. -/
theorem endpointCharacter_eq_eval (κ : ℝ) (j : ℕ) (u : ℝ[X]) :
    endpointCharacter κ j u = (fallingFactorialTransform κ u).eval ((j : ℝ) * κ) := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv =>
    simp only [endpointCharacter, iterate_map_add, eval_add, mul_add,
      Finset.sum_add_distrib, fallingFactorialTransform_add] at *
    exact congrArg₂ (· + ·) hu hv
  | monomial n a =>
    simp only [endpointCharacter, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_monomial_apply,
      fallingFactorialTransform, basisTransform_monomial, eval_mul, eval_C,
      eval_stepFallingFactorial_nat_mul, descPochhammer_eval_eq_descFactorial,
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

/-- Each Poisson endpoint character is multiplicative. -/
theorem endpointCharacter_starC (κ : ℝ) (j : ℕ) (u v : ℝ[X]) :
    endpointCharacter κ j (starC κ u v) =
      endpointCharacter κ j u * endpointCharacter κ j v := by
  simp only [endpointCharacter_eq_eval, fallingFactorialTransform_starC, eval_mul]

/-- Poisson endpoint characters preserve the unit. -/
theorem endpointCharacter_one (κ : ℝ) (j : ℕ) : endpointCharacter κ j 1 = 1 := by
  rw [endpointCharacter, Finset.sum_range_succ']
  simp

/-- Poisson endpoint characters fix constants. -/
theorem endpointCharacter_C (κ : ℝ) (j : ℕ) (a : ℝ) : endpointCharacter κ j (C a) = a := by
  rw [endpointCharacter, Finset.sum_range_succ']
  simp

/-- Poisson endpoint characters are additive. -/
theorem endpointCharacter_add (κ : ℝ) (j : ℕ) (u v : ℝ[X]) :
    endpointCharacter κ j (u + v) = endpointCharacter κ j u + endpointCharacter κ j v := by
  simp only [endpointCharacter, iterate_map_add, eval_add, mul_add, Finset.sum_add_distrib]

/-- Poisson endpoint characters commute with the product-power functional calculus. -/
theorem endpointCharacter_starCPowMap (κ : ℝ) (j : ℕ) (g p : ℝ[X]) :
    endpointCharacter κ j (starCPowMap κ g p) = p.eval (endpointCharacter κ j g) := by
  induction p using Polynomial.induction_on with
  | C a => rw [starCPowMap, derivProductPowMap_C, endpointCharacter_C, eval_C]
  | add p q hp hq => rw [map_add, endpointCharacter_add, hp, hq, eval_add]
  | monomial n a ih =>
    have hx : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [hx]
    change endpointCharacter κ j
      (derivProductPowMap X (fun k ↦ κ ^ k / (k.factorial : ℝ)) g
        (X * (C a * X ^ n))) = _
    rw [derivProductPowMap_X_mul]
    change endpointCharacter κ j (starC κ g (starCPowMap κ g (C a * X ^ n))) = _
    rw [endpointCharacter_starC, ih]
    simp only [eval_mul, eval_X]

/-- Every derivative of a Poisson power-map image is a finite difference of source values. -/
theorem eval_iterate_derivative_starCPowMap (κ : ℝ) (m : ℕ) (g p : ℝ[X]) :
    κ ^ m * ((derivative^[m]) (starCPowMap κ g p)).eval 0 =
      ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) *
        p.eval (endpointCharacter κ j g) := by
  have h := Finset.sum_alternating_choose_sum_choose
    (fun k ↦ κ ^ k * ((derivative^[k]) (starCPowMap κ g p)).eval 0) m
  have hinv : (∑ j ∈ range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) *
      endpointCharacter κ j (starCPowMap κ g p)) =
        κ ^ m * ((derivative^[m]) (starCPowMap κ g p)).eval 0 := by
    simpa only [endpointCharacter, mul_assoc] using h
  rw [← hinv]
  simp only [endpointCharacter_starCPowMap]

end RealRooted.Poisson
