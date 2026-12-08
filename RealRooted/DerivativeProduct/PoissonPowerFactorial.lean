module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.MultiplierSequence
public import RealRooted.GarloffWagner.Algebra
public import RealRooted.Transforms.BrandenE.Basic
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
public import RealRooted.BorceaBranden.Applications.UnivariatePoissonStar
public import RealRooted.Touchard
import RealRooted.DerivativeProduct.Diamond
public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import RealRooted.Transforms.StirlingRootRegions
import RealRooted.Transforms.BrandenE.Inverse
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.MultiplierSequence.Infinite
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
# Factorial conjugacy of Poisson and diamond power maps

Multiplication of coefficient `k` by `k!` is a linear isomorphism, with inverse
`divFactorial`. It carries the Poisson product to the diamond product and carries
powers to powers of the explicitly transformed kernel. Source: RealRooted issue #2364,
factorial bridge to issue #2363. The proof uses the falling-factorial transports of both
products; inverse real-rootedness preservation uses the classical reciprocal-factorial
multiplier sequence already formalized in the library.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The diagonal linear isomorphism multiplying coefficient `k` by `k!`.
Its inverse is the existing reciprocal-factorial operator `divFactorial`. -/
def factorialLinearEquiv : ℝ[X] ≃ₗ[ℝ] ℝ[X] where
  __ := diagonalLinearMap (fun k => (k.factorial : ℝ))
  invFun := divFactorial
  left_inv p := by
    ext k
    change (diagonalOperator (fun k => (k.factorial : ℝ)⁻¹)
      (diagonalOperator (fun k => (k.factorial : ℝ)) p)).coeff k = _
    simp only [coeff_diagonalOperator]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  right_inv p := by
    ext k
    change (diagonalOperator (fun k => (k.factorial : ℝ))
      (diagonalOperator (fun k => (k.factorial : ℝ)⁻¹) p)).coeff k = _
    simp only [coeff_diagonalOperator]
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- The factorial isomorphism scales each coefficient by its factorial. -/
theorem coeff_factorialLinearEquiv (p : ℝ[X]) (k : ℕ) :
    (factorialLinearEquiv p).coeff k = (k.factorial : ℝ) * p.coeff k :=
  coeff_diagonalOperator _ _ _

/-- The inverse factorial isomorphism is `divFactorial`. -/
theorem factorialLinearEquiv_symm_apply (p : ℝ[X]) :
    factorialLinearEquiv.symm p = divFactorial p := rfl

/-- Factorial scaling commutes with multiplication by a constant. -/
theorem factorialLinearEquiv_C_mul (a : ℝ) (p : ℝ[X]) :
    factorialLinearEquiv (C a * p) = C a * factorialLinearEquiv p := by
  simpa only [smul_eq_C_mul] using factorialLinearEquiv.map_smul a p

private theorem stepFallingFactorial_eq_descPochhammer (n : ℕ) :
    Poisson.stepFallingFactorial 1 n = descPochhammer ℝ n := by
  induction n with
  | zero => simp only [Poisson.stepFallingFactorial, Finset.range_zero,
      Finset.prod_empty, descPochhammer_zero]
  | succ n ih =>
    rw [Poisson.stepFallingFactorial_succ, ih, descPochhammer_succ_right]
    simp only [mul_one, C_eq_natCast, mul_comm]

/-- The factorial isomorphism is the composite of falling-factorial transport and
Brändén's transform. This keeps the transformed kernel explicit. -/
theorem factorialLinearEquiv_eq_brandenE (p : ℝ[X]) :
    factorialLinearEquiv p = brandenE (Poisson.fallingFactorialTransform 1 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Poisson.fallingFactorialTransform_add, brandenE_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, factorialLinearEquiv_C_mul,
      Poisson.fallingFactorialTransform_C_mul, Poisson.fallingFactorialTransform_X_pow,
      stepFallingFactorial_eq_descPochhammer, brandenE_C_mul, brandenE_descPochhammer]
    ext k
    simp only [coeff_C_mul, coeff_factorialLinearEquiv, coeff_X_pow]
    split_ifs with h
    · subst k
      ring
    · ring

/-- Brändén's transform factors as the Touchard transform followed by factorial scaling. -/
theorem factorialLinearEquiv_touchard (p : ℝ[X]) :
    factorialLinearEquiv (basisTransform touchard p) = brandenE p := by
  rw [factorialLinearEquiv_eq_brandenE, Poisson.fallingFactorialTransform_touchard]

/-- Factorial scaling conjugates parameter-one Poisson multiplication to the diamond product. -/
theorem factorialLinearEquiv_starC (f g : ℝ[X]) :
    factorialLinearEquiv (Poisson.starC 1 f g) =
      betaProduct 1 (factorialLinearEquiv f) (factorialLinearEquiv g) := by
  rw [factorialLinearEquiv_eq_brandenE, Poisson.fallingFactorialTransform_starC,
    factorialLinearEquiv_eq_brandenE f, factorialLinearEquiv_eq_brandenE g,
    betaProduct_one_brandenE]

/-- Factorial scaling carries every Poisson power to the diamond power of the scaled kernel. -/
theorem factorialLinearEquiv_starCPow (g : ℝ[X]) (n : ℕ) :
    factorialLinearEquiv (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n) =
      derivProductPow (X * (X + 1)) (betaCoeff 1) (factorialLinearEquiv g) n := by
  induction n with
  | zero =>
    rw [derivProductPow_zero, derivProductPow_zero, factorialLinearEquiv_eq_brandenE,
      Poisson.fallingFactorialTransform_one]
    simpa only [pow_zero, orderedBellPolynomial_zero] using brandenE_X_pow (R := ℝ) 0
  | succ n ih =>
    rw [derivProductPow_succ, ← Poisson.starC_eq_derivProduct,
      factorialLinearEquiv_starC, ih, derivProductPow_succ]
    rfl

/-- The entire sequence map is transported, with kernel `factorialLinearEquiv g`. -/
theorem factorialLinearEquiv_starCPowMap (g p : ℝ[X]) :
    factorialLinearEquiv (Poisson.starCPowMap 1 g p) =
      derivProductPowMap (X * (X + 1)) (betaCoeff 1) (factorialLinearEquiv g) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul, factorialLinearEquiv_C_mul,
      linearMap_C_mul, derivProductPowMap_X_pow, derivProductPowMap_X_pow,
      factorialLinearEquiv_starCPow]

/-- Inverse factorial scaling preserves splitting, with zero outputs explicitly allowed. -/
theorem splits_factorialLinearEquiv_symm {p : ℝ[X]} (hp : p.Splits) :
    (factorialLinearEquiv.symm p).Splits := by
  have h := isMultiplierSequence_iff_preserves.mp isMultiplierSequence_inv_factorial hp
  rcases h with h | h
  · rw [factorialLinearEquiv_symm_apply, divFactorial, h]
    exact Splits.zero
  · exact h

end RealRooted
