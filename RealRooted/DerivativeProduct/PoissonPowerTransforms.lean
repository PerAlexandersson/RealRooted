module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.Touchard
public import RealRooted.BorceaBranden.Applications.PoissonStarFallingFactorial
import RealRooted.Transforms.StirlingRootRegions
import RealRooted.NarayanaTransformation.Basis
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Touchard representation of Poisson power maps

The falling-factorial transport identifies the sequence map with the Touchard transform
of substitution by the transported kernel. In particular an affine kernel is unchanged
by the transport. Source: RealRooted issue #2364, Bell-family and transform identities.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted.Poisson

/-- Falling-factorial transport sends Poisson powers to ordinary powers of the explicit
transported kernel. -/
theorem fallingFactorialTransform_starCPow (g : ℝ[X]) (n : ℕ) :
    fallingFactorialTransform 1 (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) g n) =
      fallingFactorialTransform 1 g ^ n := by
  induction n with
  | zero => rw [derivProductPow_zero, fallingFactorialTransform_one, pow_zero]
  | succ n ih =>
    rw [derivProductPow_succ, ← starC_eq_derivProduct,
      fallingFactorialTransform_starC, ih, pow_succ']

/-- A Poisson power map is the Touchard transform after substitution by the
falling-factorial transform of its kernel. -/
theorem starCPowMap_eq_touchard (g p : ℝ[X]) :
    starCPowMap 1 g p =
      basisTransform touchard (p.comp (fallingFactorialTransform 1 g)) := by
  apply fallingFactorialTransform_injective 1
  rw [fallingFactorialTransform_touchard]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, fallingFactorialTransform_add, add_comp, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, linearMap_C_mul,
      fallingFactorialTransform_C_mul, derivProductPowMap_X_pow,
      fallingFactorialTransform_starCPow, mul_comp, C_comp, pow_comp, X_comp]

/-- For an affine kernel, `S_g p = T(p(a + bX))`, with all real parameter values allowed. -/
theorem starCPowMap_affine_eq_touchard (a b : ℝ) (p : ℝ[X]) :
    starCPowMap 1 (C a + C b * X) p = basisTransform touchard (p.comp (C a + C b * X)) := by
  rw [starCPowMap_eq_touchard]
  congr 2
  rw [fallingFactorialTransform_add, fallingFactorialTransform_C_mul]
  have hC : fallingFactorialTransform 1 (C a) = C a := by
    rw [fallingFactorialTransform, basisTransform_C]
    simp only [stepFallingFactorial, Finset.range_zero, Finset.prod_empty, mul_one]
  have hX : fallingFactorialTransform 1 X = X := by
    simpa only [pow_one, stepFallingFactorial, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, mul_zero, map_zero, sub_zero] using fallingFactorialTransform_X_pow 1 1
  rw [hC, hX]

/-- A constant kernel acts by evaluation, including the zero kernel. -/
theorem starCPowMap_C (a : ℝ) (p : ℝ[X]) : starCPowMap 1 (C a) p = C (p.eval a) := by
  simpa only [map_zero, zero_mul, add_zero, comp_C, basisTransform_C, touchard_zero,
    mul_one] using starCPowMap_affine_eq_touchard a 0 p

/-- The affine Bell family satisfies its differential recurrence in every degree. -/
theorem starCPow_affine_succ (a b : ℝ) (n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X) (n + 1) =
      (C a + C b * X) *
        derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X) n +
      C b * X *
        (derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X) n).derivative := by
  rw [derivProductPow_succ, ← starC_eq_derivProduct, starC_linear_factor_left, one_mul]

end RealRooted.Poisson
