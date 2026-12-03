module

public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.ExponentialRows.Insertion
public import Mathlib.RingTheory.PowerSeries.Exp
import RealRooted.DerivativeProduct.PoissonPowerTransforms
import RealRooted.ExponentialRows.SubstitutionKernel
import RealRooted.ExponentialRows.SubstitutionRows
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# Exponential generating function of affine Poisson powers

For arbitrary real `a,b`, the affine Bell family has formal exponential generating function
`exp(a z + x(exp(b z) - 1))`. The proof transports an exponential substitution kernel
satisfying `B' = b + bB`; it uses no finite coefficient checks.
Source: RealRooted issue #2364, Bell-family generating function.
-/

public section

noncomputable section

open Polynomial
open RealRooted.ExponentialRows

namespace RealRooted.Poisson

private theorem constantCoeff_exp_linear_sub_one (b : ℝ) :
    PowerSeries.constantCoeff
      ((PowerSeries.exp ℝ).subst (PowerSeries.C b * PowerSeries.X) - 1) = 0 := by
  have h0 : MvPowerSeries.constantCoeff
      (PowerSeries.C b * PowerSeries.X : PowerSeries ℝ) = 0 := by
    change PowerSeries.constantCoeff (PowerSeries.C b * PowerSeries.X) = 0
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero]
  rw [map_sub, PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, PowerSeries.constantCoeff_exp]
  simp only [map_one, sub_self]

private theorem derivative_exp_linear_sub_one (b : ℝ) :
    PowerSeries.derivative
        ((PowerSeries.exp ℝ).subst (PowerSeries.C b * PowerSeries.X) - 1) =
      PowerSeries.C b + PowerSeries.C 0 * PowerSeries.X + PowerSeries.C b *
        ((PowerSeries.exp ℝ).subst (PowerSeries.C b * PowerSeries.X) - 1) := by
  rw [map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)),
    PowerSeries.derivative_exp, PowerSeries.derivative_C_mul_X]
  simp only [map_zero, zero_mul, add_zero, sub_zero]
  ring

private theorem starCPow_affine_eq_exponentialSubstitution (a b : ℝ) (n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X) n =
      exponentialSubstitution
        ((PowerSeries.exp ℝ).subst (PowerSeries.C b * PowerSeries.X) - 1)
        ((X + C a) ^ n) := by
  induction n with
  | zero =>
    rw [derivProductPow_zero, pow_zero,
      exponentialSubstitution_one (constantCoeff_exp_linear_sub_one b)]
  | succ n ih =>
    rw [starCPow_affine_succ, ih, pow_succ',
      exponentialSubstitution_linear_mul (constantCoeff_exp_linear_sub_one b)
        (derivative_exp_linear_sub_one b)]
    simp only [map_zero, zero_mul, add_zero]

private theorem insertionRow_affine_linear (a : ℝ) (n : ℕ) :
    insertionRow (affineBlockWeights (PowerSeries.C a * PowerSeries.X) PowerSeries.X) n =
      (X + C a) ^ n := by
  rw [insertionRow_affineBlockWeights_eq_exponential (by simp) (by simp)]
  have he : PowerSeries.map C (PowerSeries.C a * PowerSeries.X) +
      PowerSeries.C X * PowerSeries.map C PowerSeries.X =
        PowerSeries.C (X + C a) * PowerSeries.X := by
    simp only [map_mul, PowerSeries.map_C, PowerSeries.map_X, map_add]
    ring
  rw [he, ← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst,
    factorialCoeff_rescale_exp]

/-- The `n`th affine Poisson power is `n! [z^n] exp(a z + x(exp(b z) - 1))`,
for arbitrary real parameters, including every degenerate constant and zero case. -/
theorem starCPow_affine_eq_factorialCoeff_exp (a b : ℝ) (n : ℕ) :
    derivProductPow X (fun k => 1 ^ k / (k.factorial : ℝ)) (C a + C b * X) n =
      factorialCoeff ((PowerSeries.exp ℝ[X]).subst
        (PowerSeries.C (C a) * PowerSeries.X + PowerSeries.C X * PowerSeries.map C
          ((PowerSeries.exp ℝ).subst (PowerSeries.C b * PowerSeries.X) - 1))) n := by
  rw [starCPow_affine_eq_exponentialSubstitution, ← insertionRow_affine_linear,
    exponentialSubstitution_insertionRow (by simp) (by simp)
      (constantCoeff_exp_linear_sub_one b), PowerSeries.X_subst,
    insertionRow_affineBlockWeights_eq_exponential (by simp)
      (constantCoeff_exp_linear_sub_one b)]
  simp only [map_mul, PowerSeries.map_C, PowerSeries.map_X]

end RealRooted.Poisson
