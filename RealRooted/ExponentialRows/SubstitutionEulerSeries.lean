module

public import RealRooted.ExponentialRows.SubstitutionRows
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionMixedExamples
import RealRooted.ExponentialRows.SubstitutionLimits
import RealRooted.Mathlib.Analysis.SpecialFunctions.Choose
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-!
# Entire inverse-Euler exponential substitutions

For every `γ ≥ 0`, the formal series with positive-degree coefficients
`1 / (k! (k + γ))` preserves PF polynomials and directed weak interlacing.
The proof takes coefficient limits of the polynomial mixed-symbol theorem
applied to `(1 + X / N)^N`. For `γ = 1`, multiplication by `X` gives
`exp X - 1 - X`, the quotient interpretation in issue #2677.

Source: the polynomial and entire families in RealRooted issue #2677,
https://github.com/PerAlexandersson/RealRooted/issues/2677.
-/

@[expose] public section

open Polynomial Filter Topology

namespace RealRooted.ExponentialRows

/-- The zero-constant entire formal series with coefficients `1 / (k! (k + γ))`. -/
noncomputable def eulerExponentialSeries (γ : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (1 / (k.factorial : ℝ)) / (k + γ)

/-- The entire inverse-Euler series has zero constant coefficient. -/
theorem constantCoeff_eulerExponentialSeries (γ : ℝ) :
    PowerSeries.constantCoeff (eulerExponentialSeries γ) = 0 := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eulerExponentialSeries,
    PowerSeries.coeff_mk, ite_true]

/-- The positive-degree coefficients of the entire inverse-Euler series. -/
theorem coeff_eulerExponentialSeries_succ (γ : ℝ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (eulerExponentialSeries γ) =
      (1 / ((k + 1).factorial : ℝ)) / (k + 1 + γ) := by
  simp only [eulerExponentialSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false,
    Nat.cast_add, Nat.cast_one]

/-- Binomial approximations of the exponential as real polynomials. -/
private noncomputable def binomialApproximation (n : ℕ) : ℝ[X] :=
  (1 + C (n : ℝ)⁻¹ * X) ^ n

/-- Every binomial approximation is a PF polynomial, including `n = 0`. -/
private theorem isPFPolynomial_binomialApproximation (n : ℕ) :
    IsPFPolynomial (binomialApproximation n) := by
  have hpf : IsPFPolynomial (1 + C (n : ℝ)⁻¹ * X) := by
    apply IsPFPolynomial.of_realRooted_nonneg
      (hasNonnegCoeffs_one.add (hasNonnegCoeffs_C_mul (by positivity) hasNonnegCoeffs_X))
    apply Splits.of_natDegree_le_one
    compute_degree
  exact hpf.pow n

/-- Each coefficient of the binomial approximation has the standard choose formula. -/
private theorem coeff_binomialApproximation (n k : ℕ) :
    (binomialApproximation n).coeff k = (n.choose k : ℝ) * ((n : ℝ)⁻¹) ^ k := by
  have heq : binomialApproximation n = ((1 + X) ^ n).comp (C (n : ℝ)⁻¹ * X) := by
    simp only [binomialApproximation, pow_comp, add_comp, one_comp, X_comp]
  rw [heq, comp_C_mul_X_coeff, coeff_one_add_X_pow]

/-- The polynomial Euler primitives of binomial approximations converge coefficientwise. -/
private theorem tendsto_coeff_eulerPrimitive_binomial (γ : ℝ) (k : ℕ) :
    Tendsto (fun n => PowerSeries.coeff k
      (eulerPrimitive γ (binomialApproximation n) : PowerSeries ℝ)) atTop
      (𝓝 (PowerSeries.coeff k (eulerExponentialSeries γ))) := by
  cases k with
  | zero =>
    simp only [coeff_coe, coeff_zero_eulerPrimitive,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_eulerExponentialSeries]
    exact tendsto_const_nhds
  | succ k =>
    simp only [coeff_coe, coeff_eulerPrimitive_succ, coeff_binomialApproximation,
      coeff_eulerExponentialSeries_succ]
    exact (Nat.tendsto_choose_mul_inv_pow_atTop (k + 1)).div_const _

/-- Every entire inverse-Euler exponential series preserves PF polynomials,
for all nonnegative real `γ`, including `γ = 0`. -/
theorem isPFPolynomial_exponentialSubstitution_eulerExponential {γ : ℝ} (hγ : 0 ≤ γ)
    {p : ℝ[X]} (hp : IsPFPolynomial p) :
    IsPFPolynomial (exponentialSubstitution (eulerExponentialSeries γ) p) := by
  apply isPFPolynomial_exponentialSubstitution_of_coeff_tendsto
    (B := fun n => (eulerPrimitive γ (binomialApproximation n) : PowerSeries ℝ))
    (fun n => by
      simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe] using
        coeff_zero_eulerPrimitive γ (binomialApproximation n))
    (constantCoeff_eulerExponentialSeries γ) (tendsto_coeff_eulerPrimitive_binomial γ)
    (fun n {p} hp => isPFPolynomial_exponentialSubstitution_eulerPrimitive hγ
      (isPFPolynomial_binomialApproximation n) hp)
    hp

/-- The entire inverse-Euler exponential substitutions preserve every directed
weak PF interlacing, including zero and degree-dropping outputs. -/
theorem interl_exponentialSubstitution_eulerExponential {γ : ℝ} (hγ : 0 ≤ γ)
    {f g : ℝ[X]} (hf : IsPFPolynomial f) (hg : IsPFPolynomial g) (hfg : Interl f g) :
    Interl (exponentialSubstitution (eulerExponentialSeries γ) f)
      (exponentialSubstitution (eulerExponentialSeries γ) g) := by
  apply interl_exponentialSubstitution_of_coeff_tendsto
    (B := fun n => (eulerPrimitive γ (binomialApproximation n) : PowerSeries ℝ))
    (fun n => by
      simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe] using
        coeff_zero_eulerPrimitive γ (binomialApproximation n))
    (constantCoeff_eulerExponentialSeries γ) (tendsto_coeff_eulerPrimitive_binomial γ)
    (fun n {p} hp => isPFPolynomial_exponentialSubstitution_eulerPrimitive hγ
      (isPFPolynomial_binomialApproximation n) hp)
    (fun n {f g} hf hg hfg => interl_exponentialSubstitution_eulerPrimitive hγ
      (isPFPolynomial_binomialApproximation n) hf hg hfg) hf hg hfg

/-- At `γ = 1`, the inverse-Euler exponential series is the formal quotient
`(exp X - 1 - X) / X`; this identity does not divide formal series. -/
theorem X_mul_eulerExponentialSeries_one :
    PowerSeries.X * eulerExponentialSeries 1 = PowerSeries.exp ℝ - 1 - PowerSeries.X := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    norm_num [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_exp, PowerSeries.coeff_X]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases k with
    | zero =>
      norm_num [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_eulerExponentialSeries, PowerSeries.coeff_exp, PowerSeries.coeff_X]
    | succ k =>
      rw [coeff_eulerExponentialSeries_succ]
      simp only [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, Nat.succ_ne_zero,
        ite_false, sub_zero, PowerSeries.coeff_X, Nat.succ.injEq, Nat.succ_ne_zero,
        ite_false, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        map_div₀, map_one]
      field_simp
      norm_num
      ring

/-- Entire inverse-Euler substitution preserves each PF input exponential row,
without coefficient sign restrictions on either input series. -/
theorem insertionRow_isPFPolynomial_eulerExponential_subst {A B : PowerSeries ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0)
    (n : ℕ) (hrow : IsPFPolynomial (insertionRow (affineBlockWeights A B) n)) :
    IsPFPolynomial (insertionRow (affineBlockWeights A
      ((eulerExponentialSeries γ).subst B)) n) := by
  rw [← exponentialSubstitution_insertionRow hA hB (constantCoeff_eulerExponentialSeries γ)]
  exact isPFPolynomial_exponentialSubstitution_eulerExponential hγ hrow

/-- Every directed interlacing of PF rows survives entire inverse-Euler substitution. -/
theorem insertionRow_interl_eulerExponential_subst {A B : PowerSeries ℝ}
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hA : PowerSeries.constantCoeff A = 0) (hB : PowerSeries.constantCoeff B = 0)
    {m n : ℕ} (hm : IsPFPolynomial (insertionRow (affineBlockWeights A B) m))
    (hn : IsPFPolynomial (insertionRow (affineBlockWeights A B) n))
    (hinterl : Interl (insertionRow (affineBlockWeights A B) m)
      (insertionRow (affineBlockWeights A B) n)) :
    Interl (insertionRow (affineBlockWeights A ((eulerExponentialSeries γ).subst B)) m)
      (insertionRow (affineBlockWeights A ((eulerExponentialSeries γ).subst B)) n) := by
  rw [← exponentialSubstitution_insertionRow hA hB (constantCoeff_eulerExponentialSeries γ),
    ← exponentialSubstitution_insertionRow hA hB (constantCoeff_eulerExponentialSeries γ)]
  exact interl_exponentialSubstitution_eulerExponential hγ hm hn hinterl

end RealRooted.ExponentialRows
