module

public import RealRooted.ExponentialRows.AdmissibleMarkedSeries
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.Substitution
import RealRooted.ExponentialRows.SubstitutionPolynomial
import RealRooted.ExponentialRows.SubstitutionComposition
import RealRooted.Mathlib.RingTheory.PowerSeries.NegativePowerDegree
import RealRooted.Mathlib.RingTheory.PowerSeries.FiniteSubstitution
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import RealRooted.ArrayPolynomialSchur
import RealRooted.GarloffWagner.KreinExpansion
import Mathlib.Tactic

/-!
# Coefficients and degrees of singleton exponential rows

The parameter coefficients of `n! [z^n] exp(z + t B(z))` are
`n! / k! [z^n] exp(z) B(z)^k`. A positive linear coefficient of a nonnegative
marked series makes every coefficient through degree `n` positive.
For the zero-constant part of a PF polynomial, substitution preservation also
gives PF rows and directed consecutive interlacing.

Source: unpublished manuscript, the factored marked-series theorem,
https://github.com/PerAlexandersson/RealRooted/issues/2685.
-/

public section

open Polynomial Finset

noncomputable section

namespace RealRooted.ExponentialRows

/-- The singleton row is the exponential substitution image of `(1 + X)^n`. -/
theorem singletonExponentialRow_eq_substitution {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n : ℕ) :
    singletonExponentialRow B n = exponentialSubstitution B ((1 + X) ^ n) := by
  have h := exponentialSubstitution_insertionRow
    (A := PowerSeries.X) (B := PowerSeries.X) (by simp) (by simp) hB n
  simpa only [PowerSeries.X_subst, insertionRow_affine_X_X,
    insertionRow_eq_singletonExponentialRow hB] using h.symm

/-- The empty singleton exponential row is one. -/
@[simp] theorem singletonExponentialRow_zero {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) : singletonExponentialRow B 0 = 1 := by
  rw [← insertionRow_eq_singletonExponentialRow hB, insertionRow_zero]

/-- The constant coefficient of every singleton row is one. -/
@[simp] theorem coeff_zero_singletonExponentialRow {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n : ℕ) :
    (singletonExponentialRow B n).coeff 0 = 1 := by
  rw [← insertionRow_eq_singletonExponentialRow hB, insertionRow_affine_X_coeff_zero hB]

/-- Singleton exponential rows never vanish. -/
theorem singletonExponentialRow_ne_zero {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n : ℕ) : singletonExponentialRow B n ≠ 0 := by
  intro h
  have := coeff_zero_singletonExponentialRow hB n
  simp only [h, coeff_zero, zero_ne_one] at this

/-- The parameter degree cannot exceed the coefficient index. -/
theorem natDegree_singletonExponentialRow_le {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n : ℕ) :
    (singletonExponentialRow B n).natDegree ≤ n := by
  rw [singletonExponentialRow_eq_substitution hB]
  exact (natDegree_exponentialSubstitution_le hB _).trans
    (by simp only [natDegree_pow, add_comm (1 : ℝ[X]) X,
      natDegree_add_one, natDegree_X, mul_one, le_refl])

/-- An unscaled kernel coefficient has the usual `1 / k!` coefficient. -/
private theorem coeff_coeff_exponentialKernel {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n k : ℕ) :
    (PowerSeries.coeff n (exponentialKernel B)).coeff k =
      (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (B ^ k) := by
  have h := coeff_exponentialKernelRow hB n k
  simp only [exponentialKernelRow, factorialCoeff, coeff_C_mul] at h
  apply mul_left_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0)
  simpa only [mul_assoc] using h

/-- Exact parameter coefficient of the literal singleton exponential. -/
theorem coeff_singletonExponentialRow {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (n k : ℕ) :
    (singletonExponentialRow B n).coeff k =
      (n.factorial : ℝ) * (k.factorial : ℝ)⁻¹ *
        PowerSeries.coeff n (PowerSeries.exp ℝ * B ^ k) := by
  rw [← insertionRow_eq_singletonExponentialRow hB, insertionRow_eq_factorialCoeff,
    insertionSeries_affineBlockWeights (by simp) hB, PowerSeries.X_subst,
    factorialCoeff, coeff_C_mul, PowerSeries.coeff_mul, finsetSum_coeff,
    PowerSeries.coeff_mul, mul_sum, mul_sum]
  apply sum_congr rfl
  intro ij _
  rw [PowerSeries.coeff_map, coeff_C_mul, coeff_coeff_exponentialKernel hB]
  ring

/-- A nonnegative marked series with positive linear coefficient gives
positive parameter coefficients throughout each row's degree interval. -/
theorem coeff_singletonExponentialRow_pos {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hnn : ∀ j, 0 ≤ PowerSeries.coeff j B)
    (hpos : 0 < PowerSeries.coeff 1 B) {n k : ℕ} (hk : k ≤ n) :
    0 < (singletonExponentialRow B n).coeff k := by
  rw [coeff_singletonExponentialRow hB]
  apply mul_pos (by positivity)
  rw [mul_comm (PowerSeries.exp ℝ)]
  apply (PowerSeries.coeff_pow_mul_zero_and_pos B (PowerSeries.exp ℝ) 1 hnn
    (by
      intro j hj
      have hj0 : j = 0 := by lia
      simpa only [hj0, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hB) hpos
    (by intro j; rw [PowerSeries.coeff_exp]; positivity) k).2 n
  simpa only [one_mul] using hk

/-- Positive linear marked activity makes the parameter degree exactly `n`. -/
theorem natDegree_singletonExponentialRow {B : PowerSeries ℝ}
    (hB : PowerSeries.constantCoeff B = 0) (hnn : ∀ j, 0 ≤ PowerSeries.coeff j B)
    (hpos : 0 < PowerSeries.coeff 1 B) (n : ℕ) :
    (singletonExponentialRow B n).natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero (natDegree_singletonExponentialRow_le hB n)
    (coeff_singletonExponentialRow_pos hB hnn hpos le_rfl).ne'

/-- The zero-constant part of a polynomial is a substitutable marked series. -/
theorem constantCoeff_polynomial_sub (P : ℝ[X]) :
    PowerSeries.constantCoeff ((P - C (P.coeff 0) : ℝ[X]) : PowerSeries ℝ) = 0 := by
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe,
    coeff_sub, coeff_C_zero, sub_self]

/-- The zero-constant part of a PF polynomial has nonnegative coefficients. -/
theorem _root_.RealRooted.IsPFPolynomial.coeff_polynomial_sub_nonneg {P : ℝ[X]}
    (hP : RealRooted.IsPFPolynomial P) (j : ℕ) :
    0 ≤ PowerSeries.coeff j ((P - C (P.coeff 0) : ℝ[X]) : PowerSeries ℝ) := by
  rw [coeff_coe, coeff_sub, coeff_C]
  split_ifs with hj
  · subst j
    simp only [sub_self, le_refl]
  · simpa only [sub_zero] using hP.hasNonnegCoeffs j

/-- PF polynomial symbols give PF singleton exponential rows. -/
theorem isPFPolynomial_singletonExponentialRow {P : ℝ[X]}
    (hP : RealRooted.IsPFPolynomial P) (n : ℕ) :
    RealRooted.IsPFPolynomial
      (singletonExponentialRow ((P - C (P.coeff 0) : ℝ[X]) : PowerSeries ℝ) n) := by
  rw [singletonExponentialRow_eq_substitution (constantCoeff_polynomial_sub P)]
  exact isPFPolynomial_exponentialSubstitution_polynomial hP
    (by simpa only [add_comm (1 : ℝ[X]) X] using isPFPolynomial_X_add_one_pow n)

/-- PF polynomial symbols preserve the directed ordering of consecutive
singleton rows. This relation alone allows repeated and common roots. -/
theorem strictInterl_singletonExponentialRow {P : ℝ[X]}
    (hP : RealRooted.IsPFPolynomial P) (n : ℕ) :
    StrictInterl
      (singletonExponentialRow ((P - C (P.coeff 0) : ℝ[X]) : PowerSeries ℝ) n)
      (singletonExponentialRow ((P - C (P.coeff 0) : ℝ[X]) : PowerSeries ℝ) (n + 1)) := by
  have hseed : Interl ((1 + X : ℝ[X]) ^ n) ((1 + X) ^ (n + 1)) := by
    have h := strictInterl_self_X_sub_C_mul
      (pow_ne_zero n (by simpa only [C_1, add_comm] using X_add_C_ne_zero (1 : ℝ)))
      (by simpa only [add_comm (1 : ℝ[X]) X] using
        (isPFPolynomial_X_add_one_pow n).splits) (-1)
    simpa [pow_succ, sub_eq_add_neg, mul_comm, add_comm] using h.toInterl
  rw [singletonExponentialRow_eq_substitution (constantCoeff_polynomial_sub P),
    singletonExponentialRow_eq_substitution (constantCoeff_polynomial_sub P)]
  apply (interl_exponentialSubstitution_polynomial hP
    (by simpa only [add_comm (1 : ℝ[X]) X] using isPFPolynomial_X_add_one_pow n)
    (by simpa only [add_comm (1 : ℝ[X]) X] using isPFPolynomial_X_add_one_pow (n + 1))
    hseed).toStrictInterl_of_ne
  · rw [← singletonExponentialRow_eq_substitution (constantCoeff_polynomial_sub P)]
    exact singletonExponentialRow_ne_zero (constantCoeff_polynomial_sub P) n
  · rw [← singletonExponentialRow_eq_substitution (constantCoeff_polynomial_sub P)]
    exact singletonExponentialRow_ne_zero (constantCoeff_polynomial_sub P) (n + 1)

end RealRooted.ExponentialRows
