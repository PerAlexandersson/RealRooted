module

public import RealRooted.PFPolynomial
public import RealRooted.Hermite.Poulain
import RealRooted.ExponentialRows.SubstitutionMixedPreserver
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Tactic

/-!
# PF polynomial outer symbols preserve the PF cone

We specialize the mixed-symbol preserver to the symbol `P(0) + (P - P(0))`.
The shared degree induction and closure argument include roots at zero.
Source: unpublished manuscript, RealRooted #2415, round four.
-/

public section

open Polynomial
open RealRooted.HermitePoulain

namespace RealRooted.ExponentialRows

/-- The two polynomial kernel rules imply PF preservation in every degree,
together with the positive-constant single-factor interlacing invariant. -/
theorem isPFPolynomial_map_and_strictInterl_of_polynomial_rule
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {P : ℝ[X]} (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hT1 : T 1 = 1) (hTdeg : ∀ p, (T p).natDegree ≤ p.natDegree)
    (hidentity : ∀ p, T (applyAsDifferentialOperator P p) =
      (T p).derivative + C (P.coeff 0) * T p)
    (hstep : ∀ p, T (X * p) = X * T (applyAsDifferentialOperator P.derivative p)) :
    (∀ {p}, IsPFPolynomial p → IsPFPolynomial (T p)) ∧
      ∀ {p}, IsPFPolynomial p → 0 < p.coeff 0 →
        ∀ r : ℝ, 0 < r → StrictInterl (T p) (T ((X + C r) * p)) := by
  have hΦ0 : (P - C (P.coeff 0)).coeff 0 = 0 := by
    simp only [coeff_sub, coeff_C_zero, sub_self]
  have hΦ : HasNonnegCoeffs (P - C (P.coeff 0)) := by
    intro j
    by_cases hj : j = 0
    · simp only [hj, hΦ0, le_refl]
    · simpa only [coeff_sub, coeff_C, ite_eq_right hj, sub_zero] using hP.hasNonnegCoeffs j
  have hder : (P - C (P.coeff 0)).derivative = P.derivative := by
    rw [derivative_sub, derivative_C, sub_zero]
  apply isPFPolynomial_map_and_strictInterl_of_mixed_symbol T
    (Φ := P - C (P.coeff 0)) (hP.hasNonnegCoeffs 0) zero_le_one le_rfl
    (by norm_num) hΦ0 hΦ hP hPne _ hTnn hTc hT1 hTdeg _ _
  · simp only [map_one, one_mul, map_zero, zero_mul, add_zero, add_sub_cancel]
  · intro p
    have h := hidentity p
    conv_lhs at h => arg 2; rw [show P = (P - C (P.coeff 0)) + C (P.coeff 0) by ring]
    rw [applyAsDifferentialOperator_add, applyAsDifferentialOperator_C, map_add,
      Polynomial.linearMap_C_mul] at h
    exact add_right_cancel h
  · simpa only [hder] using hstep

end RealRooted.ExponentialRows
