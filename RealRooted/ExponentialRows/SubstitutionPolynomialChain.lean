module

public import RealRooted.Hermite.Poulain
public import RealRooted.PFPolynomial
import RealRooted.ExponentialRows.SubstitutionDifferential
import RealRooted.ExponentialRows.SubstitutionSubproducts
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import RealRooted.PosCombo
import RealRooted.Hermite.PoulainSymbolDerivative
import RealRooted.Mathlib.Algebra.Polynomial.Splits.FinRoots
import Mathlib.Tactic

/-!
# Prefixes of a factored differential symbol

The endpoint-chain argument applies to every ordering of the linear factors
of a PF outer symbol. It therefore controls every single-factor deletion.
Source: unpublished manuscript, RealRooted #2415, round four.
-/

public section

open Polynomial Finset
open RealRooted.HermitePoulain

namespace RealRooted.ExponentialRows

/-- If a kernel intertwines `P(D)` with `D + P(0)`, lower-degree interlacing
preservation puts every differential-factor prefix before its seed image. -/
theorem interl_map_differential_prefix
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {P : ℝ[X]} {a : ℝ} (ha : 0 < a)
    (l : List ℝ) (hl : ∀ c ∈ l, 0 ≤ c)
    (hP : P = C a * (l.map (fun c => X + C c)).prod)
    (hP0 : 0 ≤ P.coeff 0)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hidentity : ∀ p, T (applyAsDifferentialOperator P p) =
      (T p).derivative + C (P.coeff 0) * T p)
    {D : ℕ}
    (hmap : ∀ {p}, IsPFPolynomial p → p.natDegree ≤ D → IsPFPolynomial (T p))
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D) :
    ∀ j ≤ l.length,
      Interl (T (applyAsDifferentialOperator
        ((l.take j).map (fun c => X + C c)).prod p)) (T p) := by
  have hlast : C a * T (applyAsDifferentialOperator
      (l.map (fun c => X + C c)).prod p) = (T p).derivative + C (P.coeff 0) * T p := by
    rw [← hidentity, hP, applyAsDifferentialOperator_C_mul, Polynomial.linearMap_C_mul]
  apply interl_map_differential_prefix_of_endpoint T l hl hTc hinterl hp hp0 hpdeg
  · have h := (interl_derivative_add_C_mul (hmap hp hpdeg) hP0).2
    rw [← hlast] at h
    have h' := h.C_mul_left_of_nonneg (inv_nonneg.mpr ha.le)
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha.ne', map_one, one_mul] using h'
  · intro hz
    have hh := hlast.symm
    rw [hz, mul_zero] at hh
    apply derivative_eq_zero.mp
    ext j
    have hj := congrArg (fun q : ℝ[X] => q.coeff j) hh
    simp only [coeff_add, coeff_C_mul, coeff_zero] at hj
    have hd := (hTnn p hp.hasNonnegCoeffs).derivative j
    have hn := mul_nonneg hP0 (hTnn p hp.hasNonnegCoeffs j)
    simpa only [coeff_zero] using (show (T p).derivative.coeff j = 0 by linarith)

/-- Lower-degree preservation and the polynomial-symbol identity place
`T(P'(D)p)` before `Tp`. Each deletion is a prefix after ordering its omitted
factor last. No positivity of the root parameters is required. -/
theorem interl_map_applyDifferential_derivative
    (T : ℝ[X] →ₗ[ℝ] ℝ[X]) {P : ℝ[X]} (hP : IsPFPolynomial P) (hPne : P ≠ 0)
    (hTnn : ∀ p, HasNonnegCoeffs p → HasNonnegCoeffs (T p))
    (hTc : ∀ p, (T p).coeff 0 = p.coeff 0)
    (hidentity : ∀ p, T (applyAsDifferentialOperator P p) =
      (T p).derivative + C (P.coeff 0) * T p)
    {D : ℕ}
    (hmap : ∀ {p}, IsPFPolynomial p → p.natDegree ≤ D → IsPFPolynomial (T p))
    (hinterl : ∀ {f g}, IsPFPolynomial f → IsPFPolynomial g →
      f.natDegree ≤ D → g.natDegree ≤ D → Interl f g → Interl (T f) (T g))
    {p : ℝ[X]} (hp : IsPFPolynomial p) (hp0 : 0 < p.coeff 0) (hpdeg : p.natDegree ≤ D) :
    Interl (T (applyAsDifferentialOperator P.derivative p)) (T p) := by
  have hP0 := hP.hasNonnegCoeffs 0
  have hend : Interl (T (applyAsDifferentialOperator P p)) (T p) := by
    rw [hidentity]
    exact (interl_derivative_add_C_mul (hmap hp hpdeg) hP0).2
  have hdeg (hz : T (applyAsDifferentialOperator P p) = 0) : (T p).natDegree = 0 := by
    rw [hidentity] at hz
    apply derivative_eq_zero.mp
    ext j
    have hj := congrArg (fun q : ℝ[X] => q.coeff j) hz
    simp only [coeff_add, coeff_C_mul, coeff_zero] at hj
    have hd := (hTnn p hp.hasNonnegCoeffs).derivative j
    have hn := mul_nonneg hP0 (hTnn p hp.hasNonnegCoeffs j)
    simpa only [coeff_zero] using (show (T p).derivative.coeff j = 0 by linarith)
  have hinv : inverseEuler 1 0 P.derivative = P.derivative := by
    ext j
    simp only [coeff_inverseEuler, zero_mul, add_zero, div_one]
  simpa only [hinv] using interl_map_applyDifferential_inverseEuler_derivative
    T hP hPne zero_lt_one le_rfl hTnn hTc hinterl hp hp0 hpdeg hend hdeg

end RealRooted.ExponentialRows
