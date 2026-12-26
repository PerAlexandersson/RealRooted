module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Tactic.FinCases
public import RealRooted.Basic.Coefficients
public import RealRooted.Mathlib.Algebra.MvPolynomial.Nonnegative

/-!
# Univariate bridges for nonnegative multivariate coefficients

This file connects coefficientwise nonnegativity for multivariate and
univariate polynomials and records its compatibility with homogenization.
-/

public section

open Polynomial

namespace MvPolynomial.HasNonnegCoeffs

/-- The unique-variable equivalence preserves coefficientwise
nonnegativity. -/
theorem uniqueAlgEquiv {σ : Type*} [Unique σ] {P : MvPolynomial σ ℝ}
    (hP : MvPolynomial.HasNonnegCoeffs P) :
    RealRooted.HasNonnegCoeffs (MvPolynomial.uniqueAlgEquiv ℝ σ P) := by
  intro n
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  exact hP _

/-- Evaluating a bivariate polynomial at `(X, 1)` preserves coefficientwise
nonnegativity. -/
theorem aeval_X_one {P : MvPolynomial (Fin 2) ℝ}
    (hP : MvPolynomial.HasNonnegCoeffs P) :
    RealRooted.HasNonnegCoeffs
      (MvPolynomial.aeval ![Polynomial.X, 1] P) := by
  convert (hP.aeval (τ := Fin 1) (f := ![MvPolynomial.X 0, 1]) fun i => by
    fin_cases i
    · exact MvPolynomial.HasNonnegCoeffs.X 0
    · exact MvPolynomial.HasNonnegCoeffs.one).uniqueAlgEquiv using 1
  rw [← AlgEquiv.coe_toAlgHom, MvPolynomial.comp_aeval_apply]
  congr 2
  ext i
  fin_cases i <;> simp

end MvPolynomial.HasNonnegCoeffs

namespace RealRooted.HasNonnegCoeffs

/-- Homogenization preserves coefficientwise nonnegativity. -/
theorem homogenize {p : ℝ[X]} (hp : RealRooted.HasNonnegCoeffs p) (d : ℕ) :
    MvPolynomial.HasNonnegCoeffs (p.homogenize d) := by
  intro m
  rw [Polynomial.coeff_homogenize]
  split
  · exact hp _
  · exact le_rfl

end RealRooted.HasNonnegCoeffs
