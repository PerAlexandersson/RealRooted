module

public import RealRooted.Basic.Coefficients
public import RealRooted.Mathlib.Algebra.MvPolynomial.Nonnegative
public import RealRooted.SamePhaseStability

/-!
# Nonnegative common-phase restrictions

This file proves the coefficientwise nonnegativity of common-phase
restrictions without importing stability or root-location machinery.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- Nonnegative weights and multivariate coefficients give a univariate
polynomial with nonnegative coefficients. -/
theorem commonPhaseRestriction_hasNonnegCoeffs {σ : Type*}
    {P : MvPolynomial σ ℝ} (hP : MvPolynomial.HasNonnegCoeffs P)
    (wt : σ → ℝ) (hwt : ∀ i, 0 ≤ wt i) :
    HasNonnegCoeffs (commonPhaseRestriction wt P) := by
  rw [MvPolynomial.as_sum P]
  simp only [commonPhaseRestriction, map_sum, MvPolynomial.eval₂Hom_monomial]
  exact hasNonnegCoeffs_finsetSum _ _ fun d _ => (hasNonnegCoeffs_C (hP d)).mul <|
    hasNonnegCoeffs_finsetProd _ _ fun i _ =>
      (hasNonnegCoeffs_C_mul (hwt i) hasNonnegCoeffs_X).pow (d i)

end

end RealRooted
