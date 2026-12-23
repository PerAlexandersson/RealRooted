module

public import RealRooted.BorceaBranden.Applications.HarmonicSubstitution.BFJOutput
import RealRooted.BoundarySpecializationGeneral
public import RealRooted.HermiteBiehler.Basic

/-!
# Stability of the BFJ output

This file derives weak univariate upper-half-plane stability of the
dehomogenized BFJ coefficient by specializing its second variable to one.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- The dehomogenized BFJ coefficient is zero or upper-half-plane stable. -/
theorem MvUpperHalfPlaneStable.bfjOutput_zero_or
    {P Q : MvPolynomial (Fin 2) ℂ} {b : ℕ}
    (hP : MvUpperHalfPlaneStable P) (hQ : MvUpperHalfPlaneStable Q)
    (hhom : Q.IsHomogeneous b) :
    MvPolynomial.bfjOutput P Q b = 0 ∨
      IsUpperHalfPlaneStable (MvPolynomial.bfjOutput P Q b) := by
  have hupdate (z : ℂ) :
      Function.update ![z, Complex.I] (1 : Fin 2) ((1 : ℝ) : ℂ) = ![z, (1 : ℂ)] := by
    funext i
    fin_cases i <;> simp
  rcases (hP.bfjCoefficient_zero_or hQ hhom).specializeAt_real_general (1 : Fin 2) 1 with
    hzero | hstable
  · refine Or.inl (Polynomial.funext fun z => ?_)
    rw [MvPolynomial.eval_bfjOutput]
    have hz := congrArg (MvPolynomial.eval ![z, Complex.I]) hzero
    simp only [MvPolynomial.eval_specializeAt, hupdate] at hz
    simpa using hz
  · refine Or.inr fun z hz => ?_
    rw [MvPolynomial.eval_bfjOutput]
    simpa only [MvPolynomial.eval_specializeAt, hupdate] using
      hstable ![z, Complex.I] fun i => by fin_cases i <;> simp [hz]

end

end RealRooted
