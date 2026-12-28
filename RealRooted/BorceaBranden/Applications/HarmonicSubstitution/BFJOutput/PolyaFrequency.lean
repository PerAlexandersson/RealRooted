module

import RealRooted.BorceaBranden.Applications.HarmonicSubstitution.BFJOutput.Stability
public import RealRooted.PFPolynomial
public import RealRooted.BorceaBranden.Applications.HarmonicSubstitution.BFJOutput

/-!
# PF certificates for the BFJ output

This file combines the coefficient-sign and stability interfaces for the
dehomogenized BFJ coefficient into a polynomial PF certificate.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- Stable homogeneous inputs with nonnegative coefficients have PF BFJ
output. -/
theorem MvRealStable.bfjOutput_isPF
    {P Q : MvPolynomial (Fin 2) ℝ} {b : ℕ}
    (hPstable : MvRealStable P) (hQstable : MvRealStable Q)
    (hQhom : Q.IsHomogeneous b)
    (hPnn : MvPolynomial.HasNonnegCoeffs P)
    (hQnn : MvPolynomial.HasNonnegCoeffs Q) :
    IsPFPolynomial (MvPolynomial.bfjOutput P Q b) := by
  refine IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits (hPnn.bfjOutput hQnn b) ?_
  have hout := MvUpperHalfPlaneStable.bfjOutput_zero_or hPstable hQstable
    (hQhom.map Complex.ofRealHom)
  rw [complexifyMv, complexifyMv, ← MvPolynomial.map_bfjOutput] at hout
  exact hout.imp (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp
    IsUpperHalfPlaneStable.splits_complexify

end

end RealRooted
