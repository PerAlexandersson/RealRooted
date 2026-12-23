module

import RealRooted.EulerOperator.Pencil
public import RealRooted.MultiplierSequence.Bidiagonal
import RealRooted.WangYeh.Affine

/-!
# The Wang--Yeh coefficient-bidiagonal PF criterion

This module derives Wang and Yeh's polynomial Pólya-frequency corollary from
the affine real-rootedness criterion. The affine determinant condition is
paired with nonnegativity of the output coefficients; no global sign condition
is imposed on the two coefficient-weight sequences.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- **Wang--Yeh coefficient-bidiagonal PF criterion.** An affine
coefficient-bidiagonal transform of a PF polynomial is again PF when the
affine determinant has the correct sign and the output coefficients are
nonnegative. -/
theorem IsPFPolynomial.wangYeh_bidiagonal
    {p : ℝ[X]} {a b c d : ℝ} (hp : IsPFPolynomial p)
    (hdet : b * c ≤ a * d)
    (hout : HasNonnegCoeffs
      (bidiagonalOperator (fun k => b + d * (k : ℝ))
        (fun k => a + c * (k : ℝ)) p)) :
    IsPFPolynomial
      (bidiagonalOperator (fun k => b + d * (k : ℝ))
        (fun k => a + c * (k : ℝ)) p) := by
  refine IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits hout ?_
  by_cases hdeg : p.natDegree = 0
  · refine .inr (.of_natDegree_le_one ?_)
    simpa [hdeg] using natDegree_bidiagonalOperator_le
      (fun k => b + d * (k : ℝ)) (fun k => a + c * (k : ℝ)) p
  · have hstrictInterl : StrictInterl p (theta p) :=
      strictInterl_self_theta_of_natDegree_ne_zero hp hdeg
    have hsplit := wangYehAffine_eq_zero_or_splits
      (f := theta p) (g := p) (a := d) (b := c) (c := b) (d := a)
      hstrictInterl
      ((theta_preserves_pf hp).hasNonnegCoeffs.pos_leadingCoeff hstrictInterl.2.1.1)
      (hp.hasNonnegCoeffs.pos_leadingCoeff (by rintro rfl; simp at hdeg))
      (by simpa [mul_comm] using hdet)
    rw [bidiagonalOperator_affine_weights]
    simpa [theta, add_comm] using hsplit

end RealRooted
