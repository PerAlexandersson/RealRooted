module

public import RealRooted.PFPolynomial
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Linear-factor steps in the polynomial PF cone

This module packages the reusable order-theoretic step
`(D, F) ↦ (X + r) F + X D`. It is independent of the transforms and
combinatorial products that use it.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The linear-factor step combining a current polynomial `F` and a preceding
polynomial `D`. -/
def linearFactorStep (r : ℝ) (D F : ℝ[X]) : ℝ[X] :=
  (X + C r) * F + X * D

/-- If `D` precedes `F` in the PF cone, then `F` precedes their nonnegative
linear-factor step. -/
theorem interl_linearFactorStep {D F : ℝ[X]} {r : ℝ}
    (hr : 0 ≤ r) (hDF : Interl D F)
    (hD : IsPFPolynomial D) (hF : IsPFPolynomial F) :
    Interl F (linearFactorStep r D F) := by
  have hnn := hF.hasNonnegCoeffs
  have hXF : Interl F (X * F) := interl_mul_X_of_interl hF.interl_self hnn hnn
  have h := interl_add_right_of_common_left_of_nonneg
    (interl_add_right_of_common_left_of_nonneg
      (interl_mul_X_of_interl hDF hD.hasNonnegCoeffs hnn) hXF
      hD.X_mul.hasNonnegCoeffs hF.X_mul.hasNonnegCoeffs)
    (hF.interl_self.C_mul_right_of_nonneg hr)
    (hD.X_mul.hasNonnegCoeffs.add hF.X_mul.hasNonnegCoeffs)
    (hasNonnegCoeffs_C_mul hr hnn)
  convert h using 1
  rw [linearFactorStep]
  ring

/-- The nonnegative linear-factor step preserves the polynomial PF cone. -/
theorem linearFactorStep_isPF {D F : ℝ[X]} {r : ℝ}
    (hr : 0 ≤ r) (hDF : Interl D F)
    (hD : IsPFPolynomial D) (hF : IsPFPolynomial F) :
    IsPFPolynomial (linearFactorStep r D F) := by
  have hinterl := interl_linearFactorStep hr hDF hD hF
  have hnn : HasNonnegCoeffs (linearFactorStep r D F) := by
    rw [linearFactorStep]
    exact ((isPFPolynomial_X_add_C hr).mul hF).hasNonnegCoeffs.add
      hD.X_mul.hasNonnegCoeffs
  by_cases hF0 : F = 0
  · rw [linearFactorStep, hF0, mul_zero, zero_add]
    exact hD.X_mul
  rcases hinterl with hleft0 | hright0 | hstrict
  · exact False.elim (hF0 hleft0)
  · simpa [hright0] using IsPFPolynomial.zero
  · exact IsPFPolynomial.of_realRooted_nonneg hnn hstrict.2.1.2

end RealRooted
