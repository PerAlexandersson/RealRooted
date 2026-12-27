module

public import RealRooted.EulerianCompletion
import RealRooted.EulerOperator.Polar.Pencil
import RealRooted.WagnerRightSum
import RealRooted.Derivative.Interlacing
import RealRooted.Derivative.Algebra

/-!
# Interlacing for the lowering Euler step

This module keeps the heavier interlacing dependencies separate from the
algebraic and coefficientwise lowering-Euler API in `EulerianCompletion`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- At the tight degree boundary, the lowering Euler step precedes a
nonnegative self-reciprocal input. -/
theorem loweringEulerStep_strictInterl_self_of_reflect {M : ℕ} {p : ℝ[X]}
    (hM : 2 ≤ M) (hp : IsPFPolynomial p)
    (hpdeg : p.natDegree = M) (hconst : p.coeff 0 ≠ 0)
    (hsym : p.reflect M = p) :
    StrictInterl (loweringEulerStep M p) p := by
  have hp0 : p ≠ 0 := fun hzero ↦ hconst (by simp [hzero])
  have hshift : 2 ≤ (reciprocalShift M p).natDegree := by rwa [reciprocalShift, hsym, hpdeg]
  have hpolar : StrictInterl (polarTheta M p) p :=
    strictInterl_polarTheta_self hp hpdeg.le (by lia)
  have hderiv : StrictInterl p.derivative p :=
    (derivative_interlaces_of_natDegree_ne_zero (hp.ne_zero_and_splits hp0).2
      (by lia)).toStrictInterl
  have hcore := StrictInterl.add_of_right_of_posLeadingCoeff hpolar hderiv
    ((polarTheta_preserves_pf hp hpdeg.le).hasNonnegCoeffs.pos_leadingCoeff hpolar.1.1)
    ((hp.hasNonnegCoeffs.pos_leadingCoeff hp0).derivative (by lia))
  rwa [show loweringEulerStep M p = polarTheta M p + p.derivative by
    simp [loweringEulerStep, polarTheta, theta]
    ring]

end RealRooted
