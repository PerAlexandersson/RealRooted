module

import RealRooted.BalancedRunTransformation.Preservation
import RealRooted.OperatorInterlacingUpgrade
public import RealRooted.BalancedRunTransformation

/-!
# Interlacing preservation for the balanced run transformation

This file specializes the monomial-chain operator upgrade to the balanced run
kernel.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The balanced run transform preserves oriented interlacing on its
increasing-degree range. -/
theorem strictInterl_balancedRunTransform
    {n : ℕ} (hn : 2 ≤ n) {f g : ℝ[X]}
    (hfg : StrictInterl f g)
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g)
    (hgdeg : g.natDegree ≤ (n + 1) / 2) :
    StrictInterl (balancedRunTransform n f) (balancedRunTransform n g) := by
  let T := balancedRunTransformLinearMap n
  let D := (n + 1) / 2
  have hD : 2 * D ≤ n + 1 := by dsimp [D]; grind
  have hTnn : ∀ ⦃p : ℝ[X]⦄, HasNonnegCoeffs p → HasNonnegCoeffs (T p) := fun p hp => by
    simpa [T] using hp.balancedRunTransform (n := n)
  have hTrr : ∀ ⦃p : ℝ[X]⦄, IsPFPolynomial p → p ≠ 0 →
      p.natDegree ≤ D → T p ≠ 0 ∧ (T p).Splits := by
    intro p hp hp0 hpdeg
    have hpn : p.natDegree ≤ n := hpdeg.trans (by lia)
    exact ⟨by simpa [T] using balancedRunTransform_ne_zero hp.hasNonnegCoeffs hp0 hpn,
      by simpa [T] using (IsPFPolynomial.balancedRunTransform hn hp hpdeg).splits⟩
  simpa [T, D] using strictInterl_map_of_pfShift hfg hf hg hgdeg hTnn hTrr
    (preservesPFShiftInterlacingOnDegree_of_monomials hTnn hTrr fun m hm => by
      simpa [T] using strictInterl_balancedRunPolynomial_succ_of_two_mul_add_one_le n m
        (by lia))

end RealRooted
