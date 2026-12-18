module

import RealRooted.ClassicalHurwitzMatrix.Stability.Routh.ProperPosition
import RealRooted.SamePhaseInterlacing
public import RealRooted.WagnerX.ProperPosition
import RealRooted.ClassicalHurwitzMatrix.Stability.Routh
import RealRooted.ClassicalHurwitzMatrix.Stability.Parity
public import RealRooted.ClassicalHurwitzMatrix.Routh
public import RealRooted.ClassicalHurwitzMatrix.Stability
import RealRooted.HermiteBiehler.Hurwitz
import RealRooted.HermiteBiehler.Forward
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Reverse stability across one Routh step

This module reconstructs strict Hurwitz stability from a nonterminal stable
Routh reduction with positive pivot and the natural parity shape.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Strict stability of a nonterminal Routh reduction propagates back to the
source polynomial when the pivot and relevant leading coefficients are
positive. -/
theorem IsStrictlyHurwitzStable.oddEvenPolynomial_of_routhReducedPolynomial
    {c : ℝ} {odd even : ℝ[X]}
    (hred : IsStrictlyHurwitzStable (routhReducedPolynomial c odd even))
    (hc : 0 < c) (h0 : even.coeff 0 = c * odd.coeff 0)
    (hodd : HasPosLeadingCoeff odd)
    (hredPos : HasPosLeadingCoeff (routhReducedOddPart c odd even))
    (hshape : odd.natDegree =
        (routhReducedOddPart c odd even).natDegree + 1 ∨
      odd.natDegree = (routhReducedOddPart c odd even).natDegree) :
    IsStrictlyHurwitzStable (oddEvenPolynomial odd even) := by
  let red := routhReducedOddPart c odd even
  change IsStrictlyHurwitzStable (oddEvenPolynomial red odd) at hred
  obtain ⟨hinter, ⟨hrednn, hoddnn⟩, hodd0⟩ :
      StrictInterl red odd ∧ (HasNonnegCoeffs red ∧ HasNonnegCoeffs odd) ∧
        0 < odd.coeff 0 := by
    rcases hshape with h | h
    · exact ⟨hred.strictInterl_parts_of_evenShape hredPos hodd h,
        hred.hasNonnegCoeffs_parts_of_evenShape hredPos hodd h,
        (hred.coeff_zero_pos_parts_of_evenShape hredPos hodd h).2⟩
    · exact ⟨hred.strictInterl_parts_of_oddShape hredPos hodd h,
        hred.hasNonnegCoeffs_parts_of_oddShape hredPos hodd h,
        (hred.coeff_zero_pos_parts_of_oddShape hredPos hodd h).2⟩
  have heq : even = Polynomial.C c * odd + X * red :=
    even_eq_C_mul_odd_add_X_mul_routhReducedOddPart c odd even h0
  have hevennn : HasNonnegCoeffs even := by
    rw [heq]
    exact (hasNonnegCoeffs_C_mul hc.le hoddnn).add hrednn.X_mul
  have heven0 : even.coeff 0 ≠ 0 := by
    rw [h0]
    exact mul_ne_zero hc.ne' hodd0.ne'
  have hevenPos : HasPosLeadingCoeff even :=
    HasNonnegCoeffs.pos_leadingCoeff hevennn fun hevenZero =>
      heven0 (by simp [hevenZero])
  have hsourceInterl : StrictInterl odd even := by
    have hX := strictInterl_mul_X_of_strictInterl_of_nonneg hinter hrednn hoddnn
    have hsum := strictInterl_add_X_mul_of_strictInterl (hX.C_mul_left hc.ne')
      (hasPosLeadingCoeff_C_mul hc hodd) hredPos
    simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc.ne', Polynomial.C_1,
      one_mul, ← heq] using hsum.C_mul_left (inv_ne_zero hc.ne')
  have hHB := hermiteBiehlerForwardPos hevenPos hodd hsourceInterl
  have hright :=
    hermiteBiehlerStableToHurwitzOddEven hoddnn hevennn hHB
  have hno : ∀ r : ℝ, ¬ (odd.IsRoot r ∧ even.IsRoot r) := by
    rintro r ⟨hoddRoot, hevenRoot⟩
    rw [Polynomial.IsRoot.def, heq] at hevenRoot
    simp only [eval_add, eval_mul, eval_C, eval_X,
      show odd.eval r = 0 from hoddRoot, mul_zero, zero_add,
      mul_eq_zero] at hevenRoot
    rcases hevenRoot with rfl | hredRoot
    · exact hodd0.ne' (by
        simpa [← Polynomial.coeff_zero_eq_eval_zero] using hoddRoot)
    · exact hred.noCommonRoot_parts_of_hasNonnegCoeffs
        hredPos.ne_zero hrednn r ⟨hredRoot, hoddRoot⟩
  exact isStrictlyHurwitzStable_oddEvenPolynomial_of_rightHalfPlaneStable
    hright heven0 hno

end RealRooted
