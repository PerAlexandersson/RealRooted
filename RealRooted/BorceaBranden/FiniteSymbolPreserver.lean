module

import RealRooted.BorceaBranden.FiniteSymbolDegree
import RealRooted.BorceaBranden.FiniteSymbolProduct
import RealRooted.BorceaBranden.FiniteSymbolReconstruction
import RealRooted.BoundarySpecializationRight
import RealRooted.LiebSokalPointwise
public import RealRooted.Mathlib.Algebra.MvPolynomial.Stability.Symbol
public import RealRooted.MultivariateStability

/-!
# Finite algebraic symbols preserve stability

This module follows the proof of Borcea--Branden, arXiv:0809.0401,
Lemma 2.2: reciprocate the source block of the algebraic symbol, multiply by
the input in a third block, contract the paired source/input variables,
specialize the remaining non-target variables at zero, and reconstruct the
operator value.
-/

public section

namespace RealRooted.BorceaBranden

noncomputable section

/-- A linear operator on multiaffine polynomials preserves upper-half-plane
stability up to zero when its finite algebraic symbol is stable. Target
variables are unrestricted. This is Borcea--Branden, Lemma 2.2, specialized
to the multiaffine degree box. -/
theorem finiteSymbol_preserves_stability
    {sigma tau : Type*} [Fintype sigma]
    (T : MvPolynomial.degreeOfLE sigma ℂ (fun _ => 1) →ₗ[ℂ]
      MvPolynomial tau ℂ)
    (hSymbol : MvUpperHalfPlaneStable
      (MvPolynomial.algebraicSymbol (fun _ : sigma => 1) T))
    (f : MvPolynomial.degreeOfLE sigma ℂ (fun _ => 1))
    (hf : MvUpperHalfPlaneStable f.1) :
    MvUpperHalfPlaneStableOrZero (T f) := by
  classical
  have hThreeBlock : MvUpperHalfPlaneStable (paperThreeBlock T f) := by
    rw [paperThreeBlock_eq_normalizedReciprocal_mul_input]
    exact ((hSymbol.signedMultiaffineReciprocalRight
      fun i ↦ MvPolynomial.degreeOf_algebraicSymbol_one_inr_le T i).C_mul
        (pow_ne_zero _ (by norm_num))).rename.mul hf.rename
  have hPaired (k : sigma ⊕ sigma) : (paperThreeBlock T f).degreeOf (Sum.inr k) ≤ 1 := by
    rcases k with i | i
    · exact (paperThreeBlock_paired_degree_le_one T f i).1
    · exact (paperThreeBlock_paired_degree_le_one T f i).2
  rw [← specializeRight_zero_paperDifferentialSum T f,
    ← specializeRight_zero_rename_paperTargetInputEmbedding,
    ← contractMappedVariablePairs_paperThreeBlock T f]
  rcases hThreeBlock.contractMappedVariablePairs_zero_or_of_degreeOf_le_one _ _
    (differentialVariableOrder sigma) fun i _ ↦ paperThreeBlock_paired_degree_le_one T f i
    with h | h
  · left
    simp [h, specializeRight]
  · exact h.specializeRight_zero_or_of_degreeOf_le_one fun k ↦
      degreeOf_contractMappedVariablePairs_le_one _ _ _ _ _ (hPaired k)

end

end RealRooted.BorceaBranden
