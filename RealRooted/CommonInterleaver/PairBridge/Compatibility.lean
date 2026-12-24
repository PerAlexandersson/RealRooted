module

import RealRooted.CommonInterleaver.PairBridge.Reduction.CommonInterleaver
import RealRooted.AffineFamily
public import RealRooted.ObreschkoffContinuity
public import RealRooted.Basic.ProperPosition

/-!
# Common interleavers for nonnegative positive-combination pairs

Degree closeness and the ordered no-common case give a common interleaver for
every pair of nonnegative polynomials whose positive combinations are
real-rooted.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- An ordered positive-combo pair bridge plus the nonnegative degree-closeness
theorem gives the unordered pair bridge. -/
theorem posComboPairHasCommonInterleaver_of_orderedBridge_and_nonnegCoeffs
    (hordered :
      ∀ ⦃f g : ℝ[X]⦄,
        HasPosLeadingCoeff f →
        HasPosLeadingCoeff g →
        HasNonnegCoeffs f →
        HasNonnegCoeffs g →
        PosComboRealRooted f g →
        f.natDegree ≤ g.natDegree →
        g.natDegree ≤ f.natDegree + 1 →
        ∃ h : ℝ[X], StrictInterl f h ∧ StrictInterl g h)
    {f g : ℝ[X]}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfnn : HasNonnegCoeffs f) (hgnn : HasNonnegCoeffs g)
    (hfg : PosComboRealRooted f g) :
    ∃ h : ℝ[X], StrictInterl f h ∧ StrictInterl g h := by
  have hclose := natDegree_close_of_posComboRealRooted_of_nonnegCoeffs
    hfg hf_pos.ne_zero hg_pos.ne_zero hfnn hgnn
  rcases le_total f.natDegree g.natDegree with hdeg | hdeg
  · exact hordered hf_pos hg_pos hfnn hgnn hfg hdeg hclose.2
  · obtain ⟨h, hg, hf⟩ :=
      hordered hg_pos hf_pos hgnn hfnn hfg.comm hdeg hclose.1
    exact ⟨h, hf, hg⟩

/-- Two polynomials with positive leading coefficients and nonnegative
coefficients whose positive combinations are real-rooted have a common
interleaver. -/
theorem posComboPairHasCommonInterleaver_of_nonnegCoeffs
    {f g : ℝ[X]}
    (hf_pos : HasPosLeadingCoeff f) (hg_pos : HasPosLeadingCoeff g)
    (hfnn : HasNonnegCoeffs f) (hgnn : HasNonnegCoeffs g)
    (hfg : PosComboRealRooted f g) :
    ∃ h : ℝ[X], StrictInterl f h ∧ StrictInterl g h :=
  posComboPairHasCommonInterleaver_of_orderedBridge_and_nonnegCoeffs
    (fun {f g} hf_pos hg_pos hfnn hgnn hfg hdeg_lo hdeg_hi =>
      CommonInterleaver.PairBridge.pairDegreeSplit_ordered
        (f := f) (g := g) hf_pos hg_pos hfnn hgnn hfg hdeg_lo hdeg_hi)
    hf_pos hg_pos hfnn hgnn hfg

end RealRooted
