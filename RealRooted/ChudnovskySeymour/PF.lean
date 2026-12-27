module

import RealRooted.ChudnovskySeymour.CommonInterleaver
public import RealRooted.PFPolynomial
public import RealRooted.Compatibility.Basic

/-!
# Chudnovsky--Seymour for PF families with zero members

The Chudnovsky--Seymour theorem `chudnovskySeymour_pairwiseCompatible_iff_familyCompatible`
assumes every member is nonzero.  For polynomials with nonnegative coefficients and only real
roots (PF polynomials), zero members are harmless: they contribute nothing to a weighted sum.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

private lemma weightedSum_filter_ne_zero (ws : List (ℝ × ℝ[X])) :
    weightedSum (ws.filter fun ap => decide (ap.2 ≠ 0)) = weightedSum ws := by
  induction ws with
  | nil => simp
  | cons ap ws ih =>
    rcases ap with ⟨a, p⟩
    by_cases hp : p = 0 <;> simp_all [weightedSum]

/-- Pairwise compatibility of PF polynomials implies joint compatibility, allowing zero
members. -/
theorem PairwiseCompatible.familyCompatible {fs : List ℝ[X]}
    (hpair : PairwiseCompatible fs) (hpf : ∀ p ∈ fs, IsPFPolynomial p) :
    FamilyCompatible fs := by
  have hmem {p : ℝ[X]} (hp : p ∈ fs.filter fun p => decide (p ≠ 0)) : p ∈ fs ∧ p ≠ 0 := by
    simpa using hp
  have hfamily := (chudnovskySeymour_pairwiseCompatible_iff_familyCompatible
    (fun p hp => (hpf p (hmem hp).1).ne_zero_and_splits (hmem hp).2)
    (fun p hp => (hpf p (hmem hp).1).hasNonnegCoeffs.pos_leadingCoeff (hmem hp).2)).mp
    (List.pairwise_iff_get.mp ((List.pairwise_iff_get.mpr hpair).filter _))
  intro ws hws hweights
  rw [← weightedSum_filter_ne_zero ws]
  refine hfamily _ (fun ap hap => ?_) fun ap hap => hweights ap (List.mem_filter.1 hap).1
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hap
  simpa using ⟨hws ap h1, by simpa using h2⟩

/-- Nonnegative weighted sums of a pairwise-compatible PF family are PF. -/
theorem PairwiseCompatible.isPFPolynomial_weightedSum {fs : List ℝ[X]}
    (hpair : PairwiseCompatible fs) (hpf : ∀ p ∈ fs, IsPFPolynomial p)
    {ws : List (ℝ × ℝ[X])} (hmem : ∀ ap ∈ ws, ap.2 ∈ fs) (hweights : ∀ ap ∈ ws, 0 ≤ ap.1) :
    IsPFPolynomial (weightedSum ws) :=
  IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
    (hasNonnegCoeffs_weightedSum ws hweights fun ap hap =>
      (hpf ap.2 (hmem ap hap)).hasNonnegCoeffs)
    (((hpair.familyCompatible hpf) ws hmem hweights).imp_right And.right)

end RealRooted
