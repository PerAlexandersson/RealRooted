module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
public import RealRooted.WeightedSum
import RealRooted.DerivativeProduct.DiamondPairs
import RealRooted.DerivativeProduct.BetaCorners
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.CommutingInterlacing
import RealRooted.DerivativeProduct.Basic
import RealRooted.PosCombo
import Mathlib.Tactic

/-!
# Two-pair interlacing for generalized diamond products

The endpoint comparison and the existing positive root-replacement expansion give simultaneous
interlacing for every `0 < β ≤ 1`, including repeated roots, endpoints, and constants.
Source: the unpublished manuscript in RealRooted issue #2369, Theorem 3, using the merged
partial-fraction proof of issue #2368.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem strictInterl_betaProduct_replacements {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) {f p h q : ℝ[X]}
    (hh : IsEndpointReplacement f h) (hq : IsEndpointReplacement p q)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hfpos : HasPosLeadingCoeff f) (hppos : HasPosLeadingCoeff p) :
    StrictInterl (RealRooted.betaProduct β f p) (RealRooted.betaProduct β h q) := by
  rcases hh with rfl | ⟨a, u, ha, hfu, rfl⟩
  · simpa only [betaProduct_comm] using (hq.strictInterl hp).betaProduct hβ hf
  · rcases hq with rfl | ⟨b, v, hb, hpv, rfl⟩
    · have hstep : StrictInterl f (X * u) :=
        IsEndpointReplacement.strictInterl (Or.inr ⟨a, u, ha, hfu, rfl⟩) hf
      simpa only [betaProduct_comm] using hstep.betaProduct hβ hp
    · have hu := (IsRealRootedIn.mul_iff.mp (hfu ▸ hf)).2
      have hv := (IsRealRootedIn.mul_iff.mp (hpv ▸ hp)).2
      have hupos : HasPosLeadingCoeff u := by
        change 0 < u.leadingCoeff
        have ht : 0 < f.leadingCoeff := hfpos
        simpa only [hfu, leadingCoeff_mul, leadingCoeff_X_add_C, one_mul] using ht
      have hvpos : HasPosLeadingCoeff v := by
        change 0 < v.leadingCoeff
        have ht : 0 < p.leadingCoeff := hppos
        simpa only [hpv, leadingCoeff_mul, leadingCoeff_X_add_C, one_mul] using ht
      rw [hfu, hpv]
      exact strictInterl_betaProduct_affine_mul_X_mul hβ hβ1 hu hv hupos hvpos ha hb

/-- Generalized diamond multiplication distributes over a weighted sum in the right input. -/
theorem betaProduct_weightedSum_right (β : ℝ) (f : ℝ[X]) (l : List (ℝ × ℝ[X])) :
    RealRooted.betaProduct β f (weightedSum l) =
      weightedSum (l.map fun ap => (ap.1, RealRooted.betaProduct β f ap.2)) :=
  map_weightedSum (derivProductLinearMap (X * (X + 1)) (betaCoeff β) f) l

/-- Generalized diamond multiplication distributes over a weighted sum in the left input. -/
theorem betaProduct_weightedSum_left (β : ℝ) (l : List (ℝ × ℝ[X])) (p : ℝ[X]) :
    RealRooted.betaProduct β (weightedSum l) p =
      weightedSum (l.map fun ap => (ap.1, RealRooted.betaProduct β ap.2 p)) := by
  simpa only [betaProduct_comm] using betaProduct_weightedSum_right β p l

/-- Generalized diamond products with `0 < β ≤ 1` preserve two equal-degree interlacing
pairs rooted in `[-1, 0]`.
The two pairs may have different degrees, including zero; repeated and endpoint roots
are allowed (issue #2368, Theorem 3). -/
theorem StrictInterl.betaProduct_of_two_pairs {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) {f h p q : ℝ[X]}
    (hfh : StrictInterl f h) (hpq : StrictInterl p q)
    (hdeg : f.natDegree = h.natDegree) (hpdeg : p.natDegree = q.natDegree)
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hh : IsRealRootedIn (Icc (-1 : ℝ) 0) h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p)
    (hq : IsRealRootedIn (Icc (-1 : ℝ) 0) q)
    (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hppos : HasPosLeadingCoeff p) (hqpos : HasPosLeadingCoeff q) :
    StrictInterl (RealRooted.betaProduct β f p) (RealRooted.betaProduct β h q) := by
  obtain ⟨l, hl, hw, hr, hex⟩ :=
    hfh.exists_endpointReplacement_expansion hdeg hf hh hfpos hhpos
  obtain ⟨m, hm, hv, hs, hey⟩ :=
    hpq.exists_endpointReplacement_expansion hpdeg hp hq hppos hqpos
  have hstep {r : ℝ[X]} (hrp : IsEndpointReplacement p r) :
      StrictInterl (RealRooted.betaProduct β f p) (RealRooted.betaProduct β h r) := by
    rw [hl, betaProduct_weightedSum_left]
    apply StrictInterl.weightedSum_left_of_common_left_signed
    · intro ap hap
      obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
      exact hw ap0 hap0
    · intro ap hap
      obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
      exact strictInterl_betaProduct_replacements hβ hβ1 (hr ap0 hap0) hrp hf hp hfpos hppos
    · intro ap hap
      obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
      exact ((hr ap0 hap0).isRealRootedIn_and_hasPosLeadingCoeff hf hfpos).2.betaProduct hβ
        (hrp.isRealRootedIn_and_hasPosLeadingCoeff hp hppos).2
    · obtain ⟨ap, hap, hapos⟩ := hex
      exact ⟨(ap.1, RealRooted.betaProduct β ap.2 r), List.mem_map.mpr ⟨ap, hap, rfl⟩, hapos⟩
  rw [hm, betaProduct_weightedSum_right]
  apply StrictInterl.weightedSum_left_of_common_left_signed
  · intro ap hap
    obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
    exact hv ap0 hap0
  · intro ap hap
    obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
    exact hstep (hs ap0 hap0)
  · intro ap hap
    obtain ⟨ap0, hap0, rfl⟩ := List.mem_map.mp hap
    exact hhpos.betaProduct hβ ((hs ap0 hap0).isRealRootedIn_and_hasPosLeadingCoeff hp hppos).2
  · obtain ⟨ap, hap, hapos⟩ := hey
    exact ⟨(ap.1, RealRooted.betaProduct β h ap.2), List.mem_map.mpr ⟨ap, hap, rfl⟩, hapos⟩

end RealRooted
