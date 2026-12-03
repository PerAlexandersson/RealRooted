module

import RealRooted.Basic.RootLists
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaEndpoints
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.MaWang.EndpointMultiplicity
import RealRooted.MaWang.EndpointTwoSided
import RealRooted.Interlacing.OuterDifference
import RealRooted.WagnerX.ListInterlacing
import RealRooted.WagnerX.AffineFactors
import RealRooted.Linear
import Mathlib.Tactic

/-!
# The endpoint corner for simultaneous generalized diamond interlacing

Subtracting a nonnegative multiple of a successor interlacer gives the endpoint comparison
precisely in the range `0 < β ≤ 1`. Source: the unpublished manuscript in RealRooted
issue #2369, Theorem 3 and equation (11).
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem strictInterl_endpoint_mul {R S : ℝ[X]} (hRS : StrictInterl R S)
    (hdeg : R.natDegree = S.natDegree)
    (hR : IsRealRootedIn (Icc (-1 : ℝ) 0) R)
    (hS : IsRealRootedIn (Icc (-1 : ℝ) 0) S) :
    StrictInterl ((X + 1) * S) (X * R) := by
  obtain ⟨_, _, rs, ss, hrs, hss, hreq, hseq, hshape⟩ := hRS
  have hlen : rs.length = ss.length := by
    rw [← Multiset.coe_card, ← Multiset.coe_card, hreq, hseq,
      ← hR.splits.natDegree_eq_card_roots, ← hS.splits.natDegree_eq_card_roots, hdeg]
  have halt : ListAlternates rs ss := by
    rcases hshape with ⟨hlen', _⟩ | ⟨_, halt⟩
    · lia
    · exact halt
  have hrange : ∀ r ∈ rs, r ∈ Icc (-1 : ℝ) 0 := by
    intro r hr
    exact hR.mem_of_mem_roots (by rw [← hreq]; exact Multiset.mem_coe.mpr hr)
  have srange : ∀ s ∈ ss, s ∈ Icc (-1 : ℝ) 0 := by
    intro s hs
    exact hS.mem_of_mem_roots (by rw [← hseq]; exact Multiset.mem_coe.mpr hs)
  have hint := listInterlaces_right_of_listAlternates_append_zero rs ss hlen halt
    (fun s hs => (srange s hs).2)
  have h1 : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + 1 : ℝ[X]) := by
    simpa using IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  have h0 := IsRealRootedIn.X (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  refine ⟨⟨(h1.mul hS).ne_zero, (h1.mul hS).splits⟩,
    ⟨(h0.mul hR).ne_zero, (h0.mul hR).splits⟩,
    -1 :: ss, rs ++ [0], ?_, ?_, ?_, ?_, Or.inr ⟨by simp [hlen], ?_⟩⟩
  · exact List.pairwise_cons.mpr ⟨fun s hs => (srange s hs).1, hss⟩
  · grind
  · rw [roots_mul (h1.mul hS).ne_zero,
      show (X + 1 : ℝ[X]) = X + C 1 by rw [C_1], roots_X_add_C, ← hseq]
    simp
  · rw [roots_mul (h0.mul hR).ne_zero, roots_X, ← hreq]
    exact (Multiset.coe_add rs [0]).symm.trans (add_comm _ _)
  · cases rs with
    | nil =>
      have hs : ss = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      subst ss
      norm_num [ListAlternates, ListInterlaces]
    | cons r rs =>
      exact ⟨(hrange r (by simp)).1, hint⟩

/-- The two extreme endpoint products interlace for `0 < β ≤ 1`, including repeated roots. -/
theorem strictInterl_betaProduct_endpoints {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {u v : ℝ[X]} (hu : IsRealRootedIn (Icc (-1) 0) u)
    (hv : IsRealRootedIn (Icc (-1) 0) v)
    (hupos : HasPosLeadingCoeff u) (hvpos : HasPosLeadingCoeff v) :
    StrictInterl (betaProduct β ((X + 1) * u) ((X + 1) * v))
      (betaProduct β (X * u) (X * v)) := by
  let K := betaProduct (β + 1) u v
  have hK : IsRealRootedIn (Icc (-1 : ℝ) 0) K :=
    betaProduct_isRealRootedIn_Icc (by positivity) hu hv
  have hKpos : HasPosLeadingCoeff K := hupos.betaProduct (by positivity) hvpos
  let R := MaWang.endpointStep 1 (β + 1) 1 K
  let S := MaWang.endpointStep 1 (β + 1) β K
  have hR := affineEndpointStep_closed (c := 1) (by positivity : 0 < β + 1)
    hKpos hK.splits (fun r hr => hK.mem_of_mem_roots hr)
  have hS := affineEndpointStep_closed (c := β) (by positivity : 0 < β + 1)
    hKpos hK.splits (fun r hr => hK.mem_of_mem_roots hr)
  have hRloc : IsRealRootedIn (Icc (-1 : ℝ) 0) R := by
    refine ⟨hR.2.1.ne_zero, hR.2.2.1, ?_⟩
    exact hR.2.2.2.2.1.mpr ⟨by positivity, by
      have hm : (0 : ℝ) ≤ K.rootMultiplicity (-1) := Nat.cast_nonneg _
      linarith⟩
  have hSloc : IsRealRootedIn (Icc (-1 : ℝ) 0) S := by
    refine ⟨hS.2.1.ne_zero, hS.2.2.1, ?_⟩
    exact hS.2.2.2.2.1.mpr ⟨by positivity, by
      have hm : (0 : ℝ) ≤ K.rootMultiplicity (-1) := Nat.cast_nonneg _
      linarith⟩
  have hsub : R - C (1 - β) * K = S := by
    dsimp [R, S, MaWang.endpointStep]
    rw [map_sub, C_1]
    ring
  have hRS : StrictInterl R S := by
    by_cases he : β = 1
    · have hSR : S = R := by dsimp [S, R]; rw [he]
      rw [hSR]
      exact StrictInterl.refl hRloc.ne_zero hRloc.splits
    · have hδ : 0 < 1 - β := sub_pos.mpr (lt_of_le_of_ne hβ1 he)
      have hKR := (affineEndpointStep_strictInterl (c := 1)
        (by positivity : 0 < β + 1) hKpos hK.splits
        (fun r hr => hK.mem_of_mem_roots hr)).2.2
      have hδKR := hKR.C_mul_left hδ.ne'
      have hδKpos : HasPosLeadingCoeff (C (1 - β) * K) := by
        change 0 < (C (1 - β) * K).leadingCoeff
        rw [leadingCoeff_mul, leadingCoeff_C]
        exact mul_pos hδ hKpos
      have hout := hδKR.sub_of_triple_of_posLeadingCoeff
        (StrictInterl.refl hRloc.ne_zero hRloc.splits) hδKR hδKpos hR.2.1 hR.2.1
        (hsub.symm ▸ hS.2.1)
      rwa [hsub] at hout
  have hout := strictInterl_endpoint_mul hRS (hR.1.trans hS.1.symm) hRloc hSloc
  have he0 := betaProduct_endpoint_mul hβ (Or.inl rfl : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1) u v
  have he1 := betaProduct_endpoint_mul hβ (Or.inr rfl : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1) u v
  simp only [C_0, add_zero, sub_zero, mul_zero, C_1, sub_self, mul_one, zero_add] at he0 he1
  change StrictInterl ((X + 1) * S) (X * R) at hout
  rw [← he1, ← he0] at hout
  have hc : β⁻¹ ≠ 0 := inv_ne_zero hβ.ne'
  have hcancel (p : ℝ[X]) : C β⁻¹ * (C β * p) = p := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hβ.ne', C_1, one_mul]
  simpa only [hcancel] using (hout.C_mul_left hc).C_mul_right hc

end RealRooted
