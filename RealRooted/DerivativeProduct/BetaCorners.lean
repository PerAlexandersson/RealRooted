module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.BetaEndpointInterlacing
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.CommutingInterlacing
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.WagnerX.AffineFactors
import RealRooted.WeightedSum
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Affine corners for generalized diamond products

Positive bilinear interpolation extends the extreme-endpoint comparison to roots throughout
`[-1,0]`. Source: the unpublished manuscript in RealRooted issue #2369, Theorem 3,
generalizing the merged diamond proof in issue #2368, Lemma 2.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

private theorem betaProduct_affine_corners (β : ℝ) (u v : ℝ[X]) (a b : ℝ) :
    betaProduct β ((X + C a) * u) ((X + C b) * v) =
      weightedSum [((1 - a) * (1 - b), betaProduct β (X * u) (X * v)),
        (a * (1 - b), betaProduct β ((X + 1) * u) (X * v)),
        ((1 - a) * b, betaProduct β (X * u) ((X + 1) * v)),
        (a * b, betaProduct β ((X + 1) * u) ((X + 1) * v))] := by
  have h (p : ℝ[X]) (c : ℝ) :
      (X + C c) * p = C (1 - c) * (X * p) + C c * ((X + 1) * p) := by
    simp only [map_sub, map_one]
    ring
  calc
    _ = betaProduct β
        (C (1 - a) * (X * u) + C a * ((X + 1) * u))
        (C (1 - b) * (X * v) + C b * ((X + 1) * v)) := congrArg₂ _ (h u a) (h v b)
    _ = _ := by
      simp only [betaProduct_add_left, betaProduct_add_right, betaProduct_C_mul_left,
        betaProduct_C_mul_right, weightedSum_cons, weightedSum_nil, map_mul]
      ring

/-- Moving one root in each input to zero gives a common upper interlacer for all four
corners and their convex combinations (issue #2368, Lemma 2). -/
theorem strictInterl_betaProduct_affine_mul_X_mul {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) {u v : ℝ[X]} {a b : ℝ}
    (hu : IsRealRootedIn (Icc (-1) 0) u) (hv : IsRealRootedIn (Icc (-1) 0) v)
    (hupos : HasPosLeadingCoeff u) (hvpos : HasPosLeadingCoeff v)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    StrictInterl (betaProduct β ((X + C a) * u) ((X + C b) * v))
      (betaProduct β (X * u) (X * v)) := by
  have hX : IsRealRootedIn (Icc (-1 : ℝ) 0) (X : ℝ[X]) :=
    IsRealRootedIn.X (by norm_num)
  have h1 : IsRealRootedIn (Icc (-1 : ℝ) 0) (X + 1 : ℝ[X]) := by
    simpa using IsRealRootedIn.X_sub_C (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
  have hXu := hX.mul hu
  have hXv := hX.mul hv
  have h1u := h1.mul hu
  have h1v := h1.mul hv
  have h00 := betaProduct_isRealRootedIn_Icc hβ hXu hXv
  have hlinear : StrictInterl (X + 1 : ℝ[X]) X := by
    simpa using (StrictInterl.X_add_C_iff (a := 0) (b := 1)).mpr zero_le_one
  have h11 := strictInterl_betaProduct_endpoints hβ hβ1 hu hv hupos hvpos
  have h10 : StrictInterl (betaProduct β ((X + 1) * u) (X * v))
      (betaProduct β (X * u) (X * v)) := by
    simpa only [betaProduct_comm, mul_comm u] using
      (hlinear.mul_common_factor hu.ne_zero hu.splits).betaProduct hβ hXv
  have h01 : StrictInterl (betaProduct β (X * u) ((X + 1) * v))
      (betaProduct β (X * u) (X * v)) := by
    simpa only [mul_comm v] using
      (hlinear.mul_common_factor hv.ne_zero hv.splits).betaProduct hβ hXu
  have hpos (c : ℝ) (p : ℝ[X]) (hp : HasPosLeadingCoeff p) :
      HasPosLeadingCoeff ((X + C c) * p) := by
    change 0 < ((X + C c) * p).leadingCoeff
    simpa only [leadingCoeff_mul, leadingCoeff_X_add_C, one_mul] using
      (show 0 < p.leadingCoeff from hp)
  have hXupos : HasPosLeadingCoeff (X * u) := by simpa using hpos 0 u hupos
  have hXvpos : HasPosLeadingCoeff (X * v) := by simpa using hpos 0 v hvpos
  have h1upos : HasPosLeadingCoeff ((X + 1) * u) := by simpa using hpos 1 u hupos
  have h1vpos : HasPosLeadingCoeff ((X + 1) * v) := by simpa using hpos 1 v hvpos
  rw [betaProduct_affine_corners]
  apply StrictInterl.weightedSum_right_of_nonneg
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    · exact mul_nonneg ha.1 (sub_nonneg.mpr hb.2)
    · exact mul_nonneg (sub_nonneg.mpr ha.2) hb.1
    · exact mul_nonneg ha.1 hb.1
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact StrictInterl.refl h00.ne_zero h00.splits
    · exact h10
    · exact h01
    · exact h11
  · intro ap hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
    rcases hap with rfl | rfl | rfl | rfl
    · exact HasPosLeadingCoeff.betaProduct hβ hXupos hXvpos
    · exact HasPosLeadingCoeff.betaProduct hβ h1upos hXvpos
    · exact HasPosLeadingCoeff.betaProduct hβ hXupos h1vpos
    · exact HasPosLeadingCoeff.betaProduct hβ h1upos h1vpos
  · by_cases ha1 : a = 1
    · by_cases hb1 : b = 1
      · exact ⟨(a * b, betaProduct β ((X + 1) * u) ((X + 1) * v)), by simp,
          by simp [ha1, hb1]⟩
      · exact ⟨(a * (1 - b), betaProduct β ((X + 1) * u) (X * v)), by simp,
          mul_pos (by rw [ha1]; exact one_pos)
            (sub_pos.mpr (lt_of_le_of_ne hb.2 hb1))⟩
    · by_cases hb1 : b = 1
      · exact ⟨((1 - a) * b, betaProduct β (X * u) ((X + 1) * v)), by simp,
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 ha1))
            (by rw [hb1]; exact one_pos)⟩
      · exact ⟨((1 - a) * (1 - b), betaProduct β (X * u) (X * v)), by simp,
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 ha1))
            (sub_pos.mpr (lt_of_le_of_ne hb.2 hb1))⟩

end RealRooted
