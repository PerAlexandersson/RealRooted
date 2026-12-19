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
  have h00 := betaProduct_isRealRootedIn_Icc hβ hXu hXv
  have hlinear : StrictInterl (X + 1 : ℝ[X]) X := by
    simpa using (StrictInterl.X_add_C_iff (a := 0) (b := 1)).mpr zero_le_one
  have h1pos : HasPosLeadingCoeff (X + 1 : ℝ[X]) :=
    hasPosLeadingCoeff_of_monic (by simpa using monic_X_add_C (1 : ℝ))
  have h10 : StrictInterl (betaProduct β ((X + 1) * u) (X * v))
      (betaProduct β (X * u) (X * v)) := by
    simpa only [betaProduct_comm, mul_comm u] using
      (hlinear.mul_common_factor hu.ne_zero hu.splits).betaProduct hβ hXv
  have h01 : StrictInterl (betaProduct β (X * u) ((X + 1) * v))
      (betaProduct β (X * u) (X * v)) := by
    simpa only [mul_comm v] using
      (hlinear.mul_common_factor hv.ne_zero hv.splits).betaProduct hβ hXu
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  rw [betaProduct_affine_corners]
  apply StrictInterl.weightedSum_right_of_nonneg
  · simp only [List.forall_mem_cons]
    exact ⟨mul_nonneg h1a h1b, mul_nonneg ha.1 h1b, mul_nonneg h1a hb.1, mul_nonneg ha.1 hb.1,
      nofun⟩
  · simp only [List.forall_mem_cons]
    exact ⟨.refl h00.ne_zero h00.splits, h10, h01,
      strictInterl_betaProduct_endpoints hβ hβ1 hu hv hupos hvpos, nofun⟩
  · simp only [List.forall_mem_cons]
    exact ⟨.betaProduct hβ hupos.X_mul hvpos.X_mul, .betaProduct hβ (h1pos.mul hupos) hvpos.X_mul,
      .betaProduct hβ hupos.X_mul (h1pos.mul hvpos),
      .betaProduct hβ (h1pos.mul hupos) (h1pos.mul hvpos), nofun⟩
  · rcases ha.2.lt_or_eq with ha1 | ha1 <;> rcases hb.2.lt_or_eq with hb1 | hb1
    · exact ⟨_, .head _, mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), mul_pos (sub_pos.2 ha1) (by linarith)⟩
    · exact ⟨_, .tail _ (.head _), mul_pos (by linarith) (sub_pos.2 hb1)⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), mul_pos (by linarith) (by linarith)⟩

end RealRooted
