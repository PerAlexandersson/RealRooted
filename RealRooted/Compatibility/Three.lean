module

import RealRooted.ChudnovskySeymour.CommonInterleaver
public import RealRooted.Compatibility.Pair
import RealRooted.AffineFamily
import RealRooted.ProductFamily
public import RealRooted.Basic.ProperPosition

/-!
# Three-polynomial compatibility assembly

This module packages the three-member Chudnovsky--Seymour argument used when
one member of a pair is replaced by a nonnegative sum of two pairwise
compatible polynomials.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

namespace Compatible

/-- If `a`, `b`, and `c` are pairwise compatible positive-leading split
polynomials, then every nonnegative conic recombination of `a` and `b` remains
compatible with `c`. -/
theorem C_mul_add_C_mul_left_of_pairwise_three
    {a b c : ℝ[X]} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a ≠ 0 ∧ a.Splits) (hb : b ≠ 0 ∧ b.Splits) (hc : c ≠ 0 ∧ c.Splits)
    (hapos : HasPosLeadingCoeff a) (hbpos : HasPosLeadingCoeff b)
    (hcpos : HasPosLeadingCoeff c)
    (hab : Compatible a b) (hac : Compatible a c) (hbc : Compatible b c) :
    Compatible (C s * a + C t * b) c := by
  let fs : List ℝ[X] := [a, b, c]
  have hpair : PairwiseCompatible fs := by
    apply pairwiseCompatible_of_forall_mem
    simp [fs, Compatible.self_of_splits ha.2, Compatible.self_of_splits hb.2,
      Compatible.self_of_splits hc.2, hab, hac, hbc, hab.comm, hac.comm, hbc.comm]
  have hfam : FamilyCompatible fs :=
    (chudnovskySeymour_pairwiseCompatible_iff_familyCompatible (fs := fs)
      (by simp [fs, ha, hb, hc]) (by simp [fs, hapos, hbpos, hcpos])).1 hpair
  intro α β hα hβ
  let ws : List (ℝ × ℝ[X]) := [(α * s, a), (α * t, b), (β, c)]
  have hsum :
      weightedSum ws = C α * (C s * a + C t * b) + C β * c := by
    simp only [ws, weightedSum_cons, weightedSum_nil]
    rw [map_mul, map_mul]
    ring
  simpa [hsum] using hfam ws (by simp [ws, fs])
    (by simp [ws, mul_nonneg hα hs, mul_nonneg hα ht, hβ])

/-- If `a`, `b`, and `c` are pairwise compatible positive-leading split
polynomials, then replacing `a` by `a + r * b` for `r ≥ 0` preserves
compatibility with `c`. -/
theorem add_C_mul_left_of_pairwise_three
    {a b c : ℝ[X]} {r : ℝ} (hr : 0 ≤ r)
    (ha : a ≠ 0 ∧ a.Splits) (hb : b ≠ 0 ∧ b.Splits) (hc : c ≠ 0 ∧ c.Splits)
    (hapos : HasPosLeadingCoeff a) (hbpos : HasPosLeadingCoeff b)
    (hcpos : HasPosLeadingCoeff c)
    (hab : Compatible a b) (hac : Compatible a c) (hbc : Compatible b c) :
    Compatible (a + C r * b) c := by
  simpa using C_mul_add_C_mul_left_of_pairwise_three
    (s := 1) (t := r) zero_le_one hr ha hb hc hapos hbpos hcpos hab hac hbc

end Compatible

/-- If both `f` and its `X`-multiple are compatible with `g`, then the
nonnegative-coefficient pair is directed as `f ≪ g`.

The three pairwise compatibilities among `X * f`, `f`, and `g` give the
positive affine family required by `strictInterl_of_affine_family_nonneg`. -/
theorem strictInterl_of_compatible_and_X_mul_left
    {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hf_nonneg : HasNonnegCoeffs f) (hg_nonneg : HasNonnegCoeffs g)
    (hfg : Compatible f g) (hXfg : Compatible (X * f) g) :
    StrictInterl f g := by
  have hf_pos : HasPosLeadingCoeff f := hf_nonneg.pos_leadingCoeff hf0
  have hg_pos : HasPosLeadingCoeff g := hg_nonneg.pos_leadingCoeff hg0
  have hf_rr : f ≠ 0 ∧ f.Splits := hfg.isRealRooted_left hf_pos
  have hg_rr : g ≠ 0 ∧ g.Splits := hfg.isRealRooted_right hg_pos
  have hXf_rr : X * f ≠ 0 ∧ (X * f).Splits :=
    hXfg.isRealRooted_left hf_pos.X_mul
  apply strictInterl_of_affine_family_nonneg hf0 hg0 hf_nonneg hg_nonneg
  intro s t hs ht
  have hcompat : Compatible (C s * (X * f) + C t * f) g :=
    Compatible.C_mul_add_C_mul_left_of_pairwise_three
      hs.le ht.le hXf_rr hf_rr hg_rr hf_pos.X_mul hf_pos hg_pos
      (Compatible.self_X_mul_of_splits hf_rr.2).comm hXfg hfg
  have hrewrite :
      C s * (X * f) + C t * f = (C s * X + C t) * f := by
    ring
  have hne : (C s * (X * f) + C t * f) + g ≠ 0 := by
    rw [hrewrite]
    exact add_ne_zero_of_hasNonnegCoeffs_of_right_ne_zero
      (hasNonnegCoeffs_affine_mul hs.le ht.le hf_nonneg) hg_nonneg hg_rr.1
  exact ⟨by simpa [hrewrite] using hne,
    by simpa [hrewrite] using hcompat.splits_add hne⟩

end RealRooted
