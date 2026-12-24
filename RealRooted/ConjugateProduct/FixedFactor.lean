/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Dominance of a product with a fixed factor

The fixed-factor combination in the coverage map of RealRooted issue #2708:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
Both factors retain algebraic multiplicities; in particular a shared maximal
root prevents simple dominance even when both factors separately have it.
-/

public section

namespace Polynomial

/-- The radius of a nonzero product is the maximum of the two radii. -/
theorem rootRadius_mul {f g : ℂ[X]} (hfg : f * g ≠ 0) :
    (f * g).rootRadius = max f.rootRadius g.rootRadius := by
  classical
  simp only [rootRadius, roots_mul hfg, Multiset.toFinset_add, Finset.sup_union,
    NNReal.coe_max]

private theorem unique_norm_eq_radius {f : ℂ[X]} {z : ℂ}
    (hz : z ∈ f.roots) (hu : ∀ w ∈ f.roots, w ≠ z → ‖w‖ < ‖z‖) :
    ‖z‖ = f.rootRadius := by
  have hd : f.natDegree ≠ 0 := by
    intro h
    have hc := (IsAlgClosed.splits f).natDegree_eq_card_roots
    have hp := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz⟩
    lia
  obtain ⟨w, hw, hr⟩ := exists_norm_eq_rootRadius hd
  by_cases he : w = z
  · simpa only [he] using hr
  · exact le_antisymm (norm_le_rootRadius hz) (le_of_lt (hr ▸ hu w hw he))

private theorem unique_mul_of_radius_lt {f g : ℂ[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : g.rootRadius < f.rootRadius) :
    (f * g).HasUniqueSimpleDominantRoot ↔ f.HasUniqueSimpleDominantRoot := by
  have hfg := mul_ne_zero hf hg
  have hr := rootRadius_mul hfg
  rw [max_eq_left h.le] at hr
  have hgz : ∀ z, ‖z‖ = f.rootRadius → ¬g.IsRoot z := fun z hz hzg => by
    have := norm_le_rootRadius ((mem_roots hg).2 hzg)
    linarith
  have hmem (z : ℂ) : z ∈ (f * g).roots ↔ z ∈ f.roots ∨ z ∈ g.roots := by
    rw [roots_mul hfg, Multiset.mem_add]
  constructor
  · rintro ⟨z, hz, hm, hu⟩
    have hzR := (unique_norm_eq_radius hz hu).trans hr
    refine ⟨z, ((hmem z).1 hz).resolve_right fun hzg => hgz z hzR ((mem_roots hg).1 hzg), ?_,
      fun w hw he => hu w ((hmem w).2 (Or.inl hw)) he⟩
    rwa [rootMultiplicity_mul hfg, rootMultiplicity_eq_zero (hgz z hzR), add_zero] at hm
  · rintro ⟨z, hz, hm, hu⟩
    have hzR := unique_norm_eq_radius hz hu
    refine ⟨z, (hmem z).2 (Or.inl hz), ?_, fun w hw he => ?_⟩
    · rw [rootMultiplicity_mul hfg, hm, rootMultiplicity_eq_zero (hgz z hzR), add_zero]
    · rcases (hmem w).1 hw with hw | hw
      · exact hu w hw he
      · exact (norm_le_rootRadius hw).trans_lt (hzR ▸ h)

private theorem not_unique_mul_of_radius_eq {f g : ℂ[X]}
    (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0)
    (h : f.rootRadius = g.rootRadius) : ¬(f * g).HasUniqueSimpleDominantRoot := by
  have hfg := mul_ne_zero (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hf))
    (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg))
  rintro ⟨z, hz, hm, hu⟩
  have hzR := unique_norm_eq_radius hz hu
  rw [rootRadius_mul hfg, h, max_self] at hzR
  have key (p : ℂ[X]) (hp : p.natDegree ≠ 0) (hr : p.rootRadius = ‖z‖)
      (hs : p.roots ≤ (f * g).roots) : 0 < p.rootMultiplicity z := by
    obtain ⟨a, ha, haR⟩ := exists_norm_eq_rootRadius hp
    rw [← count_roots, Multiset.count_pos]
    convert ha
    by_contra hn
    exact (hu a (Multiset.mem_of_le hs ha) (Ne.symm hn)).ne (haR.trans hr)
  have h1 := key f hf (h.trans hzR.symm) (roots.le_of_dvd hfg (dvd_mul_right f g))
  have h2 := key g hg hzR.symm (roots.le_of_dvd hfg (dvd_mul_left g f))
  rw [rootMultiplicity_mul hfg] at hm
  lia

/-- A product has unique simple dominance precisely when its larger-radius
factor has unique simple dominance. Equal radii always cause failure. -/
theorem hasUniqueSimpleDominantRoot_mul_iff {f g : ℂ[X]}
    (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0) :
    (f * g).HasUniqueSimpleDominantRoot ↔
      (f.HasUniqueSimpleDominantRoot ∧ g.rootRadius < f.rootRadius) ∨
      (g.HasUniqueSimpleDominantRoot ∧ f.rootRadius < g.rootRadius) := by
  rcases lt_trichotomy f.rootRadius g.rootRadius with h | h | h
  · rw [mul_comm f g, unique_mul_of_radius_lt
      (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg))
      (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hf)) h]
    simp only [h, and_true, not_lt_of_gt h, and_false, false_or]
  · simp only [not_unique_mul_of_radius_eq hf hg h, h, lt_self_iff_false,
      and_false, or_self]
  · rw [unique_mul_of_radius_lt
      (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hf))
      (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg)) h]
    simp only [h, and_true, not_lt_of_gt h, and_false, or_false]

/-- The exact fixed-factor failure formula, with `α = ρ_G²` and `E = ρ₁²`.
Here failure includes a repeated dominant value, as in the radial compiler. -/
theorem not_hasUniqueSimpleDominantRoot_mul_iff {G P₁ : ℂ[X]}
    (hG : G.natDegree ≠ 0) (hP₁ : P₁.natDegree ≠ 0) :
    ¬(G * P₁).HasUniqueSimpleDominantRoot ↔
      (¬P₁.HasUniqueSimpleDominantRoot ∧ P₁.rootRadius ^ 2 ≥ G.rootRadius ^ 2) ∨
      P₁.rootRadius ^ 2 = G.rootRadius ^ 2 ∨
      (¬G.HasUniqueSimpleDominantRoot ∧ P₁.rootRadius ^ 2 ≤ G.rootRadius ^ 2) := by
  rw [hasUniqueSimpleDominantRoot_mul_iff hG hP₁]
  have hG0 := rootRadius_nonneg G
  have hP0 := rootRadius_nonneg P₁
  rcases lt_trichotomy G.rootRadius P₁.rootRadius with h | h | h
  · have hs : G.rootRadius ^ 2 < P₁.rootRadius ^ 2 := by nlinarith
    simp only [not_lt_of_gt h, and_false, h, and_true, false_or,
      le_of_lt hs, and_true, ne_of_gt hs, not_le_of_gt hs, or_false]
  · simp only [h, lt_self_iff_false, and_false, or_self, not_false_eq_true,
      le_refl, and_true, true_or, or_true]
  · have hs : P₁.rootRadius ^ 2 < G.rootRadius ^ 2 := by nlinarith
    simp only [not_lt_of_gt h, and_false, h, and_true, or_false,
      not_le_of_gt hs, ne_of_lt hs, le_of_lt hs, false_or]

end Polynomial
