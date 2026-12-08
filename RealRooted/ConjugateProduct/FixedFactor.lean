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
  constructor
  · rintro ⟨z, hz, hm, hu⟩
    have hzR := unique_norm_eq_radius hz hu
    rw [hr] at hzR
    have hzg : z ∉ g.roots := by
      intro hz
      have := norm_le_rootRadius hz
      linarith
    rw [roots_mul hfg, Multiset.mem_add] at hz
    have hzf : z ∈ f.roots := hz.resolve_right hzg
    refine ⟨z, hzf, ?_, fun w hw he => hu w ?_ he⟩
    · rw [rootMultiplicity_mul hfg, rootMultiplicity_eq_zero
        (fun hz => hzg ((mem_roots hg).mpr hz)), add_zero] at hm
      exact hm
    · rw [roots_mul hfg, Multiset.mem_add]
      exact Or.inl hw
  · rintro ⟨z, hz, hm, hu⟩
    have hzR := unique_norm_eq_radius hz hu
    have hzg : ¬g.IsRoot z := by
      intro hz
      have := norm_le_rootRadius ((mem_roots hg).mpr hz)
      linarith
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [roots_mul hfg, Multiset.mem_add]
      exact Or.inl hz
    · rw [rootMultiplicity_mul hfg, hm, rootMultiplicity_eq_zero hzg, add_zero]
    · intro w hw he
      rw [roots_mul hfg, Multiset.mem_add] at hw
      rcases hw with hw | hw
      · exact hu w hw he
      · exact (norm_le_rootRadius hw).trans_lt (hzR ▸ h)

private theorem not_unique_mul_of_radius_eq {f g : ℂ[X]}
    (hf : f.natDegree ≠ 0) (hg : g.natDegree ≠ 0)
    (h : f.rootRadius = g.rootRadius) : ¬(f * g).HasUniqueSimpleDominantRoot := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hf)
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg)
  have hfg := mul_ne_zero hf0 hg0
  rintro ⟨z, hz, hm, hu⟩
  have hzR := unique_norm_eq_radius hz hu
  rw [rootRadius_mul hfg, h, max_self] at hzR
  obtain ⟨a, ha, haR⟩ := exists_norm_eq_rootRadius hf
  obtain ⟨b, hb, hbR⟩ := exists_norm_eq_rootRadius hg
  have haz : a = z := by
    by_contra hn
    have hlt := hu a (by rw [roots_mul hfg, Multiset.mem_add]; exact Or.inl ha) hn
    rw [haR, h, hzR] at hlt
    exact lt_irrefl _ hlt
  have hbz : b = z := by
    by_contra hn
    have hlt := hu b (by rw [roots_mul hfg, Multiset.mem_add]; exact Or.inr hb) hn
    rw [hbR, hzR] at hlt
    exact lt_irrefl _ hlt
  have haM := Multiset.count_pos.mpr ha
  have hbM := Multiset.count_pos.mpr hb
  rw [haz, count_roots] at haM
  rw [hbz, count_roots] at hbM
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
