module

public import RealRooted.IntervalPreservers.PoleTransform

/-!
# Exact target correspondence under the output pole map

We retain both the original omitted point and exact transformed degree.
The target may be empty, disconnected, unbounded, or nonclosed
(`eq:pole` and `thm:interval`).
-/

open Polynomial Set

namespace RealRooted.IntervalPreservers

noncomputable section

public section

/-- The output pole transform preserves admissibility precisely when
its nonzero image retains the full chosen degree (`eq:pole`). -/
theorem admissible_iff_poleTransform (D : ℕ) (a : ℝ) (J : Set ℝ) (ha : a ∉ J)
    (p : ℂ[X]) (hp : p.natDegree ≤ D) :
    Admissible J p ↔ poleTransform D a p = 0 ∨
      (poleTransform D a p).natDegree = D ∧
        Admissible (poleTarget a J) (poleTransform D a p) := by
  constructor
  · intro h
    by_cases hp0 : p = 0
    · exact Or.inl (by simp [hp0])
    have hroots := h.resolve_left hp0
    have hpole : p.eval (a : ℂ) ≠ 0 := by
      intro hz
      obtain ⟨u, hu, heq⟩ := hroots (a : ℂ) hz
      exact ha ((Complex.ofReal_injective heq) ▸ hu)
    have hdeg : (poleTransform D a p).natDegree = D := by
      apply natDegree_eq_of_le_of_coeff_ne_zero (poleTransform_natDegree_le D a p hp)
      rwa [poleTransform_coeff_top D a p hp]
    refine Or.inr ⟨hdeg, Or.inr ?_⟩
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, Or.inl rfl, by simp only [hy0, Complex.ofReal_zero]⟩
    obtain ⟨u, hu, heq⟩ := hroots _ ((poleTransform_isRoot_iff D a p hp y hy0).mp hy)
    have hsub : (u : ℂ) - (a : ℂ) = y⁻¹ := by
      rw [heq, one_div]
      ring
    refine ⟨1 / (u - a), Or.inr ⟨u, hu, rfl⟩, ?_⟩
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_sub]
    rw [hsub, inv_inv]
  · intro h
    by_cases hg0 : poleTransform D a p = 0
    · left
      by_contra hp0
      exact poleTransform_ne_zero D a p hp hp0 hg0
    have hdata := h.resolve_left hg0
    have htop : (poleTransform D a p).coeff D ≠ 0 := by
      have ht := leadingCoeff_ne_zero.mpr hg0
      change (poleTransform D a p).coeff (poleTransform D a p).natDegree ≠ 0 at ht
      rwa [hdata.1] at ht
    rw [poleTransform_coeff_top D a p hp] at htop
    have hroots := hdata.2.resolve_left hg0
    right
    intro z hz
    have hza : z ≠ (a : ℂ) := by intro heq; exact htop (heq ▸ hz)
    have hy0 : (z - (a : ℂ))⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hza)
    have hy := (poleTransform_inverse_isRoot_iff D a p hp z hza).mpr hz
    obtain ⟨v, hv, heq⟩ := hroots _ hy
    rcases hv with hv0 | ⟨u, hu, huv⟩
    · have hvz : v = 0 := hv0
      have he : (z - (a : ℂ))⁻¹ = 0 := by
        rw [← heq]
        simp only [hvz, Complex.ofReal_zero]
      exact (hy0 he).elim
    · refine ⟨u, hu, ?_⟩
      have hi : ((u : ℂ) - (a : ℂ))⁻¹ = (v : ℂ) := by
        simpa only [one_div, Complex.ofReal_inv, Complex.ofReal_sub] using
          congrArg (fun r : ℝ => (r : ℂ)) huv
      have hs := inv_injective (hi.trans heq)
      linear_combination hs

end

end

end RealRooted.IntervalPreservers
