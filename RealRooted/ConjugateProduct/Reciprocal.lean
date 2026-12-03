/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Multiplicity
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Uniform scaling and reciprocal parameter transfer

The transfer used by `dominance::reciprocal` in Polytool, requested in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
The code uses `x = 1/z`, `s = z^k t`, and the common factor `z^(kd)`.
Uniform nonzero scaling preserves multiplicities and all modulus comparisons.
-/

public section

namespace Polynomial

/-- Unique simple dominance is invariant under a common nonzero root scaling. -/
theorem hasUniqueSimpleDominantRoot_scaleRoots_iff (p : ℂ[X]) {a : ℂ} (ha : a ≠ 0) :
    (p.scaleRoots a).HasUniqueSimpleDominantRoot ↔ p.HasUniqueSimpleDominantRoot := by
  have hu : IsUnit a := isUnit_iff_ne_zero.mpr ha
  have hr := roots_scaleRoots p hu
  have hm (z : ℂ) := rootMultiplicity_scaleRoots p (a := z) hu.isRegular.left
  constructor
  · rintro ⟨z, hz, hmult, hdom⟩
    rw [hr, Multiset.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine ⟨w, hw, (hm w).symm.trans hmult, ?_⟩
    intro v hv hne
    have hv' : a * v ∈ (p.scaleRoots a).roots := by
      rw [hr]
      exact Multiset.mem_map.mpr ⟨v, hv, rfl⟩
    have hlt := hdom (a * v) hv' (fun h => hne (mul_left_cancel₀ ha h))
    rw [norm_mul, norm_mul] at hlt
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp hlt
  · rintro ⟨z, hz, hmult, hdom⟩
    refine ⟨a * z, ?_, (hm z).trans hmult, ?_⟩
    · rw [hr]
      exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    · intro w hw hne
      rw [hr, Multiset.mem_map] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_left (hdom v hv (fun h => hne (congrArg (a * ·) h)))
        (norm_pos_iff.mpr ha)

/-- Nonzero scaling also preserves two distinct dominant values, the conclusion
supplied by the degree-gap theorem. -/
theorem exists_distinct_dominant_scaleRoots_iff (p : ℂ[X]) {a : ℂ} (ha : a ≠ 0) :
    (∃ u ∈ (p.scaleRoots a).roots, ∃ v ∈ (p.scaleRoots a).roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ (p.scaleRoots a).roots, ‖w‖ ≤ ‖u‖) ↔
    (∃ u ∈ p.roots, ∃ v ∈ p.roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ p.roots, ‖w‖ ≤ ‖u‖) := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr ha)]
  simp only [Multiset.forall_mem_map_iff]
  simp only [Multiset.mem_map, exists_exists_and_eq_and, ne_eq, mul_right_inj' ha,
    norm_mul, mul_right_inj' (norm_ne_zero_iff.mpr ha),
    mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)]

/-- Inversion preserves the nonreal-parameter guard. -/
theorem inv_im_ne_zero_iff (z : ℂ) : z⁻¹.im ≠ 0 ↔ z.im ≠ 0 := by
  rw [Complex.inv_im, ne_eq, div_eq_zero_iff, neg_eq_zero, not_or]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, Complex.normSq_eq_zero.not.mpr ?_⟩
    intro hz
    exact h (hz ▸ rfl)

/-- With `Q(z,s) = z^(kd) P(1/z,s/z^k)`, the failure sets correspond
under `x = 1/z`. The hypothesis is the polynomial identity after specialization;
it fixes the common scale exactly as in the code. -/
theorem reciprocal_not_hasUniqueSimpleDominantRoot_iff
    (P Q : ℂ → ℂ[X]) (k : ℕ)
    (hQ : ∀ z : ℂ, z ≠ 0 → Q z = (P z⁻¹).scaleRoots (z ^ k)) {z : ℂ}
    (hz : z ≠ 0) :
    ¬(Q z).HasUniqueSimpleDominantRoot ↔ ¬(P z⁻¹).HasUniqueSimpleDominantRoot := by
  rw [hQ z hz, hasUniqueSimpleDominantRoot_scaleRoots_iff _ (pow_ne_zero k hz)]

/-- A nonreal distinct-dominant witness for the transformed family transfers to
`P` at `x = 1/z`. This is the precise implication used by the reciprocal
parameter degree-gap certificate; no degree-gap hypothesis is hidden here. -/
theorem reciprocal_exists_distinct_dominant
    (P Q : ℂ → ℂ[X]) (k : ℕ)
    (hQ : ∀ z : ℂ, z ≠ 0 → Q z = (P z⁻¹).scaleRoots (z ^ k))
    (h : ∃ z : ℂ, z.im ≠ 0 ∧ ∃ u ∈ (Q z).roots, ∃ v ∈ (Q z).roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ (Q z).roots, ‖w‖ ≤ ‖u‖) :
    ∃ x : ℂ, x.im ≠ 0 ∧ ∃ u ∈ (P x).roots, ∃ v ∈ (P x).roots,
      u ≠ v ∧ ‖u‖ = ‖v‖ ∧ ∀ w ∈ (P x).roots, ‖w‖ ≤ ‖u‖ := by
  obtain ⟨z, hz, ht⟩ := h
  have hz0 : z ≠ 0 := fun h => hz (h ▸ rfl)
  refine ⟨z⁻¹, (inv_im_ne_zero_iff z).mpr hz, ?_⟩
  rw [hQ z hz0] at ht
  exact (exists_distinct_dominant_scaleRoots_iff _ (pow_ne_zero k hz0)).mp ht

end Polynomial
