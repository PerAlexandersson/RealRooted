/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# Continuity of a uniquely dominant root value

A maximum-modulus root selection is continuous wherever its value is uniquely
dominant. Root multiplicity need not be one: the proof uses the multiset
continuity of polynomial roots and the strict gap to every different root.
This supplies the continuous loop required by the degree-gap argument in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

private theorem exists_pos_norm_gap (s : Finset ℂ) (u : ℂ)
    (h : ∀ z ∈ s, z ≠ u → ‖z‖ < ‖u‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ s, z ≠ u → 4 * δ ≤ ‖u‖ - ‖z‖ := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, one_pos, fun z hz => (Finset.notMem_empty z hz).elim⟩
  | @insert a s ha ih =>
    intro h
    obtain ⟨δ, hδ, hgap⟩ := ih (fun z hz => h z (Finset.mem_insert_of_mem hz))
    by_cases hau : a = u
    · refine ⟨δ, hδ, fun z hz hzu => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hzu hau).elim
      · exact hgap z hz hzu
    · have hpos : 0 < (‖u‖ - ‖a‖) / 4 := by
        have := h a (Finset.mem_insert_self a s) hau
        linarith
      refine ⟨min δ ((‖u‖ - ‖a‖) / 4), lt_min hδ hpos, fun z hz hzu => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · linarith [min_le_right δ ((‖u‖ - ‖z‖) / 4)]
      · linarith [hgap z hz hzu, min_le_left δ ((‖u‖ - ‖a‖) / 4)]

/-- A root selection of maximal modulus is continuous at a uniquely dominant
value in a fixed-degree family with continuous coefficients. Simplicity is not required. -/
theorem continuousAt_of_isRoot_of_unique_dominant
    {X : Type*} [TopologicalSpace X] {F : X → ℂ[X]} {g : X → ℂ} {x₀ : X} {d : ℕ}
    (hF : ∀ i ≤ d, ContinuousAt (fun x => (F x).coeff i) x₀)
    (hdeg : ∀ x, (F x).degree = d)
    (hroot : ∀ x, g x ∈ (F x).roots)
    (hmax : ∀ x, ∀ z ∈ (F x).roots, ‖z‖ ≤ ‖g x‖)
    (huniq : ∀ z ∈ (F x₀).roots, z ≠ g x₀ → ‖z‖ < ‖g x₀‖) :
    ContinuousAt g x₀ := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_norm_gap (F x₀).roots.toFinset (g x₀)
    (fun z hz => huniq z (Multiset.mem_toFinset.mp hz))
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hrel := eventually_rel_roots_norm_sub_lt hF (Filter.Eventually.of_forall hdeg) hη
  filter_upwards [hrel] with x hx
  obtain ⟨v, hv, hnear⟩ := Multiset.exists_mem_of_rel_of_mem hx (hroot x₀)
  obtain ⟨w, hw, hnear'⟩ :=
    Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hx) (hroot x)
  change ‖w - g x‖ < η at hnear'
  have heq : w = g x₀ := by
    by_contra hne
    have hsep := hgap w (Multiset.mem_toFinset.mpr hw) hne
    have h₁ := norm_sub_norm_le (g x₀) v
    have h₂ := norm_sub_norm_le (g x) w
    have hmaxv := hmax x v hv
    rw [norm_sub_rev] at hnear'
    have hηδ : η ≤ δ := min_le_right _ _
    linarith
  rw [heq] at hnear'
  exact (show dist (g x) (g x₀) < η by
    simpa only [dist_eq_norm, norm_sub_rev] using hnear').trans_le (min_le_left _ _)

end Polynomial
