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
  by_cases ht : (s.filter (· ≠ u)).Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := Finset.exists_min_image _ (fun z => ‖u‖ - ‖z‖) ht
    rw [Finset.mem_filter] at hz₀
    refine ⟨(‖u‖ - ‖z₀‖) / 4, by linarith [h z₀ hz₀.1 hz₀.2], fun z hz hzu => ?_⟩
    linarith [hmin z (Finset.mem_filter.2 ⟨hz, hzu⟩)]
  · exact ⟨1, one_pos, fun z hz hzu => (ht ⟨z, Finset.mem_filter.2 ⟨hz, hzu⟩⟩).elim⟩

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
  refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [eventually_rel_roots_norm_sub_lt hF (Filter.Eventually.of_forall hdeg)
    (lt_min hε hδ)] with x hx
  obtain ⟨v, hv, hnear⟩ := Multiset.exists_mem_of_rel_of_mem hx (hroot x₀)
  obtain ⟨w, hw, hnear'⟩ :=
    Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.mpr hx) (hroot x)
  have hlt : ‖g x - w‖ < min ε δ := by rwa [norm_sub_rev]
  have heq : w = g x₀ := by
    by_contra hne
    linarith [hgap w (Multiset.mem_toFinset.mpr hw) hne, norm_sub_norm_le (g x₀) v,
      norm_sub_norm_le (g x) w, hmax x v hv, min_le_right ε δ]
  subst heq
  simpa only [dist_eq_norm] using hlt.trans_le (min_le_left _ _)

end Polynomial
