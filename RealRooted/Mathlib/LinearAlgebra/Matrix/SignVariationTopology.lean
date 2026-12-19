/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.SignVariation

/-!
# Topological properties of sign variations

This file proves the finite-dimensional lower semicontinuity of sign variations.
The result supplies the limit step in Karlin's Gaussian approximation argument
for variation-diminishing matrices.
-/

public section

open Filter Topology

namespace Fin

/-- Nonzero coordinates eventually retain their signs under convergence. -/
theorem eventually_sign_eq_of_tendsto
    {α : Type*} {l : Filter α} {n : ℕ}
    {f : α → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : Tendsto f l (𝓝 x)) :
    ∀ᶠ a in l, ∀ i, x i ≠ 0 →
      SignType.sign (f a i) = SignType.sign (x i) := by
  have hsign :
      ∀ i : Fin n, ∀ᶠ a in l, x i ≠ 0 →
        SignType.sign (f a i) = SignType.sign (x i) := by
    intro i
    by_cases hi : x i = 0
    · exact Filter.Eventually.of_forall fun _ hne => (hne hi).elim
    · have hiLimit := tendsto_pi_nhds.mp hf i
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · filter_upwards [hiLimit.eventually_lt_const hneg] with a ha
        intro
        rw [sign_neg ha, sign_neg hneg]
      · filter_upwards [hiLimit.eventually_const_lt hpos] with a ha
        intro
        rw [sign_pos ha, sign_pos hpos]
  exact Filter.eventually_all.mpr hsign

/-- Sign variations cannot increase when a convergent net reaches its limit. -/
theorem signVariations_le_of_tendsto
    {α : Type*} {l : Filter α} [l.NeBot] {n r : ℕ}
    {f : α → Fin n → ℝ} {x : Fin n → ℝ}
    (hf : Tendsto f l (𝓝 x))
    (hr : ∀ᶠ a in l, signVariations (f a) ≤ r) :
    signVariations x ≤ r := by
  let nz : List SignType := (List.ofFn (SignType.sign ∘ x)).filter (· ≠ 0)
  let d : List SignType := nz.destutter (· ≠ ·)
  have hd_ne (z : SignType) (hz : z ∈ d) : z ≠ 0 :=
    of_decide_eq_true (List.mem_filter.mp ((List.destutter_sublist (· ≠ ·) nz).mem hz)).2
  have hd_filter : d.filter (· ≠ 0) = d :=
    List.filter_eq_self.mpr fun z hz => by simp [hd_ne z hz]
  have key (y : Fin n → ℝ) : d.Sublist (List.ofFn (SignType.sign ∘ y)) ↔
      ∃ e : Fin d.length ↪o Fin n, ∀ k, d.get k = SignType.sign (y (e k)) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans (Fin.castOrderIso (by simp)).toOrderEmbedding, fun k => ?_⟩
      rw [he k]
      simp
      rfl
    · rintro ⟨e, he⟩
      exact ⟨e.trans (Fin.castOrderIso (by simp)).toOrderEmbedding, fun k => by rw [he k]; simp⟩
  obtain ⟨eN, he'⟩ := (key x).mp
    ((List.destutter_sublist (· ≠ ·) nz).trans List.filter_sublist)
  have hmono : ∀ᶠ a in l, signVariations x ≤ signVariations (f a) := by
    filter_upwards [eventually_sign_eq_of_tendsto hf] with a ha
    have hdsub := (key (f a)).mpr ⟨eN, fun k => by
      rw [he' k, ha (eN k) (by rw [← sign_ne_zero, ← he' k]; exact hd_ne _ (List.get_mem d k))]⟩
    have hdsub_nz : d.Sublist ((List.ofFn (SignType.sign ∘ f a)).filter (· ≠ 0)) := by
      simpa only [hd_filter] using hdsub.filter (· ≠ 0)
    simpa only [signVariations, List.signVariations, List.map_ofFn, d, nz] using
      Nat.sub_le_sub_right ((List.isChain_destutter (· ≠ ·) nz).length_le_length_destutter_ne
        hdsub_nz) 1
  obtain ⟨a, hxa, har⟩ := (hmono.and hr).exists
  exact hxa.trans har

/-- A convergent perturbation of a vector with nodal interior zeros eventually
has at most two additional sign variations. -/
theorem eventually_signVariations_le_add_two_of_tendsto_of_interior_nodal
    {α : Type*} {l : Filter α}
    {n : ℕ} {f : α → Fin (n + 2) → ℝ}
    {x : Fin (n + 2) → ℝ}
    (hf : Tendsto f l (𝓝 x))
    (hnodal : ∀ i : Fin n, x i.succ.castSucc = 0 →
      x i.castSucc.castSucc * x i.succ.succ < 0) :
    ∀ᶠ a in l,
      signVariations (f a) ≤ signVariations x + 2 := by
  filter_upwards [eventually_sign_eq_of_tendsto hf] with a ha
  exact signVariations_le_add_two_of_sign_eq_on_nonzero_of_interior_nodal ha hnodal

end Fin
