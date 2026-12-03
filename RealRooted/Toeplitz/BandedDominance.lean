/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Dominant subset products for banded Toeplitz symbols

Widom bases have a common nonzero factor times products of a fixed number of
inverse roots. Such a product is maximal exactly when every selected modulus is
at least every unselected modulus; it is uniquely maximal exactly when all these
comparisons are strict. These statements allow arbitrary ties and are the finite
selection step of Schmidt--Spitzer, tracked in issue #2529.
-/

@[expose] public section

namespace RealRooted.Toeplitz

open Finset

private theorem prod_norm_le_of_separated {ι : Type*} [DecidableEq ι] (z : ι → ℂ)
    (s t : Finset ι) (hc : t.card = s.card)
    (hsep : ∀ i ∈ t \ s, ∀ j ∈ s \ t, ‖z i‖ ≤ ‖z j‖) :
    ‖∏ i ∈ t, z i‖ ≤ ‖∏ i ∈ s, z i‖ := by
  classical
  have hec : Fintype.card ↥(t \ s) = Fintype.card ↥(s \ t) := by
    simpa only [Fintype.card_coe] using card_sdiff_comm hc
  let e := Fintype.equivOfCardEq hec
  have hle : (∏ i ∈ t \ s, ‖z i‖) ≤ ∏ i ∈ s \ t, ‖z i‖ := by
    rw [← prod_coe_sort (t \ s), ← prod_coe_sort (s \ t)]
    calc
      _ ≤ ∏ i : ↥(t \ s), ‖z (e i)‖ :=
        prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => hsep i i.property (e i) (e i).property)
      _ = _ := Fintype.prod_equiv e _ _ (fun _ => rfl)
  have ht : (∏ i ∈ t \ s, ‖z i‖) * ∏ i ∈ s ∩ t, ‖z i‖ = ∏ i ∈ t, ‖z i‖ := by
    simpa only [sdiff_inter_self_right] using
      (prod_sdiff (inter_subset_right (s₁ := s) (s₂ := t)) (f := fun i => ‖z i‖))
  have hs : (∏ i ∈ s \ t, ‖z i‖) * ∏ i ∈ s ∩ t, ‖z i‖ = ∏ i ∈ s, ‖z i‖ := by
    simpa only [sdiff_inter_self_left] using
      (prod_sdiff (inter_subset_left (s₁ := s) (s₂ := t)) (f := fun i => ‖z i‖))
  rw [norm_prod, norm_prod, ← ht, ← hs]
  exact mul_le_mul_of_nonneg_right hle (prod_nonneg fun _ _ => norm_nonneg _)

private theorem prod_norm_lt_of_separated {ι : Type*} [DecidableEq ι] (z : ι → ℂ)
    (s t : Finset ι) (hc : t.card = s.card) (hne : t ≠ s)
    (hz : ∀ i ∈ t, z i ≠ 0)
    (hsep : ∀ i ∈ t \ s, ∀ j ∈ s \ t, ‖z i‖ < ‖z j‖) :
    ‖∏ i ∈ t, z i‖ < ‖∏ i ∈ s, z i‖ := by
  classical
  have hec : Fintype.card ↥(t \ s) = Fintype.card ↥(s \ t) := by
    simpa only [Fintype.card_coe] using card_sdiff_comm hc
  let e := Fintype.equivOfCardEq hec
  have htne : (t \ s).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    intro hsub
    exact hne (eq_of_subset_of_card_le hsub hc.ge)
  obtain ⟨i, hi⟩ := htne
  have hlt : (∏ i ∈ t \ s, ‖z i‖) < ∏ i ∈ s \ t, ‖z i‖ := by
    rw [← prod_coe_sort (t \ s), ← prod_coe_sort (s \ t)]
    calc
      _ < ∏ i : ↥(t \ s), ‖z (e i)‖ :=
        prod_lt_prod₀ (fun i _ => norm_pos_iff.mpr (hz i ((mem_sdiff.mp i.property).1)))
          (fun i _ => (hsep i i.property (e i) (e i).property).le)
          ⟨⟨i, hi⟩, mem_univ _, hsep i hi (e ⟨i, hi⟩) (e ⟨i, hi⟩).property⟩
      _ = _ := Fintype.prod_equiv e _ _ (fun _ => rfl)
  have ht : (∏ i ∈ t \ s, ‖z i‖) * ∏ i ∈ s ∩ t, ‖z i‖ = ∏ i ∈ t, ‖z i‖ := by
    simpa only [sdiff_inter_self_right] using
      (prod_sdiff (inter_subset_right (s₁ := s) (s₂ := t)) (f := fun i => ‖z i‖))
  have hs : (∏ i ∈ s \ t, ‖z i‖) * ∏ i ∈ s ∩ t, ‖z i‖ = ∏ i ∈ s, ‖z i‖ := by
    simpa only [sdiff_inter_self_left] using
      (prod_sdiff (inter_subset_left (s₁ := s) (s₂ := t)) (f := fun i => ‖z i‖))
  rw [norm_prod, norm_prod, ← ht, ← hs]
  exact mul_lt_mul_of_pos_right hlt
    (prod_pos fun i hi => norm_pos_iff.mpr (hz i (mem_of_mem_inter_right hi)))

/-- A separated subset has maximal product modulus among subsets of the same size.
Equal moduli within either group or across the selection boundary are allowed. -/
theorem norm_prod_le_of_subset_separated {ι : Type*} (z : ι → ℂ)
    {u s t : Finset ι} (ht : t ⊆ u) (hc : t.card = s.card)
    (hsep : ∀ i ∈ s, ∀ j ∈ u, j ∉ s → ‖z j‖ ≤ ‖z i‖) :
    ‖∏ i ∈ t, z i‖ ≤ ‖∏ i ∈ s, z i‖ := by
  classical
  exact prod_norm_le_of_separated z s t hc (fun i hi j hj =>
    hsep j ((mem_sdiff.mp hj).1) i (ht ((mem_sdiff.mp hi).1)) (mem_sdiff.mp hi).2)

/-- A strict separation at the selection boundary gives a unique dominant subset
product. No distinctness assumption on roots within the two groups is needed. -/
theorem norm_prod_lt_of_subset_separated {ι : Type*} (z : ι → ℂ)
    {u s t : Finset ι} (ht : t ⊆ u) (hc : t.card = s.card) (hne : t ≠ s)
    (hz : ∀ i ∈ u, z i ≠ 0)
    (hsep : ∀ i ∈ s, ∀ j ∈ u, j ∉ s → ‖z j‖ < ‖z i‖) :
    ‖∏ i ∈ t, z i‖ < ‖∏ i ∈ s, z i‖ := by
  classical
  exact prod_norm_lt_of_separated z s t hc hne (fun i hi => hz i (ht hi))
    (fun i hi j hj => hsep j ((mem_sdiff.mp hj).1) i
      (ht ((mem_sdiff.mp hi).1)) (mem_sdiff.mp hi).2)

/-- Maximal subset products are precisely those selecting largest moduli. This is
an equivalence for all nonzero root alphabets, including arbitrary modulus ties. -/
theorem dominant_subset_prod_iff {ι : Type*} (z : ι → ℂ)
    {u s : Finset ι} (hs : s ⊆ u) (hz : ∀ i ∈ u, z i ≠ 0) :
    (∀ t ⊆ u, t.card = s.card → ‖∏ i ∈ t, z i‖ ≤ ‖∏ i ∈ s, z i‖) ↔
      ∀ i ∈ s, ∀ j ∈ u, j ∉ s → ‖z j‖ ≤ ‖z i‖ := by
  classical
  refine ⟨?_, fun h t ht hc => norm_prod_le_of_subset_separated z ht hc h⟩
  intro h i hi j hj hjs
  have hsub : insert j (s.erase i) ⊆ u := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hj
    · exact hs (mem_of_mem_erase hk)
  have hcard : (insert j (s.erase i)).card = s.card := by
    rw [card_insert_of_notMem (fun hj' => hjs (mem_of_mem_erase hj')),
      card_erase_of_mem hi]
    have := card_pos.mpr ⟨i, hi⟩
    lia
  have hp := h _ hsub hcard
  rw [prod_insert (fun hj' => hjs (mem_of_mem_erase hj')),
    ← mul_prod_erase s z hi, norm_mul, norm_mul] at hp
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr
    (prod_ne_zero_iff.mpr (fun k hk => hz k (hs (mem_of_mem_erase hk)))))).mp hp

/-- Unique dominance of a subset product is equivalent to strict separation of
selected and unselected moduli. Repeated roots inside either group are allowed. -/
theorem unique_dominant_subset_prod_iff {ι : Type*} (z : ι → ℂ)
    {u s : Finset ι} (hs : s ⊆ u) (hz : ∀ i ∈ u, z i ≠ 0) :
    (∀ t ⊆ u, t.card = s.card → t ≠ s →
      ‖∏ i ∈ t, z i‖ < ‖∏ i ∈ s, z i‖) ↔
      ∀ i ∈ s, ∀ j ∈ u, j ∉ s → ‖z j‖ < ‖z i‖ := by
  classical
  refine ⟨?_, fun h t ht hc hne =>
    norm_prod_lt_of_subset_separated z ht hc hne hz h⟩
  intro h i hi j hj hjs
  have hsub : insert j (s.erase i) ⊆ u := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · exact hj
    · exact hs (mem_of_mem_erase hk)
  have hcard : (insert j (s.erase i)).card = s.card := by
    rw [card_insert_of_notMem (fun hj' => hjs (mem_of_mem_erase hj')),
      card_erase_of_mem hi]
    have := card_pos.mpr ⟨i, hi⟩
    lia
  have hne : insert j (s.erase i) ≠ s := by
    intro he
    exact hjs (he ▸ mem_insert_self j (s.erase i))
  have hp := h _ hsub hcard hne
  rw [prod_insert (fun hj' => hjs (mem_of_mem_erase hj')),
    ← mul_prod_erase s z hi, norm_mul, norm_mul] at hp
  exact (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr
    (prod_ne_zero_iff.mpr (fun k hk => hz k (hs (mem_of_mem_erase hk)))))).mp hp

/-- The subset indexing the `r` largest roots in a decreasing modulus enumeration. -/
def largestRootSubset (r s : ℕ) : Finset (Fin (r + s)) :=
  univ.map (Fin.castAddEmb s)

/-- Membership in the first `r` positions of the root enumeration. -/
theorem mem_largestRootSubset {r s : ℕ} (i : Fin (r + s)) :
    i ∈ largestRootSubset r s ↔ i.val < r := by
  simp only [largestRootSubset, mem_map, mem_univ, true_and, Fin.castAddEmb_apply]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩

/-- The largest-root subset has the prescribed size. -/
theorem card_largestRootSubset (r s : ℕ) : (largestRootSubset r s).card = r := by
  rw [largestRootSubset, card_map, card_univ, Fintype.card_fin]

/-- Largest-modulus roots give a maximal subset product even when there are ties. -/
theorem norm_prod_le_largestRootSubset {r s : ℕ} (z : Fin (r + s) → ℂ)
    (hmono : Antitone fun i => ‖z i‖) {I : Finset (Fin (r + s))} (hI : I.card = r) :
    ‖∏ i ∈ I, z i‖ ≤ ‖∏ i ∈ largestRootSubset r s, z i‖ := by
  apply norm_prod_le_of_subset_separated z (subset_univ I)
    (hI.trans (card_largestRootSubset r s).symm)
  intro i hi j _ hj
  rw [mem_largestRootSubset] at hi hj
  exact hmono (by change i.val ≤ j.val; lia)

/-- The largest-root product is uniquely dominant exactly when the two moduli at
the selection boundary differ strictly. The indices are zero-based. -/
theorem unique_dominant_largestRootSubset_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (z : Fin (r + s) → ℂ) (hmono : Antitone fun i => ‖z i‖) (hz : ∀ i, z i ≠ 0) :
    (∀ I : Finset (Fin (r + s)), I.card = r → I ≠ largestRootSubset r s →
      ‖∏ i ∈ I, z i‖ < ‖∏ i ∈ largestRootSubset r s, z i‖) ↔
    ‖z ⟨r, by lia⟩‖ < ‖z ⟨r - 1, by lia⟩‖ := by
  have he := unique_dominant_subset_prod_iff z
    (subset_univ (largestRootSubset r s)) (fun i _ => hz i)
  have he' : (∀ I : Finset (Fin (r + s)), I.card = r → I ≠ largestRootSubset r s →
      ‖∏ i ∈ I, z i‖ < ‖∏ i ∈ largestRootSubset r s, z i‖) ↔
      ∀ i ∈ largestRootSubset r s, ∀ j : Fin (r + s), j ∉ largestRootSubset r s →
        ‖z j‖ < ‖z i‖ := by
    simpa only [card_largestRootSubset, subset_univ, forall_const, mem_univ,
      forall_true_left] using he
  rw [he']
  constructor
  · intro h
    exact h ⟨r - 1, by lia⟩ (mem_largestRootSubset _ |>.mpr (by lia))
      ⟨r, by lia⟩ (by rw [mem_largestRootSubset]; exact lt_irrefl r)
  · intro h i hi j hj
    rw [mem_largestRootSubset] at hi hj
    have hl := hmono (show (⟨r, by lia⟩ : Fin (r + s)) ≤ j by change r ≤ j.val; lia)
    have hu := hmono (show i ≤ (⟨r - 1, by lia⟩ : Fin (r + s)) by
      change i.val ≤ r - 1; lia)
    exact hl.trans_lt (h.trans_le hu)

/-- Two distinct maximal subset products exist exactly at the central modulus tie.
The displayed largest-root product is always maximal by
`norm_prod_le_largestRootSubset`; thus equality here gives two dominant terms. -/
theorem exists_dominant_subset_tie_iff {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (z : Fin (r + s) → ℂ) (hmono : Antitone fun i => ‖z i‖) (hz : ∀ i, z i ≠ 0) :
    (∃ I : Finset (Fin (r + s)), I.card = r ∧ I ≠ largestRootSubset r s ∧
      ‖∏ i ∈ I, z i‖ = ‖∏ i ∈ largestRootSubset r s, z i‖) ↔
      ‖z ⟨r - 1, by lia⟩‖ = ‖z ⟨r, by lia⟩‖ := by
  have he := unique_dominant_largestRootSubset_iff hr hs z hmono hz
  have hle := hmono (show (⟨r - 1, by lia⟩ : Fin (r + s)) ≤ ⟨r, by lia⟩ by
    change r - 1 ≤ r; lia)
  constructor
  · rintro ⟨I, hI, hne, hprod⟩
    apply le_antisymm _ hle
    by_contra hn
    have hu := he.mpr (lt_of_not_ge hn) I hI hne
    exact (ne_of_lt hu) hprod
  · intro htie
    have hnot : ¬∀ I : Finset (Fin (r + s)), I.card = r →
        I ≠ largestRootSubset r s →
        ‖∏ i ∈ I, z i‖ < ‖∏ i ∈ largestRootSubset r s, z i‖ := by
      intro hu
      exact (ne_of_lt (he.mp hu)) htie.symm
    push Not at hnot
    obtain ⟨I, hI, hne, hprod⟩ := hnot
    exact ⟨I, hI, hne, le_antisymm (norm_prod_le_largestRootSubset z hmono hI) hprod⟩

end RealRooted.Toeplitz
