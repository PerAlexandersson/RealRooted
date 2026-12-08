/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Interlacing of roots along a complex line

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.

Source: `PaperLib/Analysis/Interlacing/ComplexLine.lean`, restricted to
root coordinates and the monotone and antitone interlacing criteria.
Used for Akihiro Higashitani and Yumi Yamada, *The distribution of roots of
Ehrhart polynomials for the dual of root polytopes of type C*, arXiv:2105.11677.
-/

@[expose] public section

namespace Polynomial

/-! ### Complex affine lines and sorted root coordinates -/

section ComplexLineAndCoords

/-- The real affine line `β + ℝ · γ` in the complex plane `ℂ`. -/
def complexLine (β γ : ℂ) : Set ℂ := {z : ℂ | ∃ t : ℝ, z = β + (t : ℂ) * γ}
lemma complexLine_def (β γ : ℂ) :
    complexLine β γ = {z : ℂ | ∃ t : ℝ, z = β + (t : ℂ) * γ} := rfl
@[simp, grind =] lemma mem_complexLine_iff {β γ z : ℂ} :
    z ∈ complexLine β γ ↔ ∃ t : ℝ, z = β + (t : ℂ) * γ := Iff.rfl
/-- The basepoint `β` belongs to `complexLine β γ`. -/
lemma self_mem_complexLine (β γ : ℂ) : β ∈ complexLine β γ := ⟨0, by simp⟩
/-- Every point of the form `β + t * γ` (`t : ℝ`) belongs to `complexLine β γ`. -/
lemma add_real_mul_mem_complexLine (β γ : ℂ) (t : ℝ) :
    β + (t : ℂ) * γ ∈ complexLine β γ := ⟨t, rfl⟩

/-- For `γ ≠ 0`, a complex number `z` lies on `complexLine β γ` if and only if `(z - β) / γ` has
zero imaginary part. -/
theorem mem_complexLine_iff_im_div_eq_zero {β γ z : ℂ} (hγ : γ ≠ 0) :
    z ∈ complexLine β γ ↔ ((z - β) / γ).im = 0 := by
  rw [mem_complexLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun him ↦ ⟨((z - β) / γ).re, ?_⟩⟩
  · subst ht; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hγ, Complex.ofReal_im]
  · have hdiv : (z - β) / γ = (((z - β) / γ).re : ℂ) := by apply Complex.ext <;> simp [him]
    have hsub : z - β = (((z - β) / γ).re : ℂ) * γ := by rw [← hdiv, div_mul_cancel₀ _ hγ]
    linear_combination hsub
/-- Membership on the vertical critical line `-1/2 + ℝ · i` is equivalent to `z.re = -1 / 2`. -/
theorem mem_complexLine_neg_half_I_iff {z : ℂ} :
    z ∈ complexLine (-1 / 2) Complex.I ↔ z.re = -1 / 2 := by
  rw [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun hre ↦ ⟨z.im, by apply Complex.ext <;> simp [hre]⟩⟩
@[simp] lemma complexLine_neg_dir (β γ : ℂ) :
    complexLine β (-γ) = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
@[simp] lemma complexLine_shift (β γ : ℂ) (r : ℝ) :
    complexLine (β + (r : ℂ) * γ) γ = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨r + t, by push_cast; linear_combination ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t - r, by push_cast; linear_combination ht⟩⟩
/-- Scaling the direction vector by a nonzero real scalar leaves `complexLine β γ` unchanged. -/
lemma complexLine_smul_dir (β γ : ℂ) {c : ℝ} (hc : c ≠ 0) :
    complexLine β ((c : ℂ) * γ) = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t * c, by push_cast; linear_combination ht⟩, fun ⟨t, ht⟩ ↦ ⟨t / c, ?_⟩⟩
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [ht, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hc']
lemma mem_complexLine_zero_one_iff {z : ℂ} :
    z ∈ complexLine 0 1 ↔ z.im = 0 := by
  simpa using mem_complexLine_iff_im_div_eq_zero (β := 0) (γ := 1) (z := z) one_ne_zero

/-- The real affine coordinate `Re((z - β) / γ)` of `z : ℂ` along `β + ℝ · γ`. -/
noncomputable def lineCoord (β γ z : ℂ) : ℝ := ((z - β) / γ).re
lemma lineCoord_def (β γ z : ℂ) : lineCoord β γ z = ((z - β) / γ).re := rfl
@[simp] lemma lineCoord_self (β γ : ℂ) : lineCoord β γ β = 0 := by simp [lineCoord]
/-- For `γ ≠ 0`, `lineCoord β γ` recovers the real parameter `t` of `β + t * γ`. -/
@[simp, grind =] lemma lineCoord_add_real_mul {β γ : ℂ} (hγ : γ ≠ 0) (t : ℝ) :
    lineCoord β γ (β + (t : ℂ) * γ) = t := by
  rw [lineCoord, add_sub_cancel_left, mul_div_cancel_right₀ _ hγ, Complex.ofReal_re]
/-- Every point `z ∈ complexLine β γ` equals `β + lineCoord β γ z * γ`. -/
theorem eq_add_lineCoord_mul_of_mem_complexLine {β γ z : ℂ} (hz : z ∈ complexLine β γ) :
    z = β + (lineCoord β γ z : ℂ) * γ := by
  rcases hz with ⟨t, rfl⟩; by_cases hγ : γ = 0 <;> simp [hγ]
@[simp] lemma lineCoord_neg_dir (β γ z : ℂ) :
    lineCoord β (-γ) z = -lineCoord β γ z := by simp [lineCoord, div_neg]
/-- Shifting the basepoint by `r * γ` (`γ ≠ 0`) subtracts `r` from `lineCoord`. -/
lemma lineCoord_shift {β γ : ℂ} (hγ : γ ≠ 0) (r : ℝ) (z : ℂ) :
    lineCoord (β + (r : ℂ) * γ) γ z = lineCoord β γ z - r := by
  have hdiv : (z - (β + (r : ℂ) * γ)) / γ = (z - β) / γ - (r : ℂ) := by
    rw [sub_add_eq_sub_sub, sub_div, mul_div_cancel_right₀ _ hγ]
  rw [lineCoord, lineCoord, hdiv, Complex.sub_re, Complex.ofReal_re]
/-- Scaling the direction `γ` by `c : ℝ` scales `lineCoord` by `c⁻¹`. -/
lemma lineCoord_smul_dir (β γ : ℂ) (c : ℝ) (z : ℂ) :
    lineCoord β ((c : ℂ) * γ) z = c⁻¹ * lineCoord β γ z := by
  have hdiv : (z - β) / ((c : ℂ) * γ) = ((c⁻¹ : ℝ) : ℂ) * ((z - β) / γ) := by
    rw [Complex.ofReal_inv, div_mul_eq_div_div_swap, div_eq_inv_mul]
  rw [lineCoord, lineCoord, hdiv, Complex.re_ofReal_mul]
@[simp] lemma lineCoord_zero_one (z : ℂ) : lineCoord 0 1 z = z.re := by simp [lineCoord]

/-- The real line coordinates of the complex roots of `f` (counted with multiplicity) sorted in
nondecreasing order. -/
noncomputable def sortedLineCoords (β γ : ℂ) (f : ℂ[X]) : List ℝ :=
  (f.roots.map (lineCoord β γ)).sort (· ≤ ·)
lemma sortedLineCoords_def (β γ : ℂ) (f : ℂ[X]) :
    f.sortedLineCoords β γ = (f.roots.map (lineCoord β γ)).sort (· ≤ ·) := rfl
@[simp] lemma sortedLineCoords_zero (β γ : ℂ) : (0 : ℂ[X]).sortedLineCoords β γ = [] := by
  simp [sortedLineCoords]
@[simp] lemma sortedLineCoords_C (β γ c : ℂ) : (C c).sortedLineCoords β γ = [] := by
  simp [sortedLineCoords]
@[simp] lemma sortedLineCoords_C_mul {c : ℂ} (hc : c ≠ 0) (β γ : ℂ) (f : ℂ[X]) :
    (C c * f).sortedLineCoords β γ = f.sortedLineCoords β γ := by
  simp [sortedLineCoords, roots_C_mul f hc]
@[simp, grind =] lemma length_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    (f.sortedLineCoords β γ).length = f.roots.card := by simp [sortedLineCoords]
/-- Every nonzero complex polynomial `f` has `sortedLineCoords` of length `f.natDegree`. -/
theorem length_sortedLineCoords_eq_natDegree {β γ : ℂ} {f : ℂ[X]} (hf : f ≠ 0) :
    (f.sortedLineCoords β γ).length = f.natDegree := by
  rw [length_sortedLineCoords]
  exact ((degree_eq_iff_natDegree_eq hf).mp ((IsAlgClosed.splits f).degree_eq_card_roots hf)).symm
/-- Coercing `sortedLineCoords` back to `Multiset ℝ` recovers `f.roots.map (lineCoord β γ)`. -/
lemma coe_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    ((f.sortedLineCoords β γ : List ℝ) : Multiset ℝ) = f.roots.map (lineCoord β γ) :=
  Multiset.sort_eq _ (· ≤ ·)
@[simp, grind =] lemma mem_sortedLineCoords {β γ : ℂ} {f : ℂ[X]} {t : ℝ} :
    t ∈ f.sortedLineCoords β γ ↔ t ∈ f.roots.map (lineCoord β γ) :=
  Multiset.mem_sort _
/-- The list `sortedLineCoords` is pairwise nondecreasing (`· ≤ ·`). -/
lemma pairwise_le_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    (f.sortedLineCoords β γ).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)
/-- Indexing `sortedLineCoords` is monotone. -/
lemma sortedLineCoords_monotone {β γ : ℂ} {f : ℂ[X]} {i j : ℕ}
    (hi : i < (f.sortedLineCoords β γ).length) (hj : j < (f.sortedLineCoords β γ).length)
    (hij : i ≤ j) :
    (f.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (pairwise_le_sortedLineCoords β γ f) i j hi hj)

private lemma eq_of_perm_of_pairwise_le {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) h₁ h₂
private lemma sort_le_map_neg (M : Multiset ℝ) :
    (M.map (- ·)).sort (· ≤ ·) = (M.sort (· ≤ ·)).reverse.map (- ·) :=
  eq_of_perm_of_pairwise_le
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.coe_reverse,
          Multiset.sort_eq])
    (Multiset.pairwise_sort _ (· ≤ ·))
    ((List.pairwise_reverse.mpr ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ h)).map (- ·)
      fun _ _ h ↦ neg_le_neg h)
private lemma getElem_reverse_of_eq (l : List ℝ) {n i k : ℕ} (hl : l.length = n)
    (hk : n - 1 - i = k) (hi : i < l.reverse.length) (hk' : k < l.length) :
    l.reverse[i] = l[k] := by simp [List.getElem_reverse, hl, hk]
private lemma roots_eq_map_of_strictMono_isRoot {β γ : ℂ} {f : ℂ[X]} {d : ℕ} {u : Fin d → ℝ}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hd : f.natDegree = d) (hu : StrictMono u)
    (hroot : ∀ i : Fin d, f.IsRoot (β + (u i : ℂ) * γ)) :
    f.roots = ((List.finRange d).map fun i ↦ β + (u i : ℂ) * γ : Multiset ℂ) := by
  set φ : Fin d → ℂ := fun i ↦ β + (u i : ℂ) * γ
  have hφ : Function.Injective φ := fun i j hij ↦ hu.injective (by
    simpa [φ, lineCoord_add_real_mul hγ] using congrArg (lineCoord β γ) hij)
  set L : List ℂ := (List.finRange d).map φ
  have hnd : (L : Multiset ℂ).Nodup := Multiset.coe_nodup.mpr ((List.nodup_finRange d).map hφ)
  have hle : (L : Multiset ℂ) ≤ f.roots := Multiset.le_iff_count.mpr fun z ↦ by
    by_cases hz : z ∈ (L : Multiset ℂ)
    · rw [Multiset.count_eq_one_of_mem hnd hz]
      rcases List.mem_map.mp (Multiset.mem_coe.mp hz) with ⟨i, _, rfl⟩
      exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr ((mem_roots hf).mpr (hroot i)))
    · simp [Multiset.count_eq_zero_of_notMem hz]
  exact (Multiset.eq_of_le_of_card_le hle (by simpa [L, ← hd] using card_roots' f)).symm

/-- If `f` of degree `d` has `d` roots `β + u i * γ` along `complexLine β γ` parameterized by a
strictly increasing map `u : Fin d → ℝ`, then all roots of `f` lie on `complexLine β γ` and
`f.sortedLineCoords β γ = (List.finRange d).map u`. -/
theorem sortedLineCoords_eq_map_of_strictMono {β γ : ℂ} {f : ℂ[X]} {d : ℕ} {u : Fin d → ℝ}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hd : f.natDegree = d) (hu : StrictMono u)
    (hroot : ∀ i : Fin d, f.IsRoot (β + (u i : ℂ) * γ)) :
    f.sortedLineCoords β γ = (List.finRange d).map u ∧
      ∀ z ∈ f.roots, z ∈ complexLine β γ := by
  have hroots := roots_eq_map_of_strictMono_isRoot hγ hf hd hu hroot
  refine ⟨?_, fun z hz ↦ ?_⟩
  · apply eq_of_perm_of_pairwise_le
    · rw [← Multiset.coe_eq_coe, coe_sortedLineCoords, hroots, Multiset.map_coe, List.map_map]
      congr 1; apply List.map_congr_left; intro i _; exact lineCoord_add_real_mul hγ (u i)
    · exact pairwise_le_sortedLineCoords β γ f
    · exact ((List.pairwise_lt_finRange d).map u fun _ _ h ↦ hu h).imp le_of_lt
  · rw [hroots, Multiset.mem_coe, List.mem_map] at hz
    rcases hz with ⟨i, _, rfl⟩; exact add_real_mul_mem_complexLine β γ (u i)

end ComplexLineAndCoords

/-! ### Complex-line root interlacing and reparametrization invariances -/

section ComplexLineInterlacing

/-- A nonzero complex polynomial `f` of degree `d = g.natDegree + 1` is interlaced along
`complexLine β γ` (`γ ≠ 0`) by a nonzero polynomial `g` of degree `d - 1` when all roots of `f`
and `g` lie on `complexLine β γ` and their sorted line coordinates `t = f.sortedLineCoords β γ` and
`s = g.sortedLineCoords β γ` satisfy `t[i] ≤ s[i] ≤ t[i + 1]` for every `0 ≤ i < d - 1`. -/
def IsLineInterlacedBy (β γ : ℂ) (f g : ℂ[X]) : Prop :=
  let t := f.sortedLineCoords β γ
  let s := g.sortedLineCoords β γ
  γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
    (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
    (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
    ∀ (i : ℕ) (hi : i + 1 < t.length) (hgi : i < s.length),
      t[i] ≤ s[i] ∧ s[i] ≤ t[i + 1]
lemma isLineInterlacedBy_def (β γ : ℂ) (f g : ℂ[X]) :
    IsLineInterlacedBy β γ f g =
      (γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
        (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
        (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
        ∀ (i : ℕ) (hi : i + 1 < (f.sortedLineCoords β γ).length)
          (hgi : i < (g.sortedLineCoords β γ).length),
          (f.sortedLineCoords β γ)[i] ≤ (g.sortedLineCoords β γ)[i] ∧
            (g.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[i + 1]) := rfl
@[simp, grind =] lemma isLineInterlacedBy_iff (β γ : ℂ) (f g : ℂ[X]) :
    IsLineInterlacedBy β γ f g ↔
      γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
        (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
        (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
        ∀ (i : ℕ) (hi : i + 1 < (f.sortedLineCoords β γ).length)
          (hgi : i < (g.sortedLineCoords β γ).length),
          (f.sortedLineCoords β γ)[i] ≤ (g.sortedLineCoords β γ)[i] ∧
            (g.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[i + 1] := Iff.rfl

/-- Criterion for `IsLineInterlacedBy` from strictly increasing root-coordinate parameterizations
`t : Fin (g.natDegree + 1) → ℝ` and `s : Fin g.natDegree → ℝ`. -/
theorem isLineInterlacedBy_of_strictMono {β γ : ℂ} {f g : ℂ[X]}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree = g.natDegree + 1)
    {t : Fin (g.natDegree + 1) → ℝ} (ht : StrictMono t)
    {s : Fin g.natDegree → ℝ} (hs : StrictMono s)
    (hf_root : ∀ i, f.IsRoot (β + (t i : ℂ) * γ))
    (hg_root : ∀ j, g.IsRoot (β + (s j : ℂ) * γ))
    (hinter : ∀ (i : ℕ) (hi : i < g.natDegree),
      t ⟨i, by lia⟩ ≤ s ⟨i, hi⟩ ∧ s ⟨i, hi⟩ ≤ t ⟨i + 1, by lia⟩) :
    IsLineInterlacedBy β γ f g := by
  obtain ⟨ht_eq, hf_line⟩ := sortedLineCoords_eq_map_of_strictMono hγ hf hdeg ht hf_root
  obtain ⟨hs_eq, hg_line⟩ := sortedLineCoords_eq_map_of_strictMono hγ hg rfl hs hg_root
  refine ⟨hγ, hf, hg, hdeg, hf_line, hg_line, fun i hi hgi ↦ ?_⟩
  have hi_deg : i < g.natDegree := by simpa [hs_eq] using hgi
  simpa [ht_eq, hs_eq] using hinter i hi_deg
/-- Reversing the direction vector `γ ↦ -γ` preserves `IsLineInterlacedBy`. -/
theorem isLineInterlacedBy_neg_dir {β γ : ℂ} {f g : ℂ[X]} :
    IsLineInterlacedBy β (-γ) f g ↔ IsLineInterlacedBy β γ f g := by
  suffices aux : ∀ {δ : ℂ}, IsLineInterlacedBy β δ f g → IsLineInterlacedBy β (-δ) f g from
    ⟨fun h ↦ by simpa using aux h, aux⟩
  intro δ ⟨hδ, hf, hg, hdeg, hfL, hgL, hinter⟩
  have hcoords : ∀ p : ℂ[X], p.sortedLineCoords β (-δ) =
      (p.sortedLineCoords β δ).reverse.map (- ·) := fun p ↦ by
    rw [sortedLineCoords, sortedLineCoords, ← sort_le_map_neg, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; simp [lineCoord_neg_dir]
  refine ⟨neg_ne_zero.mpr hδ, hf, hg, hdeg,
    fun z hz ↦ (complexLine_neg_dir β δ).symm ▸ hfL z hz,
    fun z hz ↦ (complexLine_neg_dir β δ).symm ▸ hgL z hz, fun i hi hgi ↦ ?_⟩
  have htf : (f.sortedLineCoords β δ).length = g.natDegree + 1 := by
    rw [length_sortedLineCoords_eq_natDegree hf, hdeg]
  have hsg : (g.sortedLineCoords β δ).length = g.natDegree :=
    length_sortedLineCoords_eq_natDegree hg
  have hi_deg : i < g.natDegree := by
    rw [hcoords g, List.length_map, List.length_reverse, hsg] at hgi; exact hgi
  set k := g.natDegree - 1 - i
  have hk_f : k + 1 < (f.sortedLineCoords β δ).length := by lia
  have hk_g : k < (g.sortedLineCoords β δ).length := by lia
  obtain ⟨h1, h2⟩ := hinter k hk_f hk_g
  simp only [hcoords f, hcoords g, List.getElem_map]
  rw [getElem_reverse_of_eq _ htf (k := k + 1) (by lia) (by rw [List.length_reverse]; lia) hk_f,
    getElem_reverse_of_eq _ hsg (k := k) (by lia) (by rw [List.length_reverse]; lia) hk_g,
    getElem_reverse_of_eq _ htf (k := k) (by lia)
      (by rw [List.length_reverse]; lia) (by lia)]
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩
/-- Criterion for `IsLineInterlacedBy` from strictly decreasing root-coordinate parameterizations
`t : Fin (g.natDegree + 1) → ℝ` and `s : Fin g.natDegree → ℝ`. -/
theorem isLineInterlacedBy_of_strictAnti {β γ : ℂ} {f g : ℂ[X]}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree = g.natDegree + 1)
    {t : Fin (g.natDegree + 1) → ℝ} (ht : StrictAnti t)
    {s : Fin g.natDegree → ℝ} (hs : StrictAnti s)
    (hf_root : ∀ i, f.IsRoot (β + (t i : ℂ) * γ))
    (hg_root : ∀ j, g.IsRoot (β + (s j : ℂ) * γ))
    (hinter : ∀ (i : ℕ) (hi : i < g.natDegree),
      t ⟨i + 1, by lia⟩ ≤ s ⟨i, hi⟩ ∧ s ⟨i, hi⟩ ≤ t ⟨i, by lia⟩) :
    IsLineInterlacedBy β γ f g := by
  rw [← isLineInterlacedBy_neg_dir]
  refine isLineInterlacedBy_of_strictMono (neg_ne_zero.mpr hγ) hf hg hdeg
    (t := fun i ↦ -t i) ht.neg (s := fun j ↦ -s j) hs.neg
    (fun i ↦ by simpa using hf_root i) (fun j ↦ by simpa using hg_root j) fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := hinter i hi
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩
end ComplexLineInterlacing

end Polynomial
