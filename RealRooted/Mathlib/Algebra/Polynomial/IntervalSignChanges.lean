/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.Linarith
import Mathlib.Order.Fin.Tuple
public import Mathlib.Basic.Real.Basic

/-!
# Polynomial roots from finite strict sign changes

A degree-`n` real polynomial that changes sign across `n` consecutive
intervals has one distinct root in each interval, and no other roots.

The kernel is stated for an increasing grid `x : Fin (n + 1) → ℝ`. We also give the
`ℕ`-indexed form (`x : ℕ → ℝ` increasing on `0, …, n`), the alternating-sign form
`0 < (-1) ^ (L + i) * p.eval (x i)`, and the forms with one extra sign point to the left
or to the right of the grid. The most general form takes `n` separated intervals
`l i < u i ≤ l j` (`i < j`) instead of a grid. Its proof combines the intermediate value
theorem `Polynomial.exists_isRoot_Ioo_of_eval_mul_neg` with Mathlib's root-count bound.
-/

public section

open Set Finset

noncomputable section

/-- Appending a point to a tuple keeps it strictly increasing exactly when the point lies
above every entry. -/
theorem Fin.strictMono_snoc {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α} {a : α} :
    StrictMono (Fin.snoc f a : Fin (n + 1) → α) ↔ StrictMono f ∧ ∀ i, f i < a := by
  rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
  simp [Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).not_ge]

/-- Adding a point below and a point above a strictly increasing tuple keeps it strictly
increasing. -/
theorem Fin.strictMono_cons_snoc {α : Type*} [Preorder α] {n : ℕ} {f : Fin n → α} {a b : α}
    (hf : StrictMono f) (ha : ∀ i, a < f i) (hb : ∀ i, f i < b) (hab : a < b) :
    StrictMono (Fin.cons a (Fin.snoc f b) : Fin (n + 2) → α) :=
  Fin.strictMono_cons.2 ⟨fun j ↦ Fin.lastCases (by simpa using hab) (fun i ↦ by simpa using ha i)
    j, Fin.strictMono_snoc.2 ⟨hf, hb⟩⟩

namespace Polynomial

/-- An alternating sign pattern on a grid gives strict sign changes. -/
theorem eval_mul_eval_neg_of_alternating {p : ℝ[X]} {n L : ℕ} {x : Fin (n + 1) → ℝ}
    (hsign : ∀ i, 0 < (-1 : ℝ) ^ (L + i.val) * p.eval (x i)) (i : Fin n) :
    p.eval (x i.castSucc) * p.eval (x i.succ) < 0 :=
  mul_neg_of_neg_one_pow_mul_pos (hsign i.castSucc) (by simpa [add_assoc] using hsign i.succ)

/-- The sign pattern `0 < (-1) ^ (n - i) * p.eval (x i)`, positive at the last grid point, gives
strict sign changes. -/
theorem eval_mul_eval_neg_of_alternating_sub {p : ℝ[X]} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hsign : ∀ i, 0 < (-1 : ℝ) ^ (n - i.val) * p.eval (x i)) (i : Fin n) :
    p.eval (x i.castSucc) * p.eval (x i.succ) < 0 := by
  have h := hsign i.castSucc
  rw [Fin.val_castSucc, show n - i.val = n - (i.val + 1) + 1 by lia] at h
  rw [mul_comm]
  exact mul_neg_of_neg_one_pow_mul_pos (hsign i.succ) h

/-- Strict sign changes on `n` separated open intervals select one root in each. The selected
roots inherit the order of the intervals. -/
theorem exists_ordered_roots_of_sign_changes_on_intervals {p : ℝ[X]} {n : ℕ}
    (l u : Fin n → ℝ) (hlu : ∀ i, l i < u i) (hsep : ∀ i j, i < j → u i ≤ l j)
    (hsign : ∀ i, p.eval (l i) * p.eval (u i) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i, l i < r i ∧ r i < u i ∧ p.IsRoot (r i) := by
  choose r hr using fun i ↦ exists_isRoot_Ioo_of_eval_mul_neg (hlu i) (hsign i)
  exact ⟨r, fun i j hij ↦ ((hr i).1.2.trans_le (hsep i j hij)).trans (hr j).1.1,
    fun i ↦ ⟨(hr i).1.1, (hr i).1.2, (hr i).2⟩⟩

/-- Strict sign changes on `n` separated open intervals exhaust the roots of a nonzero polynomial
of degree at most `n`: it has degree `n`, splits, and its roots are one increasing root in each
interval. -/
theorem roots_eq_ofFn_of_sign_changes_on_intervals {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (l u : Fin n → ℝ) (hlu : ∀ i, l i < u i) (hsep : ∀ i j, i < j → u i ≤ l j)
    (hsign : ∀ i, p.eval (l i) * p.eval (u i) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, l i < r i ∧ r i < u i ∧ p.IsRoot (r i)) ∧
      (↑(List.ofFn r) : Multiset ℝ) = p.roots ∧ p.Splits ∧ p.natDegree = n := by
  obtain ⟨r, hrmono, hr⟩ := exists_ordered_roots_of_sign_changes_on_intervals l u hlu hsep hsign
  have hle : (↑(List.ofFn r) : Multiset ℝ) ≤ p.roots :=
    (Multiset.le_iff_subset (Multiset.coe_nodup.2 (List.nodup_ofFn.2 hrmono.injective))).2
      fun z hz ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hz)
        exact (mem_roots hp).2 (hr i).2.2
  have hcard := Multiset.card_le_card hle
  have hdeg := card_roots' p
  simp only [Multiset.coe_card, List.length_ofFn] at hcard
  have heq := Multiset.eq_of_le_of_card_le hle (by simpa using hdeg.trans hdegree)
  exact ⟨r, hrmono, hr, heq, splits_iff_card_roots.2 (by lia), by lia⟩

/-- Strict sign changes at an increasing grid select one root in every open
gap. The selected roots inherit the grid order. -/
theorem exists_ordered_roots_of_strict_sign_changes {p : ℝ[X]} {n : ℕ}
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      ∀ i, x i.castSucc < r i ∧ r i < x i.succ ∧ p.IsRoot (r i) :=
  exists_ordered_roots_of_sign_changes_on_intervals _ _ (fun i ↦ hx i.castSucc_lt_succ)
    (fun _ _ hij ↦ hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)) hsign

/-- A strict sign grid exhausts the roots of a nonzero polynomial whose degree
is at most the number of gaps. The roots are simple, lie between the outer
grid points, and admit an increasing enumeration with one root per open gap. -/
theorem splits_nodup_ordered_roots_of_strict_sign_changes {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    (p.natDegree = n ∧ p.Splits ∧ p.roots.Nodup ∧
      ∀ z ∈ p.roots, x 0 < z ∧ z < x (Fin.last n)) ∧
      ∃ r : Fin n → ℝ, StrictMono r ∧
        (∀ i, x i.castSucc < r i ∧ r i < x i.succ ∧ p.IsRoot (r i)) ∧
        ∀ z ∈ p.roots, ∃ i, z = r i := by
  obtain ⟨r, hrmono, hr, heq, hspl, hdeg⟩ :=
    roots_eq_ofFn_of_sign_changes_on_intervals hp hdegree _ _
    (fun i ↦ hx i.castSucc_lt_succ) (fun _ _ hij ↦ hx.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    hsign
  have hcover (z : ℝ) (hz : z ∈ p.roots) : ∃ i, z = r i :=
    (List.mem_ofFn.1 (Multiset.mem_coe.1 (heq ▸ hz))).imp fun _ h ↦ h.symm
  refine ⟨⟨hdeg, hspl, heq ▸ Multiset.coe_nodup.2 (List.nodup_ofFn.2 hrmono.injective),
    fun z hz ↦ ?_⟩, r, hrmono, hr, hcover⟩
  obtain ⟨i, rfl⟩ := hcover z hz
  exact ⟨(hx.monotone (Fin.zero_le i.castSucc)).trans_lt (hr i).1,
    (hr i).2.1.trans_le (hx.monotone (Fin.le_last i.succ))⟩

/-- A finite grid with strict sign changes accounts for every root of a
nonzero polynomial of degree at most the number of gaps. In particular all
its roots are simple and lie strictly between the outer grid points. -/
theorem splits_nodup_roots_of_strict_sign_changes {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    p.natDegree = n ∧ p.Splits ∧ p.roots.Nodup ∧
      ∀ z ∈ p.roots, x 0 < z ∧ z < x (Fin.last n) := by
  exact (splits_nodup_ordered_roots_of_strict_sign_changes hp hdegree x hx hsign).1

/-- A strict sign grid exhausting the degree has exactly one root in each open gap, and every
root lies in some gap. -/
theorem splits_nodup_unique_roots_of_strict_sign_changes {p : ℝ[X]} {n : ℕ}
    (hp : p ≠ 0) (hdegree : p.natDegree ≤ n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    (p.natDegree = n ∧ p.Splits ∧ p.roots.Nodup ∧
      ∀ z ∈ p.roots, x 0 < z ∧ z < x (Fin.last n)) ∧
      (∀ z, p.IsRoot z → ∃ i : Fin n, z ∈ Ioo (x i.castSucc) (x i.succ)) ∧
      ∀ i : Fin n, ∃! z, z ∈ Ioo (x i.castSucc) (x i.succ) ∧ p.IsRoot z := by
  obtain ⟨hres, r, -, hr, hcover⟩ :=
    splits_nodup_ordered_roots_of_strict_sign_changes hp hdegree x hx hsign
  have hgap (z : ℝ) (hz : p.IsRoot z) : ∃ i, z = r i := hcover z ((mem_roots hp).2 hz)
  refine ⟨hres, fun z hz ↦ ?_, fun j ↦ ⟨r j, ⟨⟨(hr j).1, (hr j).2.1⟩, (hr j).2.2⟩, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := hgap z hz
    exact ⟨i, (hr i).1, (hr i).2.1⟩
  · rintro z ⟨hz, hzroot⟩
    obtain ⟨i, rfl⟩ := hgap z hzroot
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd ((hr i).2.1.trans_le (hx.monotone (Fin.succ_le_castSucc_iff.2 h)))
        hz.1.not_gt
    · rfl
    · exact absurd ((hx.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt (hr i).1)
        hz.2.not_gt

/-- A finite set of roots of a nonzero polynomial whose size reaches the degree is the set
of all roots; in particular the polynomial splits and its roots are simple. -/
theorem splits_nodup_of_natDegree_le_card {p : ℝ[X]} (hp : p ≠ 0)
    (s : Finset ℝ) (hs : ∀ x ∈ s, p.IsRoot x) (hdegree : p.natDegree ≤ s.card) :
    p.Splits ∧ p.roots.Nodup ∧ p.roots.toFinset = s := by
  have h := roots_eq_of_natDegree_le_card_of_ne_zero hs hdegree hp
  exact ⟨splits_iff_card_roots.mpr (le_antisymm (card_roots' p) (by rwa [h, Finset.card_val])),
    h ▸ s.nodup, by rw [h, Finset.val_toFinset]⟩

/-- Strict sign changes on an increasing grid give a set of `n` roots strictly between the
outer grid points. No degree bound is needed. -/
theorem exists_finset_roots_of_strict_sign_changes {p : ℝ[X]} {n : ℕ}
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0) :
    ∃ s : Finset ℝ, s.card = n ∧ ∀ z ∈ s, p.IsRoot z ∧ x 0 < z ∧ z < x (Fin.last n) := by
  obtain ⟨r, hrmono, hr⟩ := exists_ordered_roots_of_strict_sign_changes x hx hsign
  refine ⟨univ.image r, by simp [card_image_of_injective _ hrmono.injective],
    forall_mem_image.2 fun i _ ↦ ⟨(hr i).2.2, ?_, ?_⟩⟩
  · exact (hx.monotone (Fin.zero_le i.castSucc)).trans_lt (hr i).1
  · exact (hr i).2.1.trans_le (hx.monotone (Fin.le_last i.succ))

/-- `ℕ`-indexed form of `exists_finset_roots_of_strict_sign_changes`. -/
theorem exists_finset_roots_of_strict_sign_changes_nat {p : ℝ[X]} {n : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i < n, x i < x (i + 1))
    (hsign : ∀ i < n, p.eval (x i) * p.eval (x (i + 1)) < 0) :
    ∃ s : Finset ℝ, s.card = n ∧ ∀ z ∈ s, p.IsRoot z ∧ x 0 < z ∧ z < x n := by
  simpa using exists_finset_roots_of_strict_sign_changes (p := p) (fun i : Fin (n + 1) ↦ x i)
    (Fin.strictMono_iff_lt_succ.2 fun i ↦ hx i i.2) fun i ↦ hsign i i.2

/-- A strict sign grid together with one more sign change at a point `a` to its left
exhausts a degree bound exceeding the number of gaps by one. -/
theorem splits_nodup_roots_of_strict_sign_changes_cons {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree ≤ n + 1) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    {a : ℝ} (ha : a < x 0) (ha_sign : p.eval a * p.eval (x 0) < 0) :
    p.natDegree = n + 1 ∧ p.Splits ∧ p.roots.Nodup ∧
      ∀ z ∈ p.roots, a < z ∧ z < x (Fin.last n) := by
  have hp : p ≠ 0 := fun hp ↦ by simp [hp] at ha_sign
  simpa using splits_nodup_roots_of_strict_sign_changes hp hdegree (Fin.cons a x)
    (Fin.strictMono_cons.mpr ⟨fun j ↦ ha.trans_le (hx.monotone (Fin.zero_le j)), hx⟩)
    (Fin.forall_fin_succ.2 ⟨by simpa using ha_sign, fun j ↦ by simpa using hsign j⟩)

/-- A strict sign grid together with one more sign change at a point `b` to its right
exhausts a degree bound exceeding the number of gaps by one. -/
theorem splits_nodup_roots_of_strict_sign_changes_snoc {p : ℝ[X]} {n : ℕ}
    (hdegree : p.natDegree ≤ n + 1) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hsign : ∀ i : Fin n, p.eval (x i.castSucc) * p.eval (x i.succ) < 0)
    {b : ℝ} (hb : x (Fin.last n) < b) (hb_sign : p.eval (x (Fin.last n)) * p.eval b < 0) :
    p.natDegree = n + 1 ∧ p.Splits ∧ p.roots.Nodup ∧
      ∀ z ∈ p.roots, x 0 < z ∧ z < b := by
  have hp : p ≠ 0 := fun hp ↦ by simp [hp] at hb_sign
  have h := splits_nodup_roots_of_strict_sign_changes hp hdegree _
    (Fin.strictMono_snoc.2 ⟨hx, fun i ↦ (hx.monotone (Fin.le_last i)).trans_lt hb⟩)
    (Fin.lastCases (by simpa using hb_sign) fun j ↦ by
      simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hsign j)
  refine ⟨h.1, h.2.1, h.2.2.1, fun z hz ↦ ?_⟩
  have hz' := h.2.2.2 z hz
  rwa [← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.snoc_last] at hz'

end Polynomial
