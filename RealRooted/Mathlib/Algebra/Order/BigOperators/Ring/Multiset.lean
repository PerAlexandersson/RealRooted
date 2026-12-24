/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered multiset product inequalities

Additional upstream-shaped inequalities for products of terms in the unit
interval.
-/

public section

namespace Multiset

/-- The sign of a product records the parity of factors larger than a cut. -/
theorem prod_sub_sign
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : Multiset K} {x : K} (h : ∀ ξ ∈ m, ξ ≠ x) :
    0 < (-1 : K) ^ (m.filter (fun ξ => x < ξ)).card *
      (m.map (fun ξ => x - ξ)).prod := by
  classical
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
      have hane : a ≠ x := h a (Multiset.mem_cons_self a t)
      have hIH := ih fun ξ hξ => h ξ (Multiset.mem_cons_of_mem hξ)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
      rcases lt_or_gt_of_ne hane with hlt | hgt
      · simp only [hlt.not_gt, ite_false, zero_add]
        nlinarith [sub_pos.2 hlt]
      · simp only [hgt, ite_true, Multiset.card_add, Multiset.card_singleton, pow_add, pow_one]
        nlinarith [sub_neg.2 hgt]

/-- For a multiset of values in `[0, 1]`, the product of their complements is
at least one minus their sum. -/
theorem one_sub_sum_le_prod_one_sub {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R]
    (s : Multiset R) (hnonnegative : ∀ x ∈ s, 0 ≤ x)
    (hle_one : ∀ x ∈ s, x ≤ 1) :
    1 - s.sum ≤ (s.map (fun x => 1 - x)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
      have ha0 : 0 ≤ a := hnonnegative a (Multiset.mem_cons_self a s)
      have ha1 : a ≤ 1 := hle_one a (Multiset.mem_cons_self a s)
      have hs0 : ∀ x ∈ s, 0 ≤ x :=
        fun x hx => hnonnegative x (Multiset.mem_cons_of_mem hx)
      have hs1 : ∀ x ∈ s, x ≤ 1 :=
        fun x hx => hle_one x (Multiset.mem_cons_of_mem hx)
      have hsum : 0 ≤ s.sum := Multiset.sum_nonneg hs0
      have hstep := ih hs0 hs1
      rw [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
      nlinarith

/-- Elementary symmetric functions of a nonnegative real multiset are nonnegative. -/
theorem esymm_nonneg_of_forall_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (n : ℕ) :
    0 ≤ s.esymm n := by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro y hy
  rw [Multiset.mem_map] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  rw [Multiset.mem_powersetCard] at ht
  exact Multiset.prod_nonneg (fun x hx => hs x (Multiset.mem_of_le ht.1 hx))

end Multiset
