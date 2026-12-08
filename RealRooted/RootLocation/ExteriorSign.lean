module

public import RealRooted.RootLocation.Basic
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.CommonInterleaver.RootCountCombinatorics
import Mathlib.Tactic

/-!
# Exterior-root counts and endpoint signs

If at most one root lies beyond an endpoint, a nonzero endpoint evaluation determines its
presence. On the lower side the polynomial must have even degree. Zero endpoint evaluations
need a separate boundary argument; see `RealRooted.RootLocation.EvenBoundary`.
-/

public section

open Polynomial Set

namespace RealRooted

/-- At most one root above a non-root threshold is present exactly when evaluation there
is negative, for a positive-leading splitting polynomial. -/
theorem card_roots_filter_gt_eq_ite_of_le_one {p : ℝ[X]} (hs : p.Splits)
    (hlc : HasPosLeadingCoeff p) {e : ℝ} (he : p.eval e ≠ 0)
    (hc : (p.roots.filter (e < ·)).card ≤ 1) :
    (p.roots.filter (e < ·)).card = if p.eval e < 0 then 1 else 0 := by
  have hodd := hs.eval_neg_iff_odd_card_roots_gt hlc he
  by_cases hneg : p.eval e < 0
  · obtain ⟨k, hk⟩ := hodd.mp hneg
    rw [ite_eq_left hneg]
    lia
  · rw [ite_eq_right hneg]
    have hnot : ¬ Odd (p.roots.filter (e < ·)).card := fun h ↦ hneg (hodd.mpr h)
    by_contra hne
    have hone : (p.roots.filter (e < ·)).card = 1 := by lia
    exact hnot (hone ▸ odd_one)

/-- For an even-degree positive-leading splitting polynomial, at most one root below a
non-root threshold is present exactly when evaluation there is negative. -/
theorem card_roots_filter_lt_eq_ite_of_le_one {p : ℝ[X]} (hs : p.Splits)
    (hlc : HasPosLeadingCoeff p) (hn : Even p.natDegree) {e : ℝ} (he : p.eval e ≠ 0)
    (hc : (p.roots.filter (· < e)).card ≤ 1) :
    (p.roots.filter (· < e)).card = if p.eval e < 0 then 1 else 0 := by
  have heq : p.roots.filter (· ≤ e) = p.roots.filter (· < e) := by
    apply Multiset.filter_congr
    intro r hr
    have hre : r ≠ e := fun h ↦ he (h ▸ (mem_roots (leadingCoeff_ne_zero.mp hlc.ne')).mp hr)
    exact ⟨fun h ↦ lt_of_le_of_ne h hre, fun h ↦ h.le⟩
  have hsum := card_roots_filter_gt_add_le_of_splits hs e
  rw [heq] at hsum
  have hodd : Odd (p.roots.filter (e < ·)).card ↔ Odd (p.roots.filter (· < e)).card := by
    obtain ⟨k, hk⟩ := hn
    constructor <;> rintro ⟨j, hj⟩ <;> refine ⟨k - j - 1, ?_⟩ <;> lia
  have hsign := (hs.eval_neg_iff_odd_card_roots_gt hlc he).trans hodd
  by_cases hneg : p.eval e < 0
  · obtain ⟨k, hk⟩ := hsign.mp hneg
    rw [ite_eq_left hneg]
    lia
  · rw [ite_eq_right hneg]
    have hnot : ¬ Odd (p.roots.filter (· < e)).card := fun h ↦ hneg (hsign.mpr h)
    by_contra hne
    have hone : (p.roots.filter (· < e)).card = 1 := by lia
    exact hnot (hone ▸ odd_one)

/-- A nonzero splitting polynomial lies to the left of `e` exactly when its upper exterior
count vanishes. -/
theorem isRealRootedIn_Iic_iff_card_gt_eq_zero {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (e : ℝ) : IsRealRootedIn (Iic e) p ↔ (p.roots.filter (e < ·)).card = 0 := by
  rw [Multiset.card_eq_zero]
  constructor
  · intro h
    exact Multiset.filter_eq_nil.mpr fun r hr ↦ not_lt.mpr (h.mem_of_mem_roots hr)
  · intro h
    refine ⟨hp, hs, fun r hr ↦ ?_⟩
    exact le_of_not_gt fun hgt ↦ by
      have hm : r ∈ p.roots.filter (e < ·) := Multiset.mem_filter.mpr ⟨hr, hgt⟩
      rw [h] at hm
      exact Multiset.notMem_zero r hm

/-- A nonzero splitting polynomial lies to the right of `e` exactly when its lower exterior
count vanishes. -/
theorem isRealRootedIn_Ici_iff_card_lt_eq_zero {p : ℝ[X]} (hp : p ≠ 0) (hs : p.Splits)
    (e : ℝ) : IsRealRootedIn (Ici e) p ↔ (p.roots.filter (· < e)).card = 0 := by
  rw [Multiset.card_eq_zero]
  constructor
  · intro h
    exact Multiset.filter_eq_nil.mpr fun r hr ↦ not_lt.mpr (h.mem_of_mem_roots hr)
  · intro h
    refine ⟨hp, hs, fun r hr ↦ ?_⟩
    exact le_of_not_gt fun hlt ↦ by
      have hm : r ∈ p.roots.filter (· < e) := Multiset.mem_filter.mpr ⟨hr, hlt⟩
      rw [h] at hm
      exact Multiset.notMem_zero r hm

end RealRooted
