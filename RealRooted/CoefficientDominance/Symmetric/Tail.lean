module

public import RealRooted.CoefficientDominance.Symmetric.Finite
import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Tail contributions to elementary symmetric functions
-/

public section

namespace RealRooted.CoefficientDominance.Symmetric

open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The leading product times the remaining tail sum is one positive part of
the next elementary symmetric function. -/
theorem topProd_mul_tail_le {x : ℕ → K} (hpos : ∀ i, 0 < x i) {n j : ℕ} :
    topProd x (j + 1) * (∑ l ∈ Ico (j + 1) n, x l) ≤ esym x n (j + 2) := by
  classical
  have hn : ∀ l ∈ Ico (j + 1) n, l ∉ range (j + 1) := fun l hl ↦ by
    simp only [mem_Ico, mem_range] at hl ⊢
    lia
  calc
    topProd x (j + 1) * (∑ l ∈ Ico (j + 1) n, x l)
        = ∑ l ∈ Ico (j + 1) n, ∏ i ∈ insert l (range (j + 1)), x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl ↦ by rw [prod_insert (hn l hl), topProd]; ring
    _ = ∑ S ∈ (Ico (j + 1) n).image (fun l => insert l (range (j + 1))),
          ∏ i ∈ S, x i := by
      rw [Finset.sum_image]
      intro a ha b hb h
      exact (insert_inj (hn a ha)).1 h
    _ ≤ esym x n (j + 2) := by
      rw [esym_eq_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_)
        (fun S _ _ => prod_nonneg (fun i _ => (hpos i).le))
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hS
      rw [mem_powersetCard]
      have := mem_Ico.1 hl
      refine ⟨insert_subset (mem_range.2 this.2) (range_subset_range.2 (by lia)), ?_⟩
      rw [card_insert_of_notMem (hn l hl), card_range]

end RealRooted.CoefficientDominance.Symmetric
