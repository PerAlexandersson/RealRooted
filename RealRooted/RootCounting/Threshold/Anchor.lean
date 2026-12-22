module

import RealRooted.RootCounting.Finite
public import RealRooted.RootCounting.Threshold.Basic

/-!
# Anchoring thresholded root counts

Independent roots below a threshold bound its count; combined with the parity
chain this turns a lower bound into an exact index count.
-/

public section

namespace RealRooted.RootCounting

open Polynomial

/-- Roots above a threshold and distinct roots at or below it fit within the degree. -/
theorem card_add_le {K : Type*} [Field K] [LinearOrder K] {p : K[X]} (hp : p ≠ 0)
    (hcard : Multiset.card p.roots = p.natDegree)
    {s : K} {S : Finset K} (hS : ∀ x ∈ S, p.IsRoot x)
    (hdisj : ∀ x ∈ S, ¬ (-s < x)) :
    Multiset.card (rootsAbove p s) + S.card ≤ p.natDegree := by
  classical
  have hd : Disjoint (rootsAbove p s) S.val := by
    simp only [Multiset.disjoint_left, rootsAbove, Multiset.mem_filter, Finset.mem_val]
    exact fun hx hxS => hdisj _ hxS hx.2
  have hle : rootsAbove p s + S.val ≤ p.roots := by
    rw [Multiset.add_eq_union_iff_disjoint.2 hd]
    exact Multiset.union_le (Multiset.filter_le _ _)
      ((Multiset.le_iff_subset S.nodup).2 fun x hx => (mem_roots hp).2 (hS x hx))
  simpa [hcard] using Multiset.card_le_card hle

/-- A parity chain and a final cardinality bound determine every preceding count. -/
theorem count_eq_index {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p : K[X]} (s : ℕ → K) (hmono : ∀ i, s i ≤ s (i + 1))
    (hpar : ∀ i, (-1 : K) ^ (Multiset.card (rootsAbove p (s i))) = (-1 : K) ^ i)
    {J : ℕ} (hJ : Multiset.card (rootsAbove p (s J)) ≤ J) (j : ℕ) (hj : j ≤ J) :
    Multiset.card (rootsAbove p (s j)) = j := by
  refine index_eq (N := fun i => Multiset.card (rootsAbove p (s i)))
    (fun i => ?_) (fun i _ => card_ge_index s hmono hpar i) hJ j hj
  have hne : (-1 : K) ^ (Multiset.card (rootsAbove p (s i)))
      ≠ (-1 : K) ^ (Multiset.card (rootsAbove p (s (i + 1)))) := by
    rw [hpar i, hpar (i + 1)]
    exact neg_one_pow_ne_succ i
  exact card_lt_of_parity_ne (hmono i) hne

end RealRooted.RootCounting
