module

public import RealRooted.Basic
import RealRooted.RootCounting.Finite
public import RealRooted.SortedRoots

/-!
# Exhibited sorted roots

Generic bridges from an explicitly indexed increasing root family to the
sorted negative-root-magnitude sequence.
-/

public section

namespace RealRooted.SortedRoots

open Polynomial

noncomputable section

/-- An increasing exhibited family of `n` roots saturates the root-cardinality
bound. -/
theorem card_roots_eq_natDegree_of_exhibited {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree = n) (hp : p ≠ 0) {x : ℕ → ℝ}
    (hmono : ∀ i j : ℕ, i < j → j < n → x i < x j)
    (hroot : ∀ i, i < n → p.IsRoot (-(x i))) :
    Multiset.card p.roots = p.natDegree := by
  classical
  set S : Finset ℝ := (Finset.range n).image fun i => -(x i) with hS
  have hinj : Set.InjOn (fun i => -(x i)) (Finset.range n) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [neg_inj] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (ne_of_lt (hmono i j h hj))
    · exact absurd hij.symm (ne_of_lt (hmono j i h hi))
  have hcard : S.card = n := by rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : S ⊆ p.roots.toFinset := by
    intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    rw [Finset.mem_range] at hi
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot i hi))
  have h1 : n ≤ p.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have h2 : p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card p.roots ≤ p.natDegree := Polynomial.card_roots' p
  lia

/-- The sorted negative-root magnitudes agree with an explicitly exhibited
strictly increasing family of all roots. -/
theorem splits_and_rootSeq_eq_of_exhibited {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree = n) (hp : p ≠ 0) {x : ℕ → ℝ}
    (hmono : ∀ i j : ℕ, i < j → j < n → x i < x j)
    (hroot : ∀ i, i < n → p.IsRoot (-(x i))) :
    p.Splits ∧ ∀ i, i < n → rootSeq p i = x i := by
  classical
  have hcard := card_roots_eq_natDegree_of_exhibited hdeg hp hmono hroot
  refine ⟨Polynomial.splits_iff_card_roots.mpr (by lia), ?_⟩
  have hlen : (rootMags p).length = n := by rw [rootMags_length, hcard, hdeg]
  have hxmono : StrictMono fun i : Fin n => x (i : ℕ) := fun i j hij => hmono i j hij j.isLt
  have hinj : Function.Injective fun i : Fin n => -(x (i : ℕ)) :=
    neg_injective.comp hxmono.injective
  have hnd : p.roots.Nodup := RootCounting.roots_nodup_of_card_roots hcard
    (s := Finset.univ.image fun i : Fin n => -(x (i : ℕ)))
    (fun y hy => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact hroot i i.isLt) hp
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hdeg])
  set T : Finset ℝ := (rootMags p).toFinset with hT
  have hTcard : T.card = n := by rw [hT, List.toFinset_card_of_nodup (rootMags_nodup p hnd), hlen]
  have hxmem : ∀ i : Fin n, x (i : ℕ) ∈ T := fun i => by
    rw [hT, List.mem_toFinset, rootMags, Multiset.mem_sort, Multiset.mem_map]
    exact ⟨-(x (i : ℕ)), (mem_roots hp).mpr (hroot i i.isLt), by ring⟩
  have hrmem : ∀ i : Fin n, rootSeq p (i : ℕ) ∈ T := fun i => by
    rw [hT, List.mem_toFinset, rootSeq_eq_getElem p (by rw [hlen]; exact i.isLt)]
    exact List.getElem_mem _
  have hrmono : StrictMono fun i : Fin n => rootSeq p (i : ℕ) := fun i j hij =>
    rootSeq_lt p hnd hij (by rw [hlen]; exact j.isLt)
  intro i hi
  simpa using congrFun ((Finset.orderEmbOfFin_unique (s := T) hTcard hrmem hrmono).trans
    (Finset.orderEmbOfFin_unique (s := T) hTcard hxmem hxmono).symm) ⟨i, hi⟩

end
end RealRooted.SortedRoots
