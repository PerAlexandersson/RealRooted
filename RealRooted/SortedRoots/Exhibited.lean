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
  have hinj : Set.InjOn (fun i => -(x i)) (Finset.range n) := fun i hi j hj hij =>
    (StrictMonoOn.injOn (s := Set.Iio n) (fun i _ j hj hij => hmono i j hij hj)
      (by simpa using hi) (by simpa using hj)) (neg_inj.1 hij)
  have h1 : n ≤ p.roots.toFinset.card := by
    rw [← Finset.card_range n, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroot i (Finset.mem_range.1 hi)))
  have h2 := Multiset.toFinset_card_le p.roots
  have h3 := Polynomial.card_roots' p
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
