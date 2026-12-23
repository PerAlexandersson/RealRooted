module

public import RealRooted.RootAmplitude.Finite
public import RealRooted.SortedRoots

/-!
# Amplitude bridges for sorted root magnitudes

This file adds only the polynomial-amplitude consequences missing from the
canonical `SortedRoots.rootMags` and `SortedRoots.rootSeq` API.
-/

public section

open Polynomial

namespace RealRooted.RootAmplitude

noncomputable section

/-- Strict increase of the canonical sorted magnitude sequence implies that
all polynomial roots are simple. -/
theorem roots_nodup_of_rootSeq_lt {p : ℝ[X]}
    (hstrict : ∀ i j, i < j → j < (SortedRoots.rootMags p).length →
      SortedRoots.rootSeq p i < SortedRoots.rootSeq p j) :
    p.roots.Nodup := by
  have hpair : (SortedRoots.rootMags p).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [← SortedRoots.rootSeq_eq_getElem p hi,
      ← SortedRoots.rootSeq_eq_getElem p hj] using hstrict i j hij hj
  have hlist : (SortedRoots.rootMags p).Nodup :=
    hpair.imp fun hab => ne_of_lt hab
  have hcoe : ((SortedRoots.rootMags p : List ℝ) : Multiset ℝ)
      = p.roots.map (fun r => -r) := by
    rw [SortedRoots.rootMags, Multiset.sort_eq]
  have hmap : (p.roots.map (fun r : ℝ => -r)).Nodup := by rwa [← hcoe, Multiset.coe_nodup]
  exact (Multiset.nodup_map_iff_of_injective neg_injective).mp hmap

/-- The canonical finite amplitude is the corresponding product over all
other polynomial roots. -/
theorem amplitude_rootSeq_eq_prod_roots {p : ℝ[X]} (hnd : p.roots.Nodup)
    {k : ℕ} (hk : k < (SortedRoots.rootMags p).length) :
    amplitude (SortedRoots.rootSeq p) (SortedRoots.rootMags p).length k
      = ∏ r ∈ p.roots.toFinset.erase (-SortedRoots.rootSeq p k),
          |1 - (-SortedRoots.rootSeq p k) / r| := by
  classical
  unfold amplitude
  refine Finset.prod_bij (fun j _ => -SortedRoots.rootSeq p j) (fun j hj => ?_)
    (fun a ha b hb hab => ?_) (fun r hr => ?_) fun j _ => by rw [neg_div_neg_eq]
  · rw [Finset.mem_erase, Finset.mem_range] at hj
    exact Finset.mem_erase.mpr ⟨fun h => hj.1 (SortedRoots.rootSeq_injOn p hnd hj.2 hk
      (neg_inj.mp h)), Multiset.mem_toFinset.mpr (SortedRoots.rootSeq_mem p hj.2)⟩
  · exact SortedRoots.rootSeq_injOn p hnd (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
      (Finset.mem_range.mp (Finset.mem_of_mem_erase hb)) (neg_inj.mp hab)
  · rw [Finset.mem_erase, Multiset.mem_toFinset] at hr
    obtain ⟨j, hj, hvalue⟩ := List.getElem_of_mem
      ((SortedRoots.mem_rootMags p).mpr (by simpa using hr.2) : -r ∈ SortedRoots.rootMags p)
    have hrj : -SortedRoots.rootSeq p j = r := by
      rw [SortedRoots.rootSeq_eq_getElem p hj, hvalue, neg_neg]
    exact ⟨j, Finset.mem_erase.mpr ⟨fun hjk => hr.1 (hjk ▸ hrj.symm), Finset.mem_range.mpr hj⟩,
      hrj⟩

end

end RealRooted.RootAmplitude
