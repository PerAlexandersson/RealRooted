module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Admissible factors and a bounded-degree residual

Pairing source-root occurrences in finitely many classes leaves at most one occurrence
per class. The product-power image is consequently an admissible product of pair images
and a residual image whose source degree is bounded by the number of classes. Repeated
roots and nonmonic sources are retained.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, pairing within the source groups of issue #2372.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Pairing within `k` source classes produces admissible factors of degree at most `2d`
and the image of a monic source residual of degree at most `k`. -/
theorem exists_betaProductList_residual_of_finite_partition {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} {k : ℕ} (color : ℝ → Fin k)
    (hpair : ∀ r ∈ J, ∀ s ∈ J, color r = color s →
      IsRealRootedIn (Icc (-1 : ℝ) 0) (betaProduct β (g - C r) (g - C s)))
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    ∃ (fs : List ℝ[X]) (q : ℝ[X]),
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ f ∈ fs, f.natDegree ≤ 2 * g.natDegree) ∧
      IsRealRootedIn J q ∧ q.Monic ∧ q.natDegree ≤ k ∧
      derivProductPowMap (X * (X + 1)) (betaCoeff β) g p =
        betaProduct β (betaProductList β fs)
          (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q) := by
  classical
  let T := derivProductPowMap (X * (X + 1)) (betaCoeff β) g
  have hgr (r : ℝ) : g - C r ≠ 0 := by
    intro h
    have hd := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at hd
    exact hg hd
  have hm : ∀ m : Multiset ℝ, (∀ r ∈ m, r ∈ J) →
      ∃ (fs : List ℝ[X]) (q : ℝ[X]),
        (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
        (∀ f ∈ fs, f.natDegree ≤ 2 * g.natDegree) ∧
        IsRealRootedIn J q ∧ q.Monic ∧ q.natDegree ≤ k ∧
        T (m.map fun r => X - C r).prod = betaProduct β (betaProductList β fs) (T q) := by
    intro m
    induction m using Multiset.strongInductionOn with
    | ih m ih =>
      intro hm
      by_cases hsmall : m.card ≤ k
      · refine ⟨[], (m.map fun r => X - C r).prod, by simp, by simp,
          IsRealRootedIn.multiset_prod_X_sub_C hm,
          monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C r), ?_, ?_⟩
        · simpa only [natDegree_multiset_prod_X_sub_C_eq_card] using hsmall
        · exact (betaProduct_one_left β _).symm
      · have hnot : ¬ (m.map color).Nodup := by
          intro hnodup
          have hc := Finset.card_le_univ (s := (m.map color).toFinset)
          rw [Multiset.toFinset_card_of_nodup hnodup, Multiset.card_map,
            Fintype.card_fin] at hc
          exact hsmall hc
        obtain ⟨c, hc⟩ : ∃ c, 1 < (m.map color).count c := by
          simpa only [Multiset.nodup_iff_count_le_one, not_forall, not_le] using hnot
        have hcm : c ∈ m.map color := Multiset.count_pos.mp (by lia)
        obtain ⟨r, hr, hrc⟩ := Multiset.mem_map.mp hcm
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hr
        have hct : c ∈ t.map color := by
          apply Multiset.count_pos.mp
          simp only [Multiset.map_cons, Multiset.count_cons, hrc, ite_true] at hc
          lia
        obtain ⟨s, hs, hsc⟩ := Multiset.mem_map.mp hct
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hs
        have hrJ : r ∈ J := hm r (by simp)
        have hsJ : s ∈ J := hm s (by simp)
        obtain ⟨fs, q, hf, hD, hq, hqm, hqk, he⟩ := ih t
          ((Multiset.lt_cons_self t s).trans (Multiset.lt_cons_self _ r))
          (fun x hx => hm x (by simp [hx]))
        let b := betaProduct β (g - C r) (g - C s)
        have hb := hpair r hrJ s hsJ (hrc.trans hsc.symm)
        have hbd : b.natDegree = 2 * g.natDegree := by
          rw [natDegree_betaProduct hβ (hgr r) (hgr s), natDegree_sub_C, natDegree_sub_C]
          ring
        refine ⟨b :: fs, q, ?_, ?_, hq, hqm, hqk, ?_⟩
        · intro f hfmem
          rcases List.mem_cons.mp hfmem with rfl | hfmem
          · exact hb
          · exact hf f hfmem
        · intro f hfmem
          rcases List.mem_cons.mp hfmem with rfl | hfmem
          · exact hbd.le
          · exact hD f hfmem
        · simp only [Multiset.map_cons, Multiset.prod_cons]
          rw [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
            derivProductPowMap_X_sub_C_mul (betaCoeff_zero β)]
          change betaProduct β (g - C r) (betaProduct β (g - C s) (T _)) = _
          rw [he, ← betaProduct_assoc hβ, ← betaProduct_assoc hβ]
          rfl
  obtain ⟨fs, q, hf, hD, hq, hqm, hqk, he⟩ := hm p.roots
    (fun r hr => hp.mem_of_mem_roots hr)
  refine ⟨C p.leadingCoeff :: fs, q, ?_, ?_, hq, hqm, hqk, ?_⟩
  · intro f hfmem
    rcases List.mem_cons.mp hfmem with rfl | hfmem
    · exact IsRealRootedIn.C (leadingCoeff_ne_zero.mpr hp.ne_zero)
    · exact hf f hfmem
  · intro f hfmem
    rcases List.mem_cons.mp hfmem with rfl | hfmem
    · simp only [natDegree_C]; exact Nat.zero_le _
    · exact hD f hfmem
  · conv_lhs => rw [hp.splits.eq_prod_roots]
    rw [linearMap_C_mul]
    change C p.leadingCoeff * T _ = _
    rw [he]
    simp only [betaProductList, betaProduct_C_left, betaProduct_C_mul_left]
    rfl

end RealRooted
