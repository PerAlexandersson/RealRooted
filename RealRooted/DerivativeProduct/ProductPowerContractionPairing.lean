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
  have hgr (r : ℝ) : g - C r ≠ 0 := fun h => hg (by simpa using congrArg natDegree h)
  have hstep (r : ℝ) (p : ℝ[X]) : T ((X - C r) * p) = betaProduct β (g - C r) (T p) :=
    derivProductPowMap_X_sub_C_mul (betaCoeff_zero β) r p
  have hm : ∀ m : Multiset ℝ, (∀ r ∈ m, r ∈ J) →
      ∃ (fs : List ℝ[X]) (q : ℝ[X]),
        (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
        (∀ f ∈ fs, f.natDegree ≤ 2 * g.natDegree) ∧
        IsRealRootedIn J q ∧ q.Monic ∧ q.natDegree ≤ k ∧
        T (m.map fun r => X - C r).prod = betaProduct β (betaProductList β fs) (T q) := by
    refine fun m => Multiset.strongInductionOn m fun m ih hm => ?_
    by_cases hsmall : m.card ≤ k
    · exact ⟨[], _, by simp, by simp, IsRealRootedIn.multiset_prod_X_sub_C hm,
        monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r,
        by rwa [natDegree_multiset_prod_X_sub_C_eq_card], (betaProduct_one_left β _).symm⟩
    obtain ⟨c, hc⟩ : ∃ c, 1 < (m.map color).count c := by
      by_contra! h
      have hc := Finset.card_le_univ (m.map color).toFinset
      rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 h),
        Multiset.card_map, Fintype.card_fin] at hc
      exact hsmall hc
    obtain ⟨r, hr, hrc⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (by lia) :
      c ∈ m.map color)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hr
    simp only [Multiset.map_cons, Multiset.count_cons, hrc, ite_true] at hc
    obtain ⟨s, hs, hsc⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (by lia) :
      c ∈ t.map color)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hs
    obtain ⟨fs, q, hf, hD, hq, hqm, hqk, he⟩ := ih t
      ((Multiset.lt_cons_self t s).trans (Multiset.lt_cons_self _ r))
      (fun x hx => hm x (by simp [hx]))
    refine ⟨betaProduct β (g - C r) (g - C s) :: fs, q,
      List.forall_mem_cons.2 ⟨hpair r (hm r (by simp)) s (hm s (by simp)) (hrc.trans hsc.symm),
        hf⟩, List.forall_mem_cons.2 ⟨?_, hD⟩, hq, hqm, hqk, ?_⟩
    · rw [natDegree_betaProduct hβ (hgr r) (hgr s), natDegree_sub_C, natDegree_sub_C]
      lia
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, hstep,
      hstep, he, ← betaProduct_assoc hβ, ← betaProduct_assoc hβ]
    rfl
  obtain ⟨fs, q, hf, hD, hq, hqm, hqk, he⟩ := hm p.roots fun r hr => hp.mem_of_mem_roots hr
  refine ⟨C p.leadingCoeff :: fs, q, List.forall_mem_cons.2
    ⟨IsRealRootedIn.C (leadingCoeff_ne_zero.mpr hp.ne_zero), hf⟩,
    List.forall_mem_cons.2 ⟨by simp, hD⟩, hq, hqm, hqk, ?_⟩
  conv_lhs => rw [hp.splits.eq_prod_roots, linearMap_C_mul]
  change C p.leadingCoeff * T _ = _
  rw [he]
  simp only [betaProductList, betaProduct_C_left, betaProduct_C_mul_left]
  rfl

end RealRooted
