module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerPairLocation
import RealRooted.DerivativeProduct.ProductPowerSourceCuts
import RealRooted.DerivativeProduct.ProductPowerIntervals
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.RootLocation.ExteriorSign
import Mathlib.Tactic

import Mathlib.Algebra.Polynomial.Roots
/-!
# Degree-two criteria for admissible rays and the empty admissible set

One endpoint level creates at most two source classes. Equal source roots and source roots
at the endpoint level are allowed by the exact pair-location theorem. An empty admissible
set makes every nonempty source fail the self-product test.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372).
-/

public section

open Polynomial Set

namespace RealRooted

private theorem level_ne_zero {g : ℝ[X]} (hg : g.natDegree ≠ 0) (r : ℝ) :
    g - C r ≠ 0 := by
  intro h
  apply hg
  simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h

/-- The universal degree-two criterion for a right-bounded admissible ray. -/
theorem derivProductPowMap_realRooted_iff_Iic
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hW : {x | w.eval x ≤ 0} = Iic v) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  have hpair : ∀ {r s : ℝ}, r ∈ J → s ∈ J →
      (assocProduct a w (g - C r) (g - C s)).Splits := fun hr hs ↦
    splits_assocProduct_levels_of_degree_two (fun q hq hqd ↦ (h q hq hqd).splits) hr hs
  refine isRealRootedIn_derivProductPowMap_of_source_cuts {g.eval v} ha hw hA ?_
    (by simpa only [Finset.card_singleton, Nat.reduceAdd, max_self] using h) hp
  intro r hr s hs hcuts
  rw [hW]
  apply (isRealRootedIn_Iic_iff_card_gt_eq_zero
    (derivProduct_ne_zero hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
      (level_ne_zero hg r) (level_ne_zero hg s)) (hpair hr hs) v).mpr
  change ((assocProduct a w (g - C r) (g - C s)).roots.filter (v < ·)).card = 0
  rw [card_roots_assocProduct_levels_gt ha hw hA hg hJ
    (fun r hr s hs ↦ hpair hr hs) hr hs (eval_eq_zero_of_nonpos_set_Iic hW)
    (fun x hx ↦ by change x ∈ Iic v; rw [← hW]; exact hx),
    ite_eq_right (hcuts _ (Finset.mem_singleton_self _))]

/-- The universal degree-two criterion for a left-bounded admissible ray. -/
theorem derivProductPowMap_realRooted_iff_Ici
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hW : {x | w.eval x ≤ 0} = Ici u) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  have hpair : ∀ {r s : ℝ}, r ∈ J → s ∈ J →
      (assocProduct a w (g - C r) (g - C s)).Splits := fun hr hs ↦
    splits_assocProduct_levels_of_degree_two (fun q hq hqd ↦ (h q hq hqd).splits) hr hs
  refine isRealRootedIn_derivProductPowMap_of_source_cuts {g.eval u} ha hw hA ?_
    (by simpa only [Finset.card_singleton, Nat.reduceAdd, max_self] using h) hp
  intro r hr s hs hcuts
  rw [hW]
  apply (isRealRootedIn_Ici_iff_card_lt_eq_zero
    (derivProduct_ne_zero hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
      (level_ne_zero hg r) (level_ne_zero hg s)) (hpair hr hs) u).mpr
  change ((assocProduct a w (g - C r) (g - C s)).roots.filter (· < u)).card = 0
  rw [card_roots_assocProduct_levels_lt ha hw hA hg hJ
    (fun r hr s hs ↦ hpair hr hs) hr hs (eval_eq_zero_of_nonpos_set_Ici hW)
    (fun x hx ↦ by change x ∈ Ici u; rw [← hW]; exact hx),
    ite_eq_right (hcuts _ (Finset.mem_singleton_self _))]

/-- If the admissible set is empty, the self-product test fails at every source value of a
nonconstant kernel. Repeated roots are allowed. -/
theorem not_splits_assocProduct_level_self_of_empty
    {a : ℝ} {w g : ℝ[X]} (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0)
    (hW : {x | w.eval x ≤ 0} = ∅) (r : ℝ) :
    ¬ (assocProduct a w (g - C r) (g - C r)).Splits := by
  intro hs
  have hloc := isRealRootedIn_of_splits_assocProduct_self ha hw hA (level_ne_zero hg r) hs
  have hz : (assocProduct a w (g - C r) (g - C r)).roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have := hloc.mem_of_mem_roots hx
    rw [hW] at this
    exact this
  have hd := natDegree_derivProduct hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) (level_ne_zero hg r) (level_ne_zero hg r)
  have hc := hs.natDegree_eq_card_roots
  rw [hz, Multiset.card_zero] at hc
  change (assocProduct a w (g - C r) (g - C r)).natDegree = _ at hd
  rw [hd, natDegree_sub_C] at hc
  exact hg (by lia)

/-- The degree-two criterion when the admissible set is empty. A nonempty source cannot
satisfy its quadratic part. -/
theorem derivProductPowMap_realRooted_iff_empty
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hW : {x | w.eval x ≤ 0} = ∅) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  refine isRealRootedIn_derivProductPowMap_of_source_cuts ∅ ha hw hA ?_ (by
    simpa only [Finset.card_empty, Nat.reduceAdd, max_eq_left (by lia : 1 ≤ 2)] using h) hp
  intro r hr s _ _
  exact False.elim (not_splits_assocProduct_level_self_of_empty ha hw hA hg hW r
    (splits_assocProduct_levels_of_degree_two
      (fun q hq hqd ↦ (h q hq hqd).splits) hr hr))

end RealRooted
