module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Finset.Filter
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerSourceCuts
import RealRooted.DerivativeProduct.ProductPowerPairLocation
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import Mathlib.Tactic

/-!
# Universal bounded-degree criteria for compact admissible intervals

For `W = [u,v]`, let `b` count the distinct endpoint levels in the interior of the source
interval. Tests through `max 2 (b + 1)` are necessary and sufficient. In particular, degree
three always suffices and degree two suffices when the endpoint levels coincide. The source
may be open, half-open, unbounded, empty or a singleton; roots may repeat or equal a cut.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372).
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The distinct endpoint levels lying in the interior of the source interval. -/
def interiorEndpointValues (g : ℝ[X]) (J : Set ℝ) (u v : ℝ) : Finset ℝ := by
  classical
  exact ({g.eval u, g.eval v} : Finset ℝ).filter (· ∈ interior J)

/-- The universal degree-two tests include every mixed pair, with repeated parameters allowed. -/
theorem splits_assocProduct_levels_of_degree_two {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).Splits)
    {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) :
    (assocProduct a w (g - C r) (g - C s)).Splits := by
  have hd : ((X - C r) * (X - C s) : ℝ[X]).natDegree ≤ 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s)]
    simp only [natDegree_X_sub_C, le_refl]
  simpa only [assocProduct, derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] using
    hT _ ((IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs)) hd

/-- For compact admissible sets, the number of distinct interior endpoint values gives the
exact stated universal test bound `max 2 (b + 1)`. -/
theorem derivProductPowMap_realRooted_iff_Icc
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p →
      p.natDegree ≤ max 2 ((interiorEndpointValues g J u v).card + 1) →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  have hpair : ∀ {r s : ℝ}, r ∈ J → s ∈ J →
      (assocProduct a w (g - C r) (g - C s)).Splits := fun hr hs ↦
    splits_assocProduct_levels_of_degree_two
      (fun q hq hqd ↦ (h q hq (hqd.trans (le_max_left _ _))).splits) hr hs
  obtain ⟨hu0, hv0⟩ := eval_endpoints_eq_zero_of_nonpos_set_Icc huv hW
  refine isRealRootedIn_derivProductPowMap_of_source_cuts
    (interiorEndpointValues g J u v) ha hw hA ?_ h hp
  intro r hr s hs hcuts
  rw [hW]
  apply (isRealRootedIn_assocProduct_levels_Icc_iff ha hw hA hg hJ
    (fun r hr s hs ↦ hpair hr hs) hr hs hu0 hv0 hW).mpr
  constructor
  · intro hsep
    exact hcuts (g.eval u) (by
      simp only [interiorEndpointValues, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨Or.inl trivial, mem_interior_of_between_source hJ hr hs hsep⟩) hsep
  · intro hsep
    exact hcuts (g.eval v) (by
      simp only [interiorEndpointValues, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨Or.inr trivial, mem_interior_of_between_source hJ hr hs hsep⟩) hsep

/-- The universal degree-three test for compact admissible intervals, independent of the
kernel degree. It includes singleton admissible intervals and singleton source intervals. -/
theorem derivProductPowMap_realRooted_iff_degree_three
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 3 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h ↦ ?_⟩
  apply (derivProductPowMap_realRooted_iff_Icc ha hw hA hg hJ huv hW).mpr
  intro p hp hpd
  have hb : (interiorEndpointValues g J u v).card ≤ 2 := by
    exact (Finset.card_filter_le _ _).trans (Finset.card_le_two)
  exact h p hp (hpd.trans (max_le (by lia) (by lia)))

/-- Equal endpoint levels reduce the compact-interval criterion to degree two. -/
theorem derivProductPowMap_realRooted_iff_equal_levels
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v) (he : g.eval u = g.eval v) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h ↦ ?_⟩
  apply (derivProductPowMap_realRooted_iff_Icc ha hw hA hg hJ huv hW).mpr
  intro p hp hpd
  have hb : (interiorEndpointValues g J u v).card ≤ 1 := by
    unfold interiorEndpointValues
    rw [he, Finset.pair_eq_singleton]
    exact (Finset.card_filter_le _ _).trans (by simp only [Finset.card_singleton, le_refl])
  exact h p hp (hpd.trans (max_le le_rfl (by lia)))

end RealRooted
