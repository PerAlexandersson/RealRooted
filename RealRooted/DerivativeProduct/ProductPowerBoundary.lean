module

public import RealRooted.DerivativeProduct.ProductPowerRoots
public import Mathlib.Topology.Order.Real
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.RootLocation.EvenBoundary
import Mathlib.Tactic

/-!
# Zero endpoint evaluations for product-power maps

The even-source boundary argument is valid in every closed set containing the admissible
weight region. A conclusion already established when the source evaluation is positive
extends to zero evaluation, including singleton and repeated-root sources.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, endpoint-zero boundary argument.
-/

public section

open Polynomial Set

namespace RealRooted

variable {a : ℝ} {w g : ℝ[X]} {J S : Set ℝ}

/-- Even singleton sources are ordinary squares; their product-power images are admissible
self-products as soon as the images split. -/
theorem isRealRootedIn_derivProductPowMap_singleton_even (ha : 0 < a)
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0)
    {c : ℝ} {p : ℝ[X]} (hp : IsRealRootedIn {c} p) (hpm : p.Monic)
    (he : Even p.natDegree)
    (hs : (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).Splits) :
    IsRealRootedIn {r | w.eval r ≤ 0}
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  obtain ⟨b, hb, k, hk⟩ := exists_eq_C_mul_X_sub_C_pow_of_isRealRootedIn_singleton hp
  have hb1 : b = 1 := by
    have hl := congrArg leadingCoeff hk
    simpa only [leadingCoeff_mul, leadingCoeff_C, (monic_X_sub_C c).pow k |>.leadingCoeff,
      mul_one, hpm.leadingCoeff] using hl.symm
  have hpk : p = (X - C c) ^ k := by simpa only [hb1, C_1, one_mul] using hk
  have hkdeg : p.natDegree = k := by rw [hpk]; simp
  obtain ⟨l, hl⟩ := hkdeg ▸ he
  have hpsq : p = ((X - C c) ^ l) ^ 2 := by rw [hpk, hl, pow_add, pow_two]
  have hq : IsRealRootedIn {c} ((X - C c) ^ l) :=
    (IsRealRootedIn.X_sub_C (mem_singleton c)).pow l
  have hid : derivProductPowMap w (assocCoeff a (w.coeff 2)) g p =
      assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C c) ^ l))
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C c) ^ l)) := by
    rw [hpsq, pow_two,
      derivProductPowMap_mul (assocCoeff_zero _ _) (assocProduct_assoc ha.le hw hA)]
    rfl
  rw [hid] at hs ⊢
  exact isRealRootedIn_of_splits_assocProduct_self ha hw hA
    (natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
      (assocCoeff_nonneg ha.le hA) hg hq).1 hs

/-- For an even-degree interval source with zero evaluation at `c`, positive-evaluation
root location extends to the boundary in every closed superset of the admissible region. -/
theorem isRealRootedIn_derivProductPowMap_of_eval_eq_zero (ha : 0 < a)
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0)
    (hJ : J.OrdConnected) (hS : IsClosed S) (hWS : {r | w.eval r ≤ 0} ⊆ S)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits) {c : ℝ} (hpc : p.eval c = 0)
    (hpos : ∀ q : ℝ[X], q.Monic → IsRealRootedIn J q → q.natDegree = p.natDegree →
      0 < q.eval c → IsRealRootedIn S (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q)) :
    IsRealRootedIn S (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  have hd {q : ℝ[X]} (hq : IsRealRootedIn J q) :=
    natDegree_derivProductPowMap hw hA (assocCoeff_zero a (w.coeff 2))
      (assocCoeff_nonneg ha.le hA) hg hq
  apply isRealRootedIn_map_of_even_eval_eq_zero hJ hS _ he
    (fun q _ hq _ ↦ (hd hq).1) (N := p.natDegree * g.natDegree)
    (fun q _ hq hqd ↦ by rw [(hd hq).2, hqd]) hpos
    (fun q hqm hq hqd ↦ ?_) hpm hp rfl hpc
  have hcJ : c ∈ J := hp.mem_of_isRoot hpc
  have hqJ := hq.mono (show ({c} : Set ℝ) ⊆ J by
    intro r hr
    rw [mem_singleton_iff.mp hr]
    exact hcJ)
  exact (isRealRootedIn_derivProductPowMap_singleton_even ha hw hA hg hq hqm (hqd ▸ he)
    (hT q hqd hqJ)).mono hWS

end RealRooted
