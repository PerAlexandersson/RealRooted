module

public import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.CommonInterleaver.RootDesc
import RealRooted.RootLocation.CommonInterlacer
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerDegree
import RealRooted.RootLocation.CommonInterlacerCounts
import RealRooted.RootLocation.EvenSquare
import Mathlib.Tactic

/-!
# Exterior-root bounds in even source degree

For an interval-preserving associative product-power map, an even-degree monic source has
an equal-degree admissible reference sharing a common interleaver with its image. Thus at
most one root lies on each side of the admissible interval, counted with multiplicity.
Only preservation through the source degree is used. The square reference is the image of
the ordinary square supplied by `IsRealRootedIn.exists_monic_square_strictInterl`.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, even-input exterior-root theorem.
-/

public section

open Polynomial Set

namespace RealRooted

variable {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}

/-- An even monic source has an admissible image reference of the same degree with a common
interleaver. The reference is the image of a monic square rooted in the source interval. -/
theorem exists_square_reference_derivProductPowMap (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits) :
    ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn J q ∧ (q ^ 2).natDegree = p.natDegree ∧
      IsRealRootedIn {r | w.eval r ≤ 0}
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)) ∧
      HasCommonInterleaver [derivProductPowMap w (assocCoeff a (w.coeff 2)) g p,
        derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)] := by
  have hc0 := assocCoeff_zero a (w.coeff 2)
  have hc := assocCoeff_nonneg ha.le hA
  have hassoc := assocProduct_assoc ha.le hw hA
  have hpos := mapsPosRealRootedIn_derivProductPowMap_of_even hw hA hc0 hc hassoc hg he hT
  obtain ⟨q, hqm, hqJ, hpq, hqd⟩ := hp.exists_monic_square_strictInterl he
  have hqJ2 := hqJ.pow 2
  have hqs := (hpos _ hqd (hasPosLeadingCoeff_of_monic (hqm.pow 2)) hqJ2).2
  have hid : derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2) =
      assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q)
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q) := by
    rw [pow_two, derivProductPowMap_mul hc0 hassoc]
    rfl
  refine ⟨q, hqm, hqJ, hqd, ?_, ?_⟩
  · rw [hid] at hqs ⊢
    exact isRealRootedIn_of_splits_assocProduct_self ha hw hA
      (natDegree_derivProductPowMap hw hA hc0 hc hg hqJ).1 hqs
  · exact hpq.hasCommonInterleaver_map hJ hpos hp rfl
      (hasPosLeadingCoeff_of_monic hpm)
      hqJ2 hqd (hasPosLeadingCoeff_of_monic (hqm.pow 2))

/-- At most one root of an even-source image lies below any lower bound for the admissible
set, with multiplicity. This includes compact intervals and left-bounded rays. -/
theorem card_roots_derivProductPowMap_lt_le_one (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {u : ℝ} (hu : ∀ r, w.eval r ≤ 0 → u ≤ r) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card ≤ 1 := by
  obtain ⟨q, _, hq, hqd, hW, hcommon⟩ :=
    exists_square_reference_derivProductPowMap ha hw hA hg hJ hp hpm he hT
  have hd := natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg hp
  have hqd' := natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg (hq.pow 2)
  exact hcommon.card_roots_filter_lt_le_one (by rw [hqd'.2, hqd, hd.2])
    (hW.mono fun r hr ↦ hu r hr)

/-- At most one root of an even-source image lies above any upper bound for the admissible
set, with multiplicity. This includes compact intervals and right-bounded rays. -/
theorem card_roots_derivProductPowMap_gt_le_one (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {v : ℝ} (hv : ∀ r, w.eval r ≤ 0 → r ≤ v) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card ≤ 1 := by
  obtain ⟨q, _, hq, hqd, hW, hcommon⟩ :=
    exists_square_reference_derivProductPowMap ha hw hA hg hJ hp hpm he hT
  have hd := natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg hp
  have hqd' := natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg (hq.pow 2)
  exact hcommon.card_roots_filter_gt_le_one (by rw [hqd'.2, hqd, hd.2])
    (hW.mono fun r hr ↦ hv r hr)

end RealRooted
