module

public import RealRooted.DerivativeProduct.ProductPowerRoots
public import RealRooted.CommonInterleaver.RootDesc
import RealRooted.RootLocation.CommonInterlacer
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerTransport
import RealRooted.RootLocation.CommonInterlacerCounts
import RealRooted.RootLocation.OddSquare
import RealRooted.Linear
import RealRooted.WagnerX.AffineFactors
import Mathlib.Tactic

/-!
# Odd-source references for interval-preserving product-power maps

For odd degree `2k+1`, the square with roots `r₂,r₂,…,r₂ₖ,r₂ₖ` interlaces the source.
Multiplying this square by any source level `X-b` gives a same-degree reference with a
common interleaver after mapping. Its image is `H ⋆ (g-b)` with `H` admissible. If `g-b`
is also admissible, compact-interval closure gives the one-exterior-root-per-side bounds.
No even endpoint-sign formula is asserted for odd sources.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, odd-input reference.
-/

public section

open Polynomial Set

namespace RealRooted

variable {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}

/-- For any chosen source level, an odd source has a reference of the form `H ⋆ (g-b)`
with admissible `H` and a common interleaver with its image. -/
theorem exists_odd_reference_derivProductPowMap (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {b : ℝ} (hb : b ∈ J) :
    ∃ q : ℝ[X], q.Monic ∧ IsRealRootedIn J q ∧ (q ^ 2).natDegree + 1 = p.natDegree ∧
      IsRealRootedIn {r | w.eval r ≤ 0}
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)) ∧
      HasCommonInterleaver [derivProductPowMap w (assocCoeff a (w.coeff 2)) g p,
        assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)) (g - C b)] ∧
      (assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2))
        (g - C b)).natDegree =
          (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).natDegree := by
  obtain ⟨q, hqm, hqJ, hqp, hqd⟩ := hp.exists_monic_square_interlacer ho
  have hqJ2 := hqJ.pow 2
  have hPr := (IsRealRootedIn.X_sub_C hb).mul hqJ2
  have hPm := (monic_X_sub_C b).mul (hqm.pow 2)
  have hPd : ((X - C b) * q ^ 2).natDegree = p.natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero _) hqJ2.ne_zero, natDegree_X_sub_C]
    lia
  have hbase := (interlaces_one_linear (natDegree_X_sub_C b)).toStrictInterl
  have hqP : StrictInterl (q ^ 2) ((X - C b) * q ^ 2) := by
    simpa only [mul_one, mul_comm] using hbase.mul_common_factor hqJ2.ne_zero hqJ2.splits
  have hcomp := Compatible.of_commonLeftInterleaver hqp hqP
    (hasPosLeadingCoeff_of_monic hpm) (hasPosLeadingCoeff_of_monic hPm)
  have hcommon := hcomp.hasCommonInterleaver_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg hJ (fun f _ hf ↦ hT f hf) hp rfl
    (hasPosLeadingCoeff_of_monic hpm) hPr hPd (hasPosLeadingCoeff_of_monic hPm)
  have hid : derivProductPowMap w (assocCoeff a (w.coeff 2)) g ((X - C b) * q ^ 2) =
      assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)) (g - C b) := by
    rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _), assocProduct,
      derivProduct_comm]
  have hself : derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2) =
      assocProduct a w (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q)
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q) := by
    rw [pow_two, derivProductPowMap_mul (assocCoeff_zero _ _) (assocProduct_assoc ha.le hw hA)]
    rfl
  have hsplit := hT (q ^ 2) hqJ2
  have hW : IsRealRootedIn {r | w.eval r ≤ 0}
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g (q ^ 2)) := by
    rw [hself] at hsplit ⊢
    exact isRealRootedIn_of_splits_assocProduct_self ha hw hA
      (natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
        (assocCoeff_nonneg ha.le hA) hg hqJ).1 hsplit
  refine ⟨q, hqm, hqJ, hqd, hW, hid ▸ hcommon, ?_⟩
  rw [← hid, (natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg hPr).2, hPd,
    (natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
      (assocCoeff_nonneg ha.le hA) hg hp).2]

/-- An admissible source level gives an admissible odd reference for compact intervals and
rays alike. The admissible weight region only needs to be an interval. -/
theorem exists_admissible_reference_derivProductPowMap_odd (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hW : ({r | w.eval r ≤ 0} : Set ℝ).OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn {r | w.eval r ≤ 0} (g - C b)) :
    ∃ R : ℝ[X], IsRealRootedIn {r | w.eval r ≤ 0} R ∧
      R.natDegree = (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).natDegree ∧
      HasCommonInterleaver [derivProductPowMap w (assocCoeff a (w.coeff 2)) g p, R] := by
  obtain ⟨q, _, _, _, hqW, hcommon, hdeg⟩ :=
    exists_odd_reference_derivProductPowMap ha hw hA hg hJ hT hp hpm ho hb
  exact ⟨_, assocProduct_isRealRootedIn ha hw hA hW hqW hgb, hdeg, hcommon⟩

/-- With an admissible source level, the odd lower exterior count is at most one, including
for a left-bounded ray. -/
theorem card_roots_derivProductPowMap_odd_lt_le_one (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hW : ({r | w.eval r ≤ 0} : Set ℝ).OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn {r | w.eval r ≤ 0} (g - C b))
    {u : ℝ} (hu : ∀ r, w.eval r ≤ 0 → u ≤ r) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card ≤ 1 := by
  obtain ⟨R, hR, hdeg, hcommon⟩ := exists_admissible_reference_derivProductPowMap_odd
    ha hw hA hg hJ hW hT hp hpm ho hb hgb
  exact hcommon.card_roots_filter_lt_le_one hdeg (hR.mono fun r hr ↦ hu r hr)

/-- With an admissible source level, the odd upper exterior count is at most one, including
for a right-bounded ray. -/
theorem card_roots_derivProductPowMap_odd_gt_le_one (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hW : ({r | w.eval r ≤ 0} : Set ℝ).OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {b : ℝ} (hb : b ∈ J) (hgb : IsRealRootedIn {r | w.eval r ≤ 0} (g - C b))
    {v : ℝ} (hv : ∀ r, w.eval r ≤ 0 → r ≤ v) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card ≤ 1 := by
  obtain ⟨R, hR, hdeg, hcommon⟩ := exists_admissible_reference_derivProductPowMap_odd
    ha hw hA hg hJ hW hT hp hpm ho hb hgb
  exact hcommon.card_roots_filter_gt_le_one hdeg (hR.mono fun r hr ↦ hv r hr)

/-- If one source level is admissible, an odd-source image has an admissible same-degree
reference with a common interleaver. This is the additional hypothesis needed for the odd bound.
-/
theorem exists_admissible_odd_reference_derivProductPowMap (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {u v : ℝ} (hW : {r | w.eval r ≤ 0} = Icc u v) {b : ℝ} (hb : b ∈ J)
    (hgb : IsRealRootedIn (Icc u v) (g - C b)) :
    ∃ R : ℝ[X], IsRealRootedIn (Icc u v) R ∧
      R.natDegree = (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).natDegree ∧
      HasCommonInterleaver [derivProductPowMap w (assocCoeff a (w.coeff 2)) g p, R] := by
  obtain ⟨q, _, _, _, hqW, hcommon, hdeg⟩ :=
    exists_odd_reference_derivProductPowMap ha hw hA hg hJ hT hp hpm ho hb
  refine ⟨_, ?_, hdeg, hcommon⟩
  exact assocProduct_isRealRootedIn_Icc ha hw hA hW (hW ▸ hqW) hgb

/-- With an admissible source level, an odd-source image has at most one exterior root on
each side of a compact admissible interval, counted with multiplicity. -/
theorem card_roots_derivProductPowMap_odd_exterior_le_one (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hT : ∀ f : ℝ[X], IsRealRootedIn J f →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g f).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (ho : Odd p.natDegree)
    {u v : ℝ} (hW : {r | w.eval r ≤ 0} = Icc u v) {b : ℝ} (hb : b ∈ J)
    (hgb : IsRealRootedIn (Icc u v) (g - C b)) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card ≤ 1 ∧
      ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card ≤ 1 := by
  obtain ⟨R, hR, hdeg, hcommon⟩ := exists_admissible_odd_reference_derivProductPowMap
    ha hw hA hg hJ hT hp hpm ho hW hb hgb
  exact ⟨hcommon.card_roots_filter_lt_le_one hdeg (hR.mono fun _ hr ↦ hr.1),
    hcommon.card_roots_filter_gt_le_one hdeg (hR.mono fun _ hr ↦ hr.2)⟩

end RealRooted
