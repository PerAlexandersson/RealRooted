module

public import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerBoundary
import RealRooted.DerivativeProduct.ProductPowerDegree
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerExterior
import RealRooted.RootLocation.ExteriorSign
import Mathlib.Tactic

/-!
# Exact exterior-root counts for even interval sources

For an interval-preserving associative product-power map, the count beyond a finite endpoint
`e` of the admissible region is `1` exactly when `p(g(e)) < 0`. Counts include multiplicity;
zeros at endpoints are allowed. The lower-side formula uses even output degree. The
endpoint-zero case follows by source-root perturbation and closed root location.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, exact even-input exterior-root theorem. The statements cover the
finite endpoints of closed rays as well as compact admissible intervals.
-/

public section

open Polynomial Set

namespace RealRooted

variable {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}

/-- The upper exterior count of an even monic source image is the indicator of a negative
source evaluation at the endpoint level. Zero evaluations contribute no exterior roots. -/
theorem card_roots_derivProductPowMap_gt_eq_ite (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {v : ℝ} (hv0 : w.eval v = 0)
    (hv : ∀ r, w.eval r ≤ 0 → r ≤ v) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card =
      if p.eval (g.eval v) < 0 then 1 else 0 := by
  have hd {q : ℝ[X]} (hq : IsRealRootedIn J q) :=
    natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA) hg hq
  have hpos := mapsPosRealRootedIn_derivProductPowMap_of_even hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) (assocProduct_assoc ha.le hw hA) hg he hT
  have hrr : IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) :=
    ⟨(hd hp).1, hT p rfl hp, fun _ _ ↦ trivial⟩
  have hLC := (hpos p rfl (hasPosLeadingCoeff_of_monic hpm) hp).1
  have heval := eval_derivProductPowMap_of_eval_eq_zero (g := g)
    (assocCoeff_zero a (w.coeff 2)) hv0 p
  by_cases hz : p.eval (g.eval v) = 0
  · have hloc : IsRealRootedIn (Iic v)
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
      apply isRealRootedIn_derivProductPowMap_of_eval_eq_zero ha hw hA hg hJ isClosed_Iic
        (fun r hr ↦ hv r hr) hp hpm he hT hz
      intro q hqm hq hqd hqpos
      have hqrr : IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q) :=
        ⟨(hd hq).1, hT q hqd hq, fun _ _ ↦ trivial⟩
      have hqLC := (hpos q hqd (hasPosLeadingCoeff_of_monic hqm) hq).1
      have hqeval := eval_derivProductPowMap_of_eval_eq_zero (g := g)
        (assocCoeff_zero a (w.coeff 2)) hv0 q
      have hQpos : 0 < (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).eval v :=
        hqeval.symm ▸ hqpos
      apply (isRealRootedIn_Iic_iff_card_gt_eq_zero (hd hq).1 hqrr.splits v).mpr
      rw [card_roots_filter_gt_eq_ite_of_le_one hqrr.splits hqLC hQpos.ne'
        (card_roots_derivProductPowMap_gt_le_one ha hw hA hg hJ hq hqm (hqd.symm ▸ he)
          (by rw [hqd]; exact hT) hv)]
      exact ite_eq_right (not_lt.mpr hQpos.le)
    have hc := (isRealRootedIn_Iic_iff_card_gt_eq_zero (hd hp).1 hrr.splits v).mp hloc
    simpa only [hz, lt_self_iff_false, ite_false] using hc
  · rw [← heval]
    exact card_roots_filter_gt_eq_ite_of_le_one hrr.splits hLC
      (by rw [heval]; exact hz)
      (card_roots_derivProductPowMap_gt_le_one ha hw hA hg hJ hp hpm he hT hv)

/-- The lower exterior count of an even monic source image is the indicator of a negative
source evaluation at the endpoint level. Zero evaluations contribute no exterior roots. -/
theorem card_roots_derivProductPowMap_lt_eq_ite (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {u : ℝ} (hu0 : w.eval u = 0)
    (hu : ∀ r, w.eval r ≤ 0 → u ≤ r) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card =
      if p.eval (g.eval u) < 0 then 1 else 0 := by
  have hd {q : ℝ[X]} (hq : IsRealRootedIn J q) :=
    natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA) hg hq
  have hpos := mapsPosRealRootedIn_derivProductPowMap_of_even hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) (assocProduct_assoc ha.le hw hA) hg he hT
  have hrr : IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) :=
    ⟨(hd hp).1, hT p rfl hp, fun _ _ ↦ trivial⟩
  have hLC := (hpos p rfl (hasPosLeadingCoeff_of_monic hpm) hp).1
  have hN : Even (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).natDegree := by
    rw [(hd hp).2]
    exact he.mul_right _
  have heval := eval_derivProductPowMap_of_eval_eq_zero (g := g)
    (assocCoeff_zero a (w.coeff 2)) hu0 p
  by_cases hz : p.eval (g.eval u) = 0
  · have hloc : IsRealRootedIn (Ici u)
        (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
      apply isRealRootedIn_derivProductPowMap_of_eval_eq_zero ha hw hA hg hJ isClosed_Ici
        (fun r hr ↦ hu r hr) hp hpm he hT hz
      intro q hqm hq hqd hqpos
      have hqrr : IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q) :=
        ⟨(hd hq).1, hT q hqd hq, fun _ _ ↦ trivial⟩
      have hqLC := (hpos q hqd (hasPosLeadingCoeff_of_monic hqm) hq).1
      have hqeval := eval_derivProductPowMap_of_eval_eq_zero (g := g)
        (assocCoeff_zero a (w.coeff 2)) hu0 q
      have hQpos : 0 < (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).eval u :=
        hqeval.symm ▸ hqpos
      have hNq : Even (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).natDegree := by
        rw [(hd hq).2, hqd]
        exact he.mul_right _
      apply (isRealRootedIn_Ici_iff_card_lt_eq_zero (hd hq).1 hqrr.splits u).mpr
      rw [card_roots_filter_lt_eq_ite_of_le_one hqrr.splits hqLC hNq hQpos.ne'
        (card_roots_derivProductPowMap_lt_le_one ha hw hA hg hJ hq hqm (hqd.symm ▸ he)
          (by rw [hqd]; exact hT) hu)]
      exact ite_eq_right (not_lt.mpr hQpos.le)
    have hc := (isRealRootedIn_Ici_iff_card_lt_eq_zero (hd hp).1 hrr.splits u).mp hloc
    simpa only [hz, lt_self_iff_false, ite_false] using hc
  · rw [← heval]
    exact card_roots_filter_lt_eq_ite_of_le_one hrr.splits hLC hN
      (by rw [heval]; exact hz)
      (card_roots_derivProductPowMap_lt_le_one ha hw hA hg hJ hp hpm he hT hu)

/-- For compact admissible intervals, even-source output location is equivalent to the two
nonnegative scalar endpoint evaluations, including zeros. -/
theorem isRealRootedIn_derivProductPowMap_Icc_iff (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {u v : ℝ} (hu0 : w.eval u = 0) (hv0 : w.eval v = 0)
    (hW : {r | w.eval r ≤ 0} = Icc u v) :
    IsRealRootedIn (Icc u v) (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) ↔
      0 ≤ p.eval (g.eval u) ∧ 0 ≤ p.eval (g.eval v) := by
  have hu : ∀ r, w.eval r ≤ 0 → u ≤ r := fun r hr ↦ (show r ∈ Icc u v by rw [← hW]; exact hr).1
  have hv : ∀ r, w.eval r ≤ 0 → r ≤ v := fun r hr ↦ (show r ∈ Icc u v by rw [← hW]; exact hr).2
  have hlo := card_roots_derivProductPowMap_lt_eq_ite ha hw hA hg hJ hp hpm he hT hu0 hu
  have hhi := card_roots_derivProductPowMap_gt_eq_ite ha hw hA hg hJ hp hpm he hT hv0 hv
  have hd := natDegree_derivProductPowMap hw hA (assocCoeff_zero _ _)
    (assocCoeff_nonneg ha.le hA) hg hp
  have hs := hT p rfl hp
  constructor
  · intro h
    have hl := (isRealRootedIn_Ici_iff_card_lt_eq_zero hd.1 hs u).mp (h.mono fun _ hr ↦ hr.1)
    have hh := (isRealRootedIn_Iic_iff_card_gt_eq_zero hd.1 hs v).mp (h.mono fun _ hr ↦ hr.2)
    constructor
    · by_contra hn
      rw [hlo, ite_eq_left (lt_of_not_ge hn)] at hl
      exact Nat.one_ne_zero hl
    · by_contra hn
      rw [hhi, ite_eq_left (lt_of_not_ge hn)] at hh
      exact Nat.one_ne_zero hh
  · rintro ⟨hl, hh⟩
    have hL := (isRealRootedIn_Ici_iff_card_lt_eq_zero hd.1 hs u).mpr
      (hlo.trans (ite_eq_right (not_lt.mpr hl)))
    have hR := (isRealRootedIn_Iic_iff_card_gt_eq_zero hd.1 hs v).mpr
      (hhi.trans (ite_eq_right (not_lt.mpr hh)))
    exact ⟨hd.1, hs, fun r hr ↦ ⟨hL.mem_of_mem_roots hr, hR.mem_of_mem_roots hr⟩⟩

/-- The compact even-source theorem with no separate endpoint-zero assumptions: both exact
exterior counts are determined by the two source evaluations. -/
theorem card_roots_derivProductPowMap_exterior (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {u v : ℝ} (huv : u ≤ v) (hW : {r | w.eval r ≤ 0} = Icc u v) :
    (((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card =
      if p.eval (g.eval u) < 0 then 1 else 0) ∧
    (((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card =
      if p.eval (g.eval v) < 0 then 1 else 0) := by
  obtain ⟨hu0, hv0⟩ := eval_endpoints_eq_zero_of_nonpos_set_Icc huv hW
  exact ⟨card_roots_derivProductPowMap_lt_eq_ite ha hw hA hg hJ hp hpm he hT hu0
      (fun r hr ↦ (show r ∈ Icc u v by rw [← hW]; exact hr).1),
    card_roots_derivProductPowMap_gt_eq_ite ha hw hA hg hJ hp hpm he hT hv0
      (fun r hr ↦ (show r ∈ Icc u v by rw [← hW]; exact hr).2)⟩

/-- The exact even-source count beyond the finite endpoint of a right-bounded ray. -/
theorem card_roots_derivProductPowMap_gt_eq_ite_of_Iic (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {v : ℝ} (hW : {r | w.eval r ≤ 0} = Iic v) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (v < ·)).card =
      if p.eval (g.eval v) < 0 then 1 else 0 := by
  exact card_roots_derivProductPowMap_gt_eq_ite ha hw hA hg hJ hp hpm he hT
    (eval_eq_zero_of_nonpos_set_Iic hW)
    (fun r hr ↦ by change r ∈ Iic v; rw [← hW]; exact hr)

/-- The exact even-source count beyond the finite endpoint of a left-bounded ray. -/
theorem card_roots_derivProductPowMap_lt_eq_ite_of_Ici (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpm : p.Monic) (he : Even p.natDegree)
    (hT : ∀ q : ℝ[X], q.natDegree = p.natDegree → IsRealRootedIn J q →
      (derivProductPowMap w (assocCoeff a (w.coeff 2)) g q).Splits)
    {u : ℝ} (hW : {r | w.eval r ≤ 0} = Ici u) :
    ((derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).roots.filter (· < u)).card =
      if p.eval (g.eval u) < 0 then 1 else 0 := by
  exact card_roots_derivProductPowMap_lt_eq_ite ha hw hA hg hJ hp hpm he hT
    (eval_eq_zero_of_nonpos_set_Ici hW)
    (fun r hr ↦ by change r ∈ Ici u; rw [← hW]; exact hr)

end RealRooted
