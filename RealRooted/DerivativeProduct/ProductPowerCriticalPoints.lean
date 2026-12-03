module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.Coefficients
import RealRooted.DerivativeProduct.ProductPowerSourceCuts
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerIntervals
import RealRooted.DerivativeProduct.ProductPowerPairLocation
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerAdmissibleLevels
import RealRooted.Derivative.Algebra
import RealRooted.ObreschkoffConverse.DegreeGap
import RealRooted.WagnerRightSum.Sign
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

import Mathlib.Algebra.Polynomial.Roots
/-!
# Degree-two criteria from critical-point location

If every critical point of a positive-leading kernel lies in the compact admissible
interval, the extreme source class in even degree, or the middle class in odd degree
with ordered endpoint levels, consists of individually admissible factors. Pairing the
other two classes leaves at most two source roots.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
critical-point refinement.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem isRealRootedIn_level_of_critical_points {g : ℝ[X]} {u v r : ℝ}
    (hg : HasPosLeadingCoeff g) (hd : 2 ≤ g.natDegree)
    (hcrit : ∀ x ∈ g.derivative.roots, x ∈ Icc u v) (hs : (g - C r).Splits)
    (hpar : (Even g.natDegree ∧ r ≤ g.eval u ∧ r ≤ g.eval v) ∨
      (Odd g.natDegree ∧ g.eval u ≤ r ∧ r ≤ g.eval v)) :
    IsRealRootedIn (Icc u v) (g - C r) := by
  have hne : g - C r ≠ 0 := by
    intro h
    have he := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at he
    lia
  have hg' : g.derivative ≠ 0 := derivative_ne_zero.mpr (by lia)
  have hs' : g.derivative.Splits := by
    simpa only [derivative_sub, derivative_C, sub_zero] using hs.derivative
  have hlc' := hg.derivative (by lia)
  have hmono := strictMonoOn_eval_Ici_of_derivative_roots_le hg' hs' hlc'
    (fun x hx ↦ (hcrit x hx).2)
  have hv : r ≤ g.eval v := hpar.elim (fun h ↦ h.2.2) (fun h ↦ h.2.2)
  refine ⟨hne, hs, fun x hx ↦ ?_⟩
  have heval : g.eval x = r := by
    have he := (mem_roots hne).mp hx
    simpa only [IsRoot.def, eval_sub, eval_C, sub_eq_zero] using he
  constructor
  · by_contra hxlow
    have hxu : x < u := lt_of_not_ge hxlow
    rcases hpar with ⟨heven, hu, _⟩ | ⟨hodd, hu, _⟩
    · have hp : Odd g.derivative.natDegree := by
        obtain ⟨k, hk⟩ := heven
        refine ⟨k - 1, ?_⟩
        rw [g.natDegree_derivative]
        lia
      have hanti : StrictAntiOn (fun x ↦ g.eval x) (Iic u) := by
        apply strictAntiOn_of_deriv_neg (convex_Iic u) g.continuous.continuousOn
        intro y hy
        have hyu : y < u := by simpa only [interior_Iic, mem_Iio] using hy
        rw [g.deriv]
        exact eval_neg_of_all_roots_gt_of_odd hg' hlc' hp
          (fun z hz ↦ hyu.trans_le (hcrit z hz).1)
      have := hanti (le_of_lt hxu) le_rfl hxu
      linarith
    · have hp : Even g.derivative.natDegree := by
        obtain ⟨k, hk⟩ := hodd
        refine ⟨k, ?_⟩
        rw [g.natDegree_derivative]
        lia
      have hleft : StrictMonoOn (fun x ↦ g.eval x) (Iic u) := by
        apply strictMonoOn_of_deriv_pos (convex_Iic u) g.continuous.continuousOn
        intro y hy
        have hyu : y < u := by simpa only [interior_Iic, mem_Iio] using hy
        rw [g.deriv]
        exact eval_pos_of_all_roots_gt_of_even hg' hlc' hp
          (fun z hz ↦ hyu.trans_le (hcrit z hz).1)
      have := hleft (le_of_lt hxu) le_rfl hxu
      linarith
  · by_contra hxhigh
    have hvx : v < x := lt_of_not_ge hxhigh
    have := hmono le_rfl (le_of_lt hvx) hvx
    linarith

private theorem not_between_of_same_side {r s e : ℝ}
    (h : (r < e ↔ s < e)) : ¬ ((r < e ∧ e < s) ∨ (s < e ∧ e < r)) := by
  grind

/-- If every level below both endpoint values is individually admissible, linear and mixed
quadratic tests suffice. This is the even-degree critical-point reduction. -/
theorem derivProductPowMap_realRooted_iff_lower_levels
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v)
    (hgood : ∀ r ∈ J, r < min (g.eval u) (g.eval v) →
      IsRealRootedIn (Icc u v) (g - C r)) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  let K := J ∩ Ici (min (g.eval u) (g.eval v))
  have hpair : ∀ {r s : ℝ}, r ∈ J → s ∈ J →
      (assocProduct a w (g - C r) (g - C s)).Splits := fun hr hs ↦
    splits_assocProduct_levels_of_degree_two (fun q hq hqd ↦ (h q hq hqd).splits) hr hs
  obtain ⟨hu0, hv0⟩ := eval_endpoints_eq_zero_of_nonpos_set_Icc huv hW
  refine isRealRootedIn_derivProductPowMap_of_admissible_levels ha hw hA
    (K := K) ?_ ?_ hp
  · intro r hr hrK
    rw [hW]
    apply hgood r hr
    exact lt_of_not_ge (fun hge ↦ hrK ⟨hr, hge⟩)
  · intro q hq
    refine isRealRootedIn_derivProductPowMap_of_source_cuts
      {max (g.eval u) (g.eval v)} ha hw hA ?_ ?_ hq
    · intro r hr s hs hcuts
      change r ∈ J ∧ min (g.eval u) (g.eval v) ≤ r at hr
      change s ∈ J ∧ min (g.eval u) (g.eval v) ≤ s at hs
      rw [hW]
      apply (isRealRootedIn_assocProduct_levels_Icc_iff ha hw hA hg hJ
        (fun r hr s hs ↦ hpair hr hs) hr.1 hs.1 hu0 hv0 hW).mpr
      have hmax := hcuts _ (Finset.mem_singleton_self _)
      rcases le_total (g.eval u) (g.eval v) with he | he
      · simp only [min_eq_left he] at hr hs
        simp only [max_eq_right he] at hmax
        exact ⟨by rcases lt_or_ge r (g.eval u) with hl | hl <;> grind, hmax⟩
      · simp only [min_eq_right he] at hr hs
        simp only [max_eq_left he] at hmax
        exact ⟨hmax, by rcases lt_or_ge r (g.eval v) with hl | hl <;> grind⟩
    · intro f hf hfd
      apply h f (hf.mono (fun x hx ↦ hx.1))
      simpa only [Finset.card_singleton, Nat.reduceAdd, max_self] using hfd

/-- If all levels strictly between the ordered endpoint values are individually admissible,
the other two source classes can be paired, leaving a universal degree-two criterion. -/
theorem derivProductPowMap_realRooted_iff_middle_levels
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v) (he : g.eval u ≤ g.eval v)
    (hgood : ∀ r ∈ J, r ∈ Ioo (g.eval u) (g.eval v) →
      IsRealRootedIn (Icc u v) (g - C r)) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  classical
  refine ⟨fun h p hp _ ↦ h p hp, fun h p hp ↦ ?_⟩
  let K := J \ Ioo (g.eval u) (g.eval v)
  let color : ℝ → Fin 2 := fun r ↦ if r < g.eval v then 0 else 1
  have hpair : ∀ {r s : ℝ}, r ∈ J → s ∈ J →
      (assocProduct a w (g - C r) (g - C s)).Splits := fun hr hs ↦
    splits_assocProduct_levels_of_degree_two (fun q hq hqd ↦ (h q hq hqd).splits) hr hs
  obtain ⟨hu0, hv0⟩ := eval_endpoints_eq_zero_of_nonpos_set_Icc huv hW
  refine isRealRootedIn_derivProductPowMap_of_two_classes ha hw hA
    (K := K) (fun _ hx ↦ hx.1) color ?_ ?_ h hp
  · intro r hr hrK
    rw [hW]
    exact hgood r hr (by by_contra hn; exact hrK ⟨hr, hn⟩)
  · intro r hr s hs hcolor
    change r ∈ J ∧ ¬ (g.eval u < r ∧ r < g.eval v) at hr
    change s ∈ J ∧ ¬ (g.eval u < s ∧ s < g.eval v) at hs
    have hside : r < g.eval v ↔ s < g.eval v := by
      by_cases hr' : r < g.eval v <;> by_cases hs' : s < g.eval v <;>
        simp_all only [color, ↓reduceIte, zero_ne_one, one_ne_zero, iff_self]
    rw [hW]
    apply (isRealRootedIn_assocProduct_levels_Icc_iff ha hw hA hg hJ
      (fun r hr s hs ↦ hpair hr hs) hr.1 hs.1 hu0 hv0 hW).mpr
    exact ⟨by grind, not_between_of_same_side hside⟩

/-- The critical-point refinement: degree two suffices for positive-leading kernels of even
degree, and for odd-degree kernels with ordered endpoint values. No simplicity is required. -/
theorem derivProductPowMap_realRooted_iff_critical_points
    {a : ℝ} {w g : ℝ[X]} {J : Set ℝ} {u v : ℝ}
    (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hg : HasPosLeadingCoeff g) (hd : 2 ≤ g.natDegree)
    (hJ : J.OrdConnected) (huv : u ≤ v)
    (hW : {x | w.eval x ≤ 0} = Icc u v)
    (hcrit : ∀ x ∈ g.derivative.roots, x ∈ Icc u v)
    (hpar : Even g.natDegree ∨ (Odd g.natDegree ∧ g.eval u ≤ g.eval v)) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p) := by
  refine ⟨fun h p hp _ ↦ h p hp, fun h ↦ ?_⟩
  have hlevels : ∀ r ∈ J, (g - C r).Splits := by
    intro r hr
    have hi := (h _ (IsRealRootedIn.X_sub_C hr) (by simp)).splits
    rwa [derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hi
  rcases hpar with heven | ⟨hodd, he⟩
  · apply (derivProductPowMap_realRooted_iff_lower_levels ha hw hA (by lia) hJ huv hW
      (fun r hr hrl ↦ isRealRootedIn_level_of_critical_points hg hd hcrit (hlevels r hr)
        (Or.inl ⟨heven, (hrl.trans_le (min_le_left _ _)).le,
          (hrl.trans_le (min_le_right _ _)).le⟩))).mpr h
  · apply (derivProductPowMap_realRooted_iff_middle_levels ha hw hA (by lia) hJ huv hW he
      (fun r hr hrl ↦ isRealRootedIn_level_of_critical_points hg hd hcrit (hlevels r hr)
        (Or.inr ⟨hodd, hrl.1.le, hrl.2.le⟩))).mpr h

end RealRooted
