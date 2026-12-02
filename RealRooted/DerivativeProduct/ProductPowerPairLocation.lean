module

public import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerEndpointCounts
import Mathlib.Tactic

/-!
# Exact location of mixed quadratic images

The mixed quadratic test alone implies that `(g-r) ⋆ (g-s)` has exactly one root beyond a
finite admissible endpoint `e` if and only if `g(e)` lies strictly between `r` and `s`.
Otherwise it has none, including equality at the endpoint level. No linear test is assumed.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, exact pair-location theorem.
-/

public section

open Polynomial Set

namespace RealRooted

variable {a : ℝ} {w g : ℝ[X]} {J : Set ℝ}

/-- The mixed quadratic tests imply preservation in exact source degree two. They do not
require real-rootedness of the individual levels `g-r`. -/
theorem splits_derivProductPowMap_of_quadratic_tests
    (hpair : ∀ r ∈ J, ∀ s ∈ J, (assocProduct a w (g - C r) (g - C s)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpd : p.natDegree = 2) :
    (derivProductPowMap w (assocCoeff a (w.coeff 2)) g p).Splits := by
  have hcard : p.roots.card = 2 := by rw [← hp.splits.natDegree_eq_card_roots, hpd]
  obtain ⟨r, s, hrs⟩ := Multiset.card_eq_two.mp hcard
  have hrJ : r ∈ J := hp.mem_of_mem_roots (by rw [hrs]; simp)
  have hsJ : s ∈ J := hp.mem_of_mem_roots (by rw [hrs]; simp)
  have hfact : p = C p.leadingCoeff * ((X - C r) * (X - C s)) := by
    simpa only [hrs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] using hp.splits.eq_prod_roots
  rw [hfact, linearMap_C_mul, derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)]
  exact (hpair r hrJ s hsJ).C_mul _

/-- Under the mixed quadratic test alone, the upper exterior count is one precisely when
its endpoint level strictly separates the two source roots; boundary equality gives zero. -/
theorem card_roots_assocProduct_levels_gt (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hpair : ∀ r ∈ J, ∀ s ∈ J, (assocProduct a w (g - C r) (g - C s)).Splits)
    {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) {v : ℝ} (hv0 : w.eval v = 0)
    (hv : ∀ x, w.eval x ≤ 0 → x ≤ v) :
    ((assocProduct a w (g - C r) (g - C s)).roots.filter (v < ·)).card =
      if (r < g.eval v ∧ g.eval v < s) ∨ (s < g.eval v ∧ g.eval v < r) then 1 else 0 := by
  have hp := (IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs)
  have hm := (monic_X_sub_C r).mul (monic_X_sub_C s)
  have hd : ((X - C r) * (X - C s) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s)]
    simp
  have hc := card_roots_derivProductPowMap_gt_eq_ite ha hw hA hg hJ hp hm
    (by rw [hd]; exact even_two) (fun q hqd hq ↦
      splits_derivProductPowMap_of_quadratic_tests hpair hq (hqd.trans hd)) hv0 hv
  rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hc
  simpa only [assocProduct, eval_mul, eval_sub, eval_X, eval_C, mul_neg_iff, sub_neg, sub_pos,
    and_comm, or_comm] using hc

/-- Under the mixed quadratic test alone, the lower exterior count is one precisely when
its endpoint level strictly separates the two source roots; boundary equality gives zero. -/
theorem card_roots_assocProduct_levels_lt (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hpair : ∀ r ∈ J, ∀ s ∈ J, (assocProduct a w (g - C r) (g - C s)).Splits)
    {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) {u : ℝ} (hu0 : w.eval u = 0)
    (hu : ∀ x, w.eval x ≤ 0 → u ≤ x) :
    ((assocProduct a w (g - C r) (g - C s)).roots.filter (· < u)).card =
      if (r < g.eval u ∧ g.eval u < s) ∨ (s < g.eval u ∧ g.eval u < r) then 1 else 0 := by
  have hp := (IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs)
  have hm := (monic_X_sub_C r).mul (monic_X_sub_C s)
  have hd : ((X - C r) * (X - C s) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s)]
    simp
  have hc := card_roots_derivProductPowMap_lt_eq_ite ha hw hA hg hJ hp hm
    (by rw [hd]; exact even_two) (fun q hqd hq ↦
      splits_derivProductPowMap_of_quadratic_tests hpair hq (hqd.trans hd)) hu0 hu
  rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hc
  simpa only [assocProduct, eval_mul, eval_sub, eval_X, eval_C, mul_neg_iff, sub_neg, sub_pos,
    and_comm, or_comm] using hc

/-- A mixed pair is admissible exactly when neither finite endpoint level strictly separates
its source roots, assuming only the mixed quadratic tests. -/
theorem isRealRootedIn_assocProduct_levels_Icc_iff (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0) (hJ : J.OrdConnected)
    (hpair : ∀ r ∈ J, ∀ s ∈ J, (assocProduct a w (g - C r) (g - C s)).Splits)
    {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) {u v : ℝ}
    (hu0 : w.eval u = 0) (hv0 : w.eval v = 0) (hW : {x | w.eval x ≤ 0} = Icc u v) :
    IsRealRootedIn (Icc u v) (assocProduct a w (g - C r) (g - C s)) ↔
      ¬ ((r < g.eval u ∧ g.eval u < s) ∨ (s < g.eval u ∧ g.eval u < r)) ∧
      ¬ ((r < g.eval v ∧ g.eval v < s) ∨ (s < g.eval v ∧ g.eval v < r)) := by
  have hp := (IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs)
  have hm := (monic_X_sub_C r).mul (monic_X_sub_C s)
  have hd : ((X - C r) * (X - C s) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s)]
    simp
  have hc := isRealRootedIn_derivProductPowMap_Icc_iff ha hw hA hg hJ hp hm
    (by rw [hd]; exact even_two) (fun q hqd hq ↦
      splits_derivProductPowMap_of_quadratic_tests hpair hq (hqd.trans hd)) hu0 hv0 hW
  rw [derivProductPowMap_X_sub_C_mul (assocCoeff_zero _ _),
    derivProductPowMap_X_sub_C (assocCoeff_zero _ _)] at hc
  simpa only [assocProduct, eval_mul, eval_sub, eval_X, eval_C, ← not_lt,
    mul_neg_iff, sub_neg, sub_pos,
    and_comm, or_comm] using hc

end RealRooted
