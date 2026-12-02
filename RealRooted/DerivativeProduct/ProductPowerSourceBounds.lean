module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import Mathlib.Analysis.Real.Sqrt
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import Mathlib.Tactic

/-!
# Bounded source intervals from self-square tests

For compact admissible weight region `[u,v]`, the square tests bound every source root by
`|r-g(v)| ≤ sqrt(L₂ (v-u)^(2 deg g))`, where `L₂` is the fixed leading coefficient of every
self-square `(g-r) ⋆ (g-r)`. In particular source intervals are automatically bounded.
For the normalized diamond interval the factor `(v-u)^(2 deg g)` equals one.

Source: [RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
unpublished manuscript, uniform approach to the output interval, bounded-source step.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Bound a product of nonnegative factors by a constant power. -/
private theorem prod_map_sub_le_pow_card (s : Multiset ℝ) {u v : ℝ} (huv : u ≤ v)
    (hs : ∀ r ∈ s, r ∈ Icc u v) : (s.map (v - ·)).prod ≤ (v - u) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hr := hs r (Multiset.mem_cons_self _ _)
    have htail := ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul (by linarith [hr.1]) htail
      (Multiset.prod_nonneg (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        exact sub_nonneg.mpr (hs t (Multiset.mem_cons_of_mem ht)).2)) (sub_nonneg.mpr huv)

/-- For a positive-leading polynomial rooted in `[u,v]`, its right endpoint evaluation is at
most its leading coefficient times the interval length to its degree. -/
theorem IsRealRootedIn.eval_right_le {p : ℝ[X]} {u v : ℝ} (hp : IsRealRootedIn (Icc u v) p)
    (hpos : HasPosLeadingCoeff p) (huv : u ≤ v) :
    p.eval v ≤ p.leadingCoeff * (v - u) ^ p.natDegree := by
  rw [hp.splits.eval_eq_prod_roots, hp.splits.natDegree_eq_card_roots]
  exact mul_le_mul_of_nonneg_left (prod_map_sub_le_pow_card p.roots huv
    (fun r hr ↦ hp.mem_of_mem_roots hr)) hpos.le

/-- The compact self-square tests bound the square of the distance of each source root from
its right endpoint level by a fixed constant independent of that source root. -/
theorem sq_eval_sub_le_of_assocProduct_self_tests {a : ℝ} (ha : 0 < a) {w g : ℝ[X]}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0)
    {u v : ℝ} (huv : u ≤ v) (hv0 : w.eval v = 0)
    (hW : {x | w.eval x ≤ 0} = Icc u v) {J : Set ℝ}
    (htest : ∀ r ∈ J, (assocProduct a w (g - C r) (g - C r)).Splits)
    {r : ℝ} (hr : r ∈ J) :
    (g.eval v - r) ^ 2 ≤ g.leadingCoeff ^ 2 *
      derivProductLeadingFactor (w.coeff 2) (assocCoeff a (w.coeff 2)) g.natDegree g.natDegree *
        (v - u) ^ (2 * g.natDegree) := by
  have hgr : g - C r ≠ 0 := by
    intro h
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h
  have hLC : (g - C r).leadingCoeff = g.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hg)))
  have hloc := isRealRootedIn_of_splits_assocProduct_self ha hw hA hgr (htest r hr)
  rw [hW] at hloc
  have hLCpos : HasPosLeadingCoeff (assocProduct a w (g - C r) (g - C r)) := by
    change 0 < _
    rw [assocProduct, leadingCoeff_derivProduct hw hA (assocCoeff_zero _ _)
      (assocCoeff_nonneg ha.le hA) hgr hgr]
    exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hgr))
      (lt_of_lt_of_le zero_lt_one (one_le_derivProductLeadingFactor hA (assocCoeff_zero _ _)
        (assocCoeff_nonneg ha.le hA) _ _))
  have hbound := hloc.eval_right_le hLCpos huv
  simpa only [assocProduct, eval_derivProduct_of_eval_eq_zero hv0, assocCoeff_zero,
    one_mul, eval_sub, eval_C, leadingCoeff_derivProduct hw hA (assocCoeff_zero _ _)
      (assocCoeff_nonneg ha.le hA) hgr hgr, hLC,
    natDegree_derivProduct hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA) hgr hgr,
    natDegree_sub_C, two_mul, pow_two] using hbound

/-- The compact square tests put the whole source set in one explicit bounded interval.
No assumption that individual levels are real-rooted is required. -/
theorem source_subset_Icc_of_assocProduct_self_tests {a : ℝ} (ha : 0 < a) {w g : ℝ[X]}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hg : g.natDegree ≠ 0)
    {u v : ℝ} (huv : u ≤ v) (hv0 : w.eval v = 0)
    (hW : {x | w.eval x ≤ 0} = Icc u v) {J : Set ℝ}
    (htest : ∀ r ∈ J, (assocProduct a w (g - C r) (g - C r)).Splits) :
    J ⊆ Icc (g.eval v - Real.sqrt (g.leadingCoeff ^ 2 *
      derivProductLeadingFactor (w.coeff 2) (assocCoeff a (w.coeff 2)) g.natDegree g.natDegree *
        (v - u) ^ (2 * g.natDegree)))
      (g.eval v + Real.sqrt (g.leadingCoeff ^ 2 *
        derivProductLeadingFactor (w.coeff 2) (assocCoeff a (w.coeff 2)) g.natDegree g.natDegree *
          (v - u) ^ (2 * g.natDegree))) := by
  intro r hr
  have habs := abs_le.mp (Real.abs_le_sqrt
    (sq_eval_sub_le_of_assocProduct_self_tests ha hw hA hg huv hv0 hW htest hr))
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- In the normalized generalized diamond family, the source-square tests give the
fixed leading-coefficient bound `(g(0)-r)^2 ≤ L₂`. -/
theorem sq_eval_zero_sub_le_of_betaProduct_self_tests {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (htest : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits)
    {r : ℝ} (hr : r ∈ J) :
    (g.eval 0 - r) ^ 2 ≤ g.leadingCoeff ^ 2 *
      derivProductLeadingFactor 1 (betaCoeff β) g.natDegree g.natDegree := by
  have hcoeff : assocCoeff β⁻¹ 1 = betaCoeff β := by
    funext k
    rw [assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]
  have hs : ∀ r ∈ J, (assocProduct β⁻¹ (X * (X + 1)) (g - C r) (g - C r)).Splits := by
    intro r hr
    simpa only [assocProduct, coeff_two_X_mul_X_add_one, hcoeff, betaProduct] using htest r hr
  have hbound := sq_eval_sub_le_of_assocProduct_self_tests (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    hg (u := -1) (v := 0) (by norm_num) (by simp) setOf_eval_X_mul_X_add_one_nonpos hs hr
  simpa only [coeff_two_X_mul_X_add_one, hcoeff, zero_sub, neg_neg, one_pow, mul_one] using hbound

/-- The normalized generalized diamond square tests automatically bound the whole source
set, with the same bound in every source degree. -/
theorem source_subset_Icc_of_betaProduct_self_tests {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (htest : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) :
    J ⊆ Icc (g.eval 0 - Real.sqrt (g.leadingCoeff ^ 2 *
      derivProductLeadingFactor 1 (betaCoeff β) g.natDegree g.natDegree))
      (g.eval 0 + Real.sqrt (g.leadingCoeff ^ 2 *
        derivProductLeadingFactor 1 (betaCoeff β) g.natDegree g.natDegree)) := by
  intro r hr
  have habs := abs_le.mp (Real.abs_le_sqrt
    (sq_eval_zero_sub_le_of_betaProduct_self_tests hβ hg htest hr))
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

end RealRooted
