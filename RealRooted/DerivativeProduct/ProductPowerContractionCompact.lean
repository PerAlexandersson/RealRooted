module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
public import RealRooted.RootDistance
public import RealRooted.DerivativeProduct.Transform
import RealRooted.DerivativeProduct.BetaRootSums
import RealRooted.DerivativeProduct.BetaDistancePowers
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerDegree
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.RootGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Uniform bounds on compact residual families

Monic source polynomials with bounded degree and roots in a fixed compact interval have
uniformly bounded image roots under a fixed generalized diamond power map. The image
leading coefficient is fixed in each source degree. Normalization therefore gives a
compact root graph, without assuming that images of other source parameters split.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, compact real-rooted residual families. Compact root graphs are supplied by Tau Ceti.
-/

public section

open Polynomial Set
open scoped BigOperators

namespace RealRooted

private theorem continuous_coeff_source_product {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    Continuous (fun r : Fin n → ℝ => (∏ i ∈ s, (X - C (r i) : ℝ[X])).coeff j) := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    cases j with
    | zero =>
      simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
      exact (continuous_apply i).neg.mul (ih 0)
    | succ j =>
      simp only [coeff_X_sub_C_mul]
      exact (ih j).sub ((continuous_apply i).mul (ih (j + 1)))

private theorem source_product_data {n : ℕ} (r : Fin n → ℝ) :
    (∏ i, (X - C (r i) : ℝ[X])).Monic ∧
      (∏ i, (X - C (r i) : ℝ[X])).natDegree = n ∧
      IsRealRootedIn univ (∏ i, (X - C (r i) : ℝ[X])) := by
  have hm := monic_prod_X_sub_C r Finset.univ
  have hd : (∏ i, (X - C (r i) : ℝ[X])).natDegree = n := by simp
  refine ⟨hm, hd, ?_⟩
  apply IsRealRootedIn.univ_iff.mpr
  exact ⟨hm.ne_zero, Splits.prod (fun i _ => Splits.X_sub_C (r i))⟩

private theorem exists_bound_source_degree {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) (a b : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : Fin n → ℝ, (∀ i, r i ∈ Icc a b) →
      ∀ z ∈ (derivProductPowMap (X * (X + 1)) (betaCoeff β) g
        (∏ i, (X - C (r i)))).roots, |z| ≤ B := by
  classical
  let T := derivProductPowMap (X * (X + 1)) (betaCoeff β) g
  let P := fun r : Fin n → ℝ => ∏ i, (X - C (r i) : ℝ[X])
  let L := (derivProductPow (X * (X + 1)) (betaCoeff β) g n).leadingCoeff
  have hg0 : g ≠ 0 := fun h => hg (h ▸ natDegree_zero)
  have hL : L ≠ 0 := leadingCoeff_ne_zero.mpr
    (derivProductPow_ne_zero natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg0 n)
  have hTP (r : Fin n → ℝ) : (T (P r)).leadingCoeff = L ∧
      (T (P r)).natDegree = n * g.natDegree := by
    have hs := source_product_data r
    constructor
    · rw [leadingCoeff_derivProductPowMap_eq_mul natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hs.2.2, hs.1.leadingCoeff, one_mul, hs.2.1]
    · exact (natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
        (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
        (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hs.2.2).2.trans
          (congrArg (· * g.natDegree) hs.2.1)
  have hc (j : ℕ) : Continuous (fun r : Fin n → ℝ => (T (P r)).coeff j) := by
    have he (r : Fin n → ℝ) : (T (P r)).coeff j =
        ∑ k ∈ Finset.range (n + 1), (P r).coeff k *
          (derivProductPow (X * (X + 1)) (betaCoeff β) g k).coeff j := by
      change (basisTransform _ (P r)).coeff j = _
      rw [coeff_basisTransform, Polynomial.sum_over_range' _ (fun _ => zero_mul _) (n + 1)
        (by rw [(source_product_data r).2.1]; exact Nat.lt_succ_self _)]
    simp_rw [he]
    apply continuous_finsetSum
    intro k _
    exact (continuous_coeff_source_product Finset.univ k).mul continuous_const
  let Q := fun r => C L⁻¹ * T (P r)
  have hQ (r : Fin n → ℝ) : (Q r).Monic ∧ (Q r).natDegree = n * g.natDegree := by
    constructor
    · change (C L⁻¹ * T (P r)).leadingCoeff = 1
      rw [leadingCoeff_mul, leadingCoeff_C, (hTP r).1, inv_mul_cancel₀ hL]
    · rw [natDegree_C_mul (inv_ne_zero hL), (hTP r).2]
  have hQc (j : ℕ) : Continuous (fun r : Fin n → ℝ => (Q r).coeff j) := by
    simp only [Q, coeff_C_mul]
    exact continuous_const.mul (hc j)
  let s : Set (Fin n → ℝ) := Set.pi univ (fun _ => Icc a b)
  have hs : IsCompact s := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hgraph := Polynomial.isCompact_rootGraph hs
    (fun r _ => hQ r) (fun j _ => (hQc j).continuousOn)
  obtain ⟨B, hB⟩ := hgraph.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro r hr z hz
  have hrS : r ∈ s := fun i _ => hr i
  have hzQ : (Q r).IsRoot z := by
    have hzT : (T (P r)).IsRoot z :=
      (mem_roots (leadingCoeff_ne_zero.mp ((hTP r).1 ▸ hL))).mp hz
    change (T (P r)).eval z = 0 at hzT
    change (C L⁻¹ * T (P r)).eval z = 0
    rw [eval_mul, hzT, mul_zero]
  have hb := hB (r, z) (Polynomial.mem_rootGraph.mpr ⟨hrS, hzQ⟩)
  simpa only [Real.norm_eq_abs] using hb.trans (le_max_left B 0)

/-- The images of all monic source polynomials of bounded degree with roots in a fixed
compact interval have a common bound on the absolute values of their real roots.
This does not assume interval preservation by the map. -/
theorem exists_bound_roots_derivProductPowMap {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) (a b : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℝ[X], q.Monic → IsRealRootedIn (Icc a b) q →
      q.natDegree ≤ k → ∀ z ∈
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q).roots, |z| ≤ B := by
  classical
  choose B hB0 hB using fun n => exists_bound_source_degree hβ hg a b n
  refine ⟨∑ n ∈ Finset.range (k + 1), B n,
    Finset.sum_nonneg (fun n _ => hB0 n), ?_⟩
  intro q hqm hq hqk z hz
  let xs := q.roots.toList
  let r : Fin xs.length → ℝ := xs.get
  have hr (i : Fin xs.length) : r i ∈ Icc a b := by
    apply hq.mem_of_mem_roots
    simpa only [xs, Multiset.mem_toList] using List.get_mem xs i
  have he : (∏ i, (X - C (r i) : ℝ[X])) = q := by
    rw [← List.prod_ofFn]
    change (List.ofFn ((fun x : ℝ => X - C x) ∘ xs.get)).prod = q
    rw [← List.map_ofFn, List.ofFn_get]
    change (xs.map fun r => X - C r).prod = q
    have h := hq.splits.eq_prod_roots
    rw [hqm.leadingCoeff, C_1, one_mul] at h
    simpa only [xs, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList] using h.symm
  have hn : xs.length ≤ k := by
    simpa only [xs, Multiset.length_toList, ← hq.splits.natDegree_eq_card_roots] using hqk
  have hb := hB xs.length r hr z (by simpa only [he] using hz)
  exact hb.trans (Finset.single_le_sum (fun n _ => hB0 n) (Finset.mem_range.mpr (by lia)))

/-- Compact bounded-degree monic source families have a uniform weighted residual cost
relative to the generalized geometric reference, whenever their images split. -/
theorem exists_bound_residual_cost {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) (a b : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ[X], q.Monic → IsRealRootedIn (Icc a b) q →
      q.natDegree ≤ k →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q).Splits →
      (β + (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q).natDegree - 1) *
        rootDistance (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q)
          (generalizedGeometricPolynomial β
            (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q).natDegree) ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_roots_derivProductPowMap hβ hg a b k
  refine ⟨(β + k * g.natDegree) * (k * g.natDegree) * (2 * B + 2), by positivity, ?_⟩
  intro q hqm hq hqk hqs
  let r := derivProductPowMap (X * (X + 1)) (betaCoeff β) g q
  have hr := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hq
  change (β + r.natDegree - 1) *
    rootDistance r (generalizedGeometricPolynomial β r.natDegree) ≤ _
  by_cases hd0 : r.natDegree = 0
  · have hroots : r.roots = 0 := by rw [eq_C_of_natDegree_eq_zero hd0, roots_C]
    simp only [rootDistance, hroots, Multiset.sort_zero, List.zipWith_nil_left,
      List.sum_nil, mul_zero]
    positivity
  · have hloc : IsRealRootedIn (Icc (-B - 1) (B + 1)) r := by
      refine ⟨hr.1, hqs, fun z hz => ?_⟩
      have hzB := abs_le.mp (hB q hqm hq hqk z hz)
      exact ⟨by linarith [hzB.1], by linarith [hzB.2]⟩
    have hG := isRealRootedIn_generalizedGeometricPolynomial hβ r.natDegree
    have hGd : (generalizedGeometricPolynomial β r.natDegree).natDegree = r.natDegree := by
      rw [← betaTransform_X_pow, natDegree_betaTransform hβ (pow_ne_zero _ X_ne_zero),
        natDegree_X_pow]
    have hGloc : IsRealRootedIn (Icc (-B - 1) (B + 1))
        (generalizedGeometricPolynomial β r.natDegree) := hG.mono
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hdist := rootDistance_le_degree_mul_sub hloc hGloc hGd.symm
    have hdeg : (r.natDegree : ℝ) ≤ k * g.natDegree := by
      exact_mod_cast hr.2.trans_le (Nat.mul_le_mul_right g.natDegree hqk)
    have hpos : (1 : ℝ) ≤ r.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hweight : 0 ≤ β + r.natDegree - 1 := by linarith
    calc
      _ ≤ (β + r.natDegree - 1) * (r.natDegree * (2 * B + 2)) := by
        apply mul_le_mul_of_nonneg_left _ hweight
        nlinarith [hdist]
      _ ≤ (β + k * g.natDegree) * (k * g.natDegree) * (2 * B + 2) := by
        have hw : β + r.natDegree - 1 ≤ β + k * g.natDegree := by linarith
        have hm := mul_le_mul hw hdeg (Nat.cast_nonneg (α := ℝ) r.natDegree)
          (show 0 ≤ β + k * g.natDegree by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ 2 * B + 2 by positivity)]

end RealRooted
