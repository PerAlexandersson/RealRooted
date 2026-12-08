module

public import Mathlib.Analysis.Real.Sqrt
public import RealRooted.DerivativeProduct.Associative
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.DiamondEndpointSimplicity
import RealRooted.DerivativeProduct.DiamondSquareMultiplicity
import RealRooted.DerivativeProduct.ProductPowerEndpointDerivatives
import RealRooted.DerivativeProduct.ProductPowerEvaluation

/-!
# Necessary endpoint bounds from generalized diamond square tests

The logarithmic derivative on the diamond interval gives the sharp quadratic source
bound. Equality at a positive endpoint value would put every square root at the opposite
endpoint, contradicting the exact self-product endpoint multiplicity.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Set

namespace RealRooted

private theorem betaProduct_self_exists_root_ne_opposite {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {u : ℝ[X]} (hd : u.natDegree ≠ 0)
    (hs : (betaProduct β u u).Splits) :
    ∃ r ∈ (betaProduct β u u).roots, r ≠ e - ε := by
  have hu : u ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  have hN : (betaProduct β u u).natDegree = 2 * u.natDegree := by
    rw [betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hu hu]
    ring
  have hc : e - ε = 0 ∧ -ε = 1 ∨ e - ε = -1 ∧ -ε = -1 := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hmult := rootMultiplicity_betaProduct_self_endpoint hβ hc hu
  have hbound : u.rootMultiplicity (e - ε) ≤ u.natDegree := by
    have h := Polynomial.natDegree_le_of_dvd (u.pow_rootMultiplicity_dvd (e - ε)) hu
    simpa only [natDegree_pow, natDegree_X_sub_C, mul_one] using h
  by_contra! h
  have hcount : (betaProduct β u u).roots.count (e - ε) =
      (betaProduct β u u).roots.card :=
    Multiset.count_eq_card.mpr (fun r hr ↦ (h r hr).symm)
  rw [count_roots, ← hs.natDegree_eq_card_roots, hmult, hN] at hcount
  lia

private theorem betaProduct_self_eval_derivative_strict {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {u : ℝ[X]} (hd : u.natDegree ≠ 0)
    (hs : (betaProduct β u u).Splits) (hv : 0 < (betaProduct β u u).eval e) :
    (betaProduct β u u).natDegree * (betaProduct β u u).eval e <
      ε * (betaProduct β u u).derivative.eval e := by
  let q := betaProduct β u u
  have hu : u ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  have hloc := isRealRootedIn_betaProduct_self_of_splits hβ hu hs
  have hε : ε ^ 2 = 1 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hdist (r : ℝ) (hr : r ∈ q.roots) : 0 < ε * (e - r) ∧ ε * (e - r) ≤ 1 := by
    have hrr := hloc.mem_of_mem_roots hr
    have hne : r ≠ e := by
      intro h
      subst r
      exact hv.ne' ((mem_roots hloc.ne_zero).mp hr)
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hlt : r < 0 := lt_of_le_of_ne hrr.2 hne
      simp only [one_mul, zero_sub]
      constructor <;> linarith [hrr.1, hlt]
    · have hlt : (-1 : ℝ) < r := lt_of_le_of_ne hrr.1 (Ne.symm hne)
      simp only [neg_mul, one_mul]
      constructor <;> linarith [hlt, hrr.2]
  have hterm (r : ℝ) (hr : r ∈ q.roots) : 1 ≤ 1 / (ε * (e - r)) :=
    (one_le_div (hdist r hr).1).mpr (hdist r hr).2
  obtain ⟨r, hr, hro⟩ := betaProduct_self_exists_root_ne_opposite hβ he hd hs
  have hstrict : 1 < 1 / (ε * (e - r)) := by
    apply (one_lt_div (hdist r hr).1).mpr
    apply lt_of_le_of_ne (hdist r hr).2
    intro h
    apply hro
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  have hsum : (q.natDegree : ℝ) < (q.roots.map fun r ↦ 1 / (ε * (e - r))).sum := by
    have h := Multiset.sum_lt_sum (s := q.roots) hterm ⟨r, hr, hstrict⟩
    rw [show q.natDegree = q.roots.card from hs.natDegree_eq_card_roots]
    simpa only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] using h
  have heq (r : ℝ) : 1 / (ε * (e - r)) = ε * (1 / (e - r)) := by
    have hinv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by nlinarith only [hε])
    simp only [one_div, mul_inv, hinv]
  simp_rw [heq] at hsum
  rw [Multiset.sum_map_mul_left] at hsum
  rw [hs.eval_derivative_eq_eval_mul_sum hv.ne']
  nlinarith [mul_lt_mul_of_pos_right hsum hv]

/-- The necessary quadratic endpoint source bound is strict when the oriented kernel
first derivative is nonzero. -/
theorem endpoint_bound_of_betaProduct_self_test {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {r : ℝ}
    (ht : (betaProduct β (g - C r) (g - C r)).Splits)
    (hder : g.derivative.eval e ≠ 0) :
    2 * g.natDegree * (g.eval e - r) ^ 2 <
      2 * (ε * g.derivative.eval e) * (g.eval e - r) +
        (ε * g.derivative.eval e) ^ 2 / β := by
  have hgr : g - C r ≠ 0 := by
    intro h
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h
  have hw : (X * (X + 1) : ℝ[X]).eval e = 0 := by
    rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hw' : (X * (X + 1) : ℝ[X]).derivative.eval e = ε := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [derivative_mul]
  have hε : ε ^ 2 = 1 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  by_cases hv : g.eval e = r
  · rw [hv, sub_self]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero,
      zero_add]
    apply div_pos _ hβ
    exact sq_pos_of_ne_zero (mul_ne_zero (by intro h; rw [h] at hε; norm_num at hε) hder)
  · have hpos : 0 < (betaProduct β (g - C r) (g - C r)).eval e := by
      rw [betaProduct, eval_derivProduct_of_eval_eq_zero hw, betaCoeff_zero,
        one_mul, eval_sub, eval_C]
      exact mul_self_pos.mpr (sub_ne_zero.mpr hv)
    have h := betaProduct_self_eval_derivative_strict hβ he
      (by rwa [natDegree_sub_C]) ht hpos
    rw [betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hgr hgr, natDegree_sub_C,
      eval_derivProduct_of_eval_eq_zero hw, betaCoeff_zero,
      eval_derivative_derivProduct_of_eval_eq_zero hw, betaCoeff_zero,
      betaCoeff_one, hw'] at h
    simp only [derivative_sub, derivative_C, sub_zero, eval_sub, eval_C, one_mul] at h
    have heq : ε * (g.derivative.eval e * (g.eval e - r) +
        (g.eval e - r) * g.derivative.eval e +
        β⁻¹ * ε * g.derivative.eval e * g.derivative.eval e) =
      2 * (ε * g.derivative.eval e) * (g.eval e - r) +
        (ε * g.derivative.eval e) ^ 2 / β := by ring
    rw [heq] at h
    convert h using 1
    push_cast
    ring

/-- The non-strict quadratic endpoint source bound holds for every square test, including
zero kernel derivative and zero endpoint value. -/
theorem endpoint_bound_le_of_betaProduct_self_test {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {r : ℝ}
    (ht : (betaProduct β (g - C r) (g - C r)).Splits) :
    2 * g.natDegree * (g.eval e - r) ^ 2 ≤
      2 * (ε * g.derivative.eval e) * (g.eval e - r) +
        (ε * g.derivative.eval e) ^ 2 / β := by
  by_cases hder : g.derivative.eval e = 0
  · have hs : ({r} : Set ℝ) = {g.eval e} :=
      source_eq_singleton_of_betaProduct_self_tests hβ hg (Set.singleton_nonempty r)
        (by intro s hs; rw [mem_singleton_iff.mp hs]; exact ht) he hder
    have hr : r = g.eval e := singleton_injective hs
    simp only [hr, sub_self, hder, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_div, add_zero, le_refl]
  · exact (endpoint_bound_of_betaProduct_self_test hβ he hg ht hder).le

/-- The strict endpoint bound written as the explicit open source interval. -/
theorem abs_source_sub_endpoint_lt_of_self_test {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {r : ℝ}
    (ht : (betaProduct β (g - C r) (g - C r)).Splits)
    (hder : g.derivative.eval e ≠ 0) :
    |r - g.eval e + (ε * g.derivative.eval e) / (2 * g.natDegree)| <
      |ε * g.derivative.eval e| / (2 * g.natDegree) *
        Real.sqrt (1 + 2 * g.natDegree / β) := by
  let d : ℝ := g.natDegree
  let h := ε * g.derivative.eval e
  have hd : 0 < d := by
    change 0 < (g.natDegree : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero hg
  have h2d : 0 < 2 * d := by positivity
  have hrad : 0 ≤ 1 + 2 * d / β := by positivity
  have hbound := endpoint_bound_of_betaProduct_self_test hβ he hg ht hder
  change 2 * d * (g.eval e - r) ^ 2 < 2 * h * (g.eval e - r) + h ^ 2 / β at hbound
  have hscaled : (2 * d * (r - g.eval e) + h) ^ 2 < h ^ 2 * (1 + 2 * d / β) := by
    have hmul := mul_lt_mul_of_pos_left hbound h2d
    simp only [div_eq_mul_inv] at hmul ⊢
    nlinarith only [hmul]
  have hsqrt : |2 * d * (r - g.eval e) + h| < |h| * Real.sqrt (1 + 2 * d / β) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, sq_abs, Real.sq_sqrt hrad]
    exact hscaled
  have hidentity : |r - g.eval e + h / (2 * d)| =
      |2 * d * (r - g.eval e) + h| / (2 * d) := by
    calc
      _ = |(2 * d * (r - g.eval e) + h) / (2 * d)| := by
        congr 1
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos h2d]
  change |r - g.eval e + h / (2 * d)| < |h| / (2 * d) * Real.sqrt (1 + 2 * d / β)
  rw [hidentity, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right hsqrt h2d

end RealRooted
