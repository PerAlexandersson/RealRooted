module

import RealRooted.DerivativeProduct.Poisson
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.PoissonEndpointCharacters
import RealRooted.DerivativeProduct.PoissonEndpointSimplicity
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Basic
import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import RealRooted.Mathlib.Algebra.Polynomial.DerivativeMultiplicity
import RealRooted.RootLocation.DerivativeSigns
import Mathlib.Tactic

/-!
# Exact Poisson endpoint orders

Binomial inversion identifies the first nonzero endpoint derivative. Square tests exclude
its character level from the source set, including singleton sources of arbitrary order.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Finset Set

namespace RealRooted.Poisson

private theorem endpointCharacter_eq_eval_of_vanishing (κ : ℝ)
    {m j : ℕ} (hj : j < m) {g : ℝ[X]}
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval 0 = 0) :
    endpointCharacter κ j g = g.eval 0 := by
  rw [endpointCharacter, Finset.sum_range_succ']
  have hs : ∑ k ∈ range j, ((j.choose (k + 1) : ℝ) * κ ^ (k + 1) *
      ((derivative^[k + 1]) g).eval 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz (k + 1) (by lia) (by have := mem_range.mp hk; lia), mul_zero]
  simp only [hs, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Function.iterate_zero, id_eq]

private theorem endpointCharacter_eq_add_of_vanishing (κ : ℝ)
    {m : ℕ} (hm : 0 < m) {g : ℝ[X]}
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval 0 = 0) :
    endpointCharacter κ m g =
      g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [endpointCharacter, Finset.sum_range_succ, Finset.sum_range_succ']
  have hs : ∑ k ∈ range n, (((n + 1).choose (k + 1) : ℝ) * κ ^ (k + 1) *
      ((derivative^[k + 1]) g).eval 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz (k + 1) (by lia) (by have := mem_range.mp hk; lia), mul_zero]
  simp only [hs, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, Function.iterate_zero, id_eq]

/-- If the kernel is flat through order `m-1`, a source vanishing at its endpoint level
has zero derivatives below `m`, and its normalized `m`th derivative is evaluation at the
first new character level. -/
theorem eval_iterate_derivative_starCPowMap_of_vanishing {κ : ℝ} (hκ : 0 < κ) {m : ℕ} (hm : 0 < m)
    {g p : ℝ[X]} (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval 0 = 0)
    (hp : p.eval (g.eval 0) = 0) :
    (∀ k < m, ((derivative^[k])
      (starCPowMap κ g p)).eval 0 = 0) ∧
    κ ^ m * ((derivative^[m])
      (starCPowMap κ g p)).eval 0 =
      p.eval (g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0) := by
  constructor
  · intro k hk
    have h := eval_iterate_derivative_starCPowMap κ k g p
    have hsum : ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        p.eval (endpointCharacter κ j g) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [endpointCharacter_eq_eval_of_vanishing κ
        (by have := mem_range.mp hj; lia) hz, hp, mul_zero]
    rw [hsum] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k hκ.ne')
  · rw [eval_iterate_derivative_starCPowMap κ]
    rw [Finset.sum_eq_single m]
    · rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
        endpointCharacter_eq_add_of_vanishing κ hm hz]
    · intro j hj hjm
      rw [endpointCharacter_eq_eval_of_vanishing κ
        (by have := mem_range.mp hj; lia) hz, hp, mul_zero]
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (by lia)))


private theorem starC_self_derivative_nonneg {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ[X]} (hu : u ≠ 0) (hs : (starC κ u u).Splits) (m : ℕ) :
    0 ≤ ((derivative^[m]) (starC κ u u)).eval 0 := by
  have hw : (X : ℝ[X]).natDegree ≤ 2 := by simp
  have hloc := isRealRootedIn_of_splits_assocProduct_self hκ hw
    (by norm_num [coeff_X]) hu (by rw [← starC_eq_assocProduct]; exact hs)
  rw [← starC_eq_assocProduct] at hloc
  have hloc' : IsRealRootedIn (Iic 0) (starC κ u u) :=
    hloc.mono (by intro r hr; simpa using hr)
  have hLC : 0 < (starC κ u u).leadingCoeff := by
    rw [leadingCoeff_starC hu hu]
    exact mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hu)
  exact nonneg_of_mul_nonneg_right
    (hloc'.leadingCoeff_mul_eval_iterate_derivative_nonneg m) hLC

/-- Square tests force the first new Poisson character level to be at least as far from
every source value as the endpoint level. -/
theorem sq_sub_eval_le_sq_sub_character_of_self_tests {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {m : ℕ} (hm : 0 < m)
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval 0 = 0)
    {r : ℝ} (ht : (starC κ (g - C r) (g - C r)).Splits) :
    (g.eval 0 - r) ^ 2 ≤
      (g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0 - r) ^ 2 := by
  let p : ℝ[X] := (X - C r) ^ 2 - C ((g.eval 0 - r) ^ 2)
  have hp : p.eval (g.eval 0) = 0 := by simp [p]
  have h := (eval_iterate_derivative_starCPowMap_of_vanishing hκ hm hz hp).2
  have hmap : starCPowMap κ g p =
      starC κ (g - C r) (g - C r) - C ((g.eval 0 - r) ^ 2) := by
    dsimp only [p, starCPowMap]
    rw [map_sub, derivProductPowMap_C, derivProductPowMap_X_sub_C_pow (by simp),
      derivProductPow_succ, derivProductPow_one (by simp)]
    rfl
  rw [hmap, iterate_derivative_sub, iterate_derivative_C hm, sub_zero] at h
  have hgr : g - C r ≠ 0 := by
    intro hzero
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree hzero
  have hnonneg := mul_nonneg (pow_pos hκ m).le
    (starC_self_derivative_nonneg hκ hgr ht m)
  rw [h] at hnonneg
  simpa only [p, eval_sub, eval_pow, eval_C, eval_X, sub_nonneg] using hnonneg

/-- Under square tests, the first new Poisson character level is outside the source set. -/
theorem character_level_not_mem_of_starC_self_tests {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {m : ℕ} (hm : 0 < m)
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval 0 = 0)
    (hmne : ((derivative^[m]) g).eval 0 ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits) :
    g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0 ∉ J := by
  let δ := κ ^ m * ((derivative^[m]) g).eval 0
  have hδ : δ ≠ 0 := mul_ne_zero (pow_ne_zero m hκ.ne') hmne
  intro hb
  have h := sq_sub_eval_le_sq_sub_character_of_self_tests hκ hg hm hz (ht _ hb)
  change (g.eval 0 - (g.eval 0 + δ)) ^ 2 ≤
    (g.eval 0 + δ - (g.eval 0 + δ)) ^ 2 at h
  nlinarith [sq_pos_of_ne_zero hδ]

/-- Exact Poisson endpoint order under square tests, including singleton source sets.
No bound on source multiplicity and no image splitting hypothesis is imposed. -/
theorem rootMultiplicity_starCPowMap_eq_endpoint_order {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (starCPowMap κ g p).rootMultiplicity 0 =
      if p.eval (g.eval 0) = 0 then (g - C (g.eval 0)).rootMultiplicity 0 else 0 := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg (0 : ℝ)
  by_cases hpa : p.eval (g.eval 0) = 0
  · rw [ite_eq_left hpa]
    have hb := character_level_not_mem_of_starC_self_tests hκ hg hm hz hmne ht
    have hpb : p.eval (g.eval 0 + κ ^ (g - C (g.eval 0)).rootMultiplicity 0 *
        ((derivative^[(g - C (g.eval 0)).rootMultiplicity 0]) g).eval 0) ≠ 0 :=
      fun h ↦ hb (hp.mem_of_isRoot h)
    obtain ⟨hbelow, htop⟩ :=
      eval_iterate_derivative_starCPowMap_of_vanishing hκ hm hz hpa
    apply rootMultiplicity_eq_of_eval_iterate_derivative hbelow
    intro hzero
    rw [hzero, mul_zero] at htop
    exact hpb htop.symm
  · rw [ite_eq_right hpa]
    apply rootMultiplicity_eq_zero
    change (starCPowMap κ g p).eval 0 ≠ 0
    rw [starCPowMap, eval_derivProductPowMap_of_eval_eq_zero
      (by simp : (fun k : ℕ ↦ κ ^ k / (k.factorial : ℝ)) 0 = 1)
      (by simp : (X : ℝ[X]).eval 0 = 0)]
    exact hpa

/-- The first nonzero derivative in the Poisson order theorem is `κ⁻ᵐ p(b)`. -/
theorem eval_endpoint_order_starCPowMap {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpa : p.eval (g.eval 0) = 0) :
    let m := (g - C (g.eval 0)).rootMultiplicity 0
    let b := g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0
    ((derivative^[m]) (starCPowMap κ g p)).eval 0 = κ⁻¹ ^ m * p.eval b ∧ p.eval b ≠ 0 := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg (0 : ℝ)
  have hb := character_level_not_mem_of_starC_self_tests hκ hg hm hz hmne ht
  have h := (eval_iterate_derivative_starCPowMap_of_vanishing hκ hm hz hpa).2
  refine ⟨?_, fun hzero ↦ hb (hp.mem_of_isRoot hzero)⟩
  rw [← h]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow, one_mul]

/-- A Poisson endpoint kernel level of order at least two forces a nonempty square-test
source set to be the singleton endpoint level. -/
theorem source_eq_singleton_of_endpoint_order_ge_two {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits)
    (hm : 2 ≤ (g - C (g.eval 0)).rootMultiplicity 0) : J = {g.eval 0} := by
  apply source_eq_singleton_of_starC_self_tests hκ hg hJ ht
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity (by lia :
    1 < (g - C (g.eval 0)).rootMultiplicity 0)
  simpa only [Function.iterate_one, derivative_sub, derivative_C, sub_zero, IsRoot.def] using h

/-- Poisson square tests separate the first new character level from the closure of the
source set by at least half the distance from the endpoint level. -/
theorem infDist_character_level_closure_ge {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits) :
    let m := (g - C (g.eval 0)).rootMultiplicity 0
    let b := g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0
    0 < |b - g.eval 0| / 2 ∧
      |b - g.eval 0| / 2 ≤ Metric.infDist b (closure J) := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg (0 : ℝ)
  let m := (g - C (g.eval 0)).rootMultiplicity 0
  let b := g.eval 0 + κ ^ m * ((derivative^[m]) g).eval 0
  have hba : b - g.eval 0 ≠ 0 := by
    dsimp [b]
    rw [add_sub_cancel_left]
    exact mul_ne_zero (pow_ne_zero m hκ.ne') hmne
  have hbound : ∀ r ∈ J, |b - g.eval 0| / 2 ≤ |b - r| := by
    intro r hr
    have hsq := sq_sub_eval_le_sq_sub_character_of_self_tests hκ hg hm hz (ht r hr)
    have habs : |g.eval 0 - r| ≤ |b - r| := sq_le_sq.mp hsq
    have htriangle : |b - g.eval 0| ≤ |b - r| + |g.eval 0 - r| := by
      simpa only [abs_sub_comm] using abs_sub_le b r (g.eval 0)
    linarith
  have hclosed : IsClosed {r : ℝ | |b - g.eval 0| / 2 ≤ |b - r|} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).abs)
  have hclosure : closure J ⊆ {r : ℝ | |b - g.eval 0| / 2 ≤ |b - r|} :=
    closure_minimal hbound hclosed
  refine ⟨div_pos (abs_pos.mpr hba) (by norm_num), ?_⟩
  apply (Metric.le_infDist hJ.closure).mpr
  intro r hr
  change |b - g.eval 0| / 2 ≤ |b - r|
  exact hclosure hr

end RealRooted.Poisson
