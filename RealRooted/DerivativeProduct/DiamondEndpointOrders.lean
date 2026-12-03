module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.DiamondEndpointCharacters
import RealRooted.DerivativeProduct.DiamondEndpointSimplicity
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.DerivativeProduct.ProductPowerEndpointDerivatives
import RealRooted.RootLocation.DerivativeSigns
import RealRooted.DerivativeProduct.Basic
import RealRooted.Mathlib.Algebra.Polynomial.DerivativeMultiplicity
import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Exact generalized diamond endpoint orders

Binomial inversion identifies the first nonzero endpoint derivative. Square tests exclude
the corresponding character level from the source set, so that the output endpoint order
is exactly the order of the kernel level, independently of source multiplicity.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Finset Set

namespace RealRooted

private theorem betaEndpointCharacter_eq_eval_of_vanishing (β e ε : ℝ)
    {m j : ℕ} (hj : j < m) {g : ℝ[X]}
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0) :
    betaEndpointCharacter β e ε j g = g.eval e := by
  rw [betaEndpointCharacter, Finset.sum_range_succ']
  have hs : ∑ k ∈ range j, ((j.choose (k + 1) : ℝ) * ε ^ (k + 1) *
      ((derivative^[k + 1]) g).eval e / (ascPochhammer ℝ (k + 1)).eval β) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz (k + 1) (by lia) (by have := mem_range.mp hk; lia), mul_zero, zero_div]
  simp only [hs, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Function.iterate_zero, id_eq, ascPochhammer_zero, eval_one, div_one]

private theorem betaEndpointCharacter_eq_add_of_vanishing (β e ε : ℝ)
    {m : ℕ} (hm : 0 < m) {g : ℝ[X]}
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0) :
    betaEndpointCharacter β e ε m g =
      g.eval e + ε ^ m * ((derivative^[m]) g).eval e / (ascPochhammer ℝ m).eval β := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [betaEndpointCharacter, Finset.sum_range_succ, Finset.sum_range_succ']
  have hs : ∑ k ∈ range n, (((n + 1).choose (k + 1) : ℝ) * ε ^ (k + 1) *
      ((derivative^[k + 1]) g).eval e / (ascPochhammer ℝ (k + 1)).eval β) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [hz (k + 1) (by lia) (by have := mem_range.mp hk; lia), mul_zero, zero_div]
  simp only [hs, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, Function.iterate_zero, id_eq, ascPochhammer_zero, eval_one, div_one]

/-- If the kernel is flat through order `m-1`, a source vanishing at its endpoint level
has zero derivatives below `m`, and its normalized `m`th derivative is evaluation at the
first new character level. -/
theorem eval_iterate_derivative_betaProductPowMap_of_vanishing {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {m : ℕ} (hm : 0 < m)
    {g p : ℝ[X]} (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0)
    (hp : p.eval (g.eval e) = 0) :
    (∀ k < m, ((derivative^[k])
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)).eval e = 0) ∧
    ε ^ m * ((derivative^[m])
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)).eval e /
        (ascPochhammer ℝ m).eval β =
      p.eval (g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
        (ascPochhammer ℝ m).eval β) := by
  have hε : ε ≠ 0 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  constructor
  · intro k hk
    have h := eval_iterate_derivative_betaProductPowMap hβ he k g p
    have hsum : ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        p.eval (betaEndpointCharacter β e ε j g) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [betaEndpointCharacter_eq_eval_of_vanishing β e ε
        (by have := mem_range.mp hj; lia) hz, hp, mul_zero]
    rw [hsum] at h
    have hmul := (div_eq_zero_iff.mp h).resolve_right (ascPochhammer_pos k β hβ).ne'
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hε)
  · rw [eval_iterate_derivative_betaProductPowMap hβ he]
    rw [Finset.sum_eq_single m]
    · rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
        betaEndpointCharacter_eq_add_of_vanishing β e ε hm hz]
    · intro j hj hjm
      rw [betaEndpointCharacter_eq_eval_of_vanishing β e ε
        (by have := mem_range.mp hj; lia) hz, hp, mul_zero]
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (by lia)))

private theorem betaProduct_self_oriented_derivative_nonneg {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {u : ℝ[X]} (hu : u ≠ 0)
    (hs : (betaProduct β u u).Splits) (m : ℕ) :
    0 ≤ ε ^ m * ((derivative^[m]) (betaProduct β u u)).eval e := by
  have hloc := isRealRootedIn_betaProduct_self_of_splits hβ hu hs
  have hA : 0 ≤ (X * (X + 1) : ℝ[X]).coeff 2 := by
    rw [coeff_two_X_mul_X_add_one]
    exact zero_le_one
  have hLC : 0 < (betaProduct β u u).leadingCoeff := by
    rw [betaProduct, leadingCoeff_derivProduct natDegree_X_mul_X_add_one_le hA
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hu hu]
    exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hu))
      (lt_of_lt_of_le zero_lt_one (one_le_derivProductLeadingFactor hA
        (betaCoeff_zero β) (betaCoeff_nonneg hβ) _ _))
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := (hloc.mono fun _ hr ↦ hr.2).leadingCoeff_mul_eval_iterate_derivative_nonneg m
    simpa only [one_pow, one_mul] using nonneg_of_mul_nonneg_right h hLC
  · have h := (hloc.mono fun _ hr ↦ hr.1).negOnePow_mul_eval_iterate_derivative_nonneg m
    have hd : (betaProduct β u u).natDegree = 2 * u.natDegree := by
      rw [betaProduct, natDegree_derivProduct natDegree_X_mul_X_add_one_le hA
        (betaCoeff_zero β) (betaCoeff_nonneg hβ) hu hu]
      ring
    have hsign : (-1 : ℝ) ^ ((betaProduct β u u).natDegree + m) = (-1) ^ m := by
      rw [hd, pow_add, pow_mul]
      norm_num
    rw [hsign] at h
    have hmul : 0 ≤ (betaProduct β u u).leadingCoeff *
        ((-1 : ℝ) ^ m * ((derivative^[m]) (betaProduct β u u)).eval (-1)) := by
      nlinarith only [h]
    exact nonneg_of_mul_nonneg_right hmul hLC

/-- The first new endpoint character level satisfies the square-test inequality at every
source value, even when the kernel is flat to arbitrary positive order. -/
theorem sq_sub_eval_le_sq_sub_character_of_self_tests {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {m : ℕ} (hm : 0 < m)
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0)
    {r : ℝ} (ht : (betaProduct β (g - C r) (g - C r)).Splits) :
    (g.eval e - r) ^ 2 ≤
      (g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
        (ascPochhammer ℝ m).eval β - r) ^ 2 := by
  let p : ℝ[X] := (X - C r) ^ 2 - C ((g.eval e - r) ^ 2)
  have hp : p.eval (g.eval e) = 0 := by simp [p]
  have h := (eval_iterate_derivative_betaProductPowMap_of_vanishing hβ he hm hz hp).2
  have hmap : derivProductPowMap (X * (X + 1)) (betaCoeff β) g p =
      betaProduct β (g - C r) (g - C r) - C ((g.eval e - r) ^ 2) := by
    dsimp only [p]
    rw [map_sub, derivProductPowMap_C,
      derivProductPowMap_X_sub_C_pow (betaCoeff_zero β), derivProductPow_succ,
      derivProductPow_one (betaCoeff_zero β)]
    rfl
  rw [hmap, iterate_derivative_sub, iterate_derivative_C hm, sub_zero] at h
  have hgr : g - C r ≠ 0 := by
    intro hzero
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree hzero
  have hnonneg := div_nonneg (betaProduct_self_oriented_derivative_nonneg hβ he hgr ht m)
    (ascPochhammer_pos m β hβ).le
  rw [h] at hnonneg
  simpa only [p, eval_sub, eval_pow, eval_C, eval_X, sub_nonneg] using hnonneg

/-- At the first new character level, square tests exclude every source root. -/
theorem character_level_not_mem_of_betaProduct_self_tests {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {m : ℕ} (hm : 0 < m)
    (hz : ∀ k, 0 < k → k < m → ((derivative^[k]) g).eval e = 0)
    (hmne : ((derivative^[m]) g).eval e ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) :
    g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
      (ascPochhammer ℝ m).eval β ∉ J := by
  let δ := ε ^ m * ((derivative^[m]) g).eval e / (ascPochhammer ℝ m).eval β
  have hε : ε ≠ 0 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hδ : δ ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero m hε) hmne)
    (ascPochhammer_pos m β hβ).ne'
  intro hb
  have h := sq_sub_eval_le_sq_sub_character_of_self_tests hβ he hg hm hz (ht _ hb)
  change (g.eval e - (g.eval e + δ)) ^ 2 ≤
    (g.eval e + δ - (g.eval e + δ)) ^ 2 at h
  nlinarith [sq_pos_of_ne_zero hδ]

/-- Exact endpoint orders under square tests, including singleton source sets and kernels
of arbitrary endpoint order. Source multiplicities and image splitting are unrestricted. -/
theorem rootMultiplicity_betaProductPowMap_eq_endpoint_order {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).rootMultiplicity e =
      if p.eval (g.eval e) = 0 then (g - C (g.eval e)).rootMultiplicity e else 0 := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg e
  have hw : (X * (X + 1) : ℝ[X]).eval e = 0 := by
    rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  by_cases hpa : p.eval (g.eval e) = 0
  · rw [ite_eq_left hpa]
    have hb := character_level_not_mem_of_betaProduct_self_tests hβ he hg hm hz hmne ht
    have hpb : p.eval (g.eval e + ε ^ (g - C (g.eval e)).rootMultiplicity e *
        ((derivative^[(g - C (g.eval e)).rootMultiplicity e]) g).eval e /
          (ascPochhammer ℝ ((g - C (g.eval e)).rootMultiplicity e)).eval β) ≠ 0 :=
      fun h ↦ hb (hp.mem_of_isRoot h)
    obtain ⟨hbelow, htop⟩ :=
      eval_iterate_derivative_betaProductPowMap_of_vanishing hβ he hm hz hpa
    apply rootMultiplicity_eq_of_eval_iterate_derivative hbelow
    intro hzero
    rw [hzero, mul_zero, zero_div] at htop
    exact hpb htop.symm
  · rw [ite_eq_right hpa]
    apply rootMultiplicity_eq_zero
    simpa only [IsRoot.def, eval_derivProductPowMap_of_eval_eq_zero (betaCoeff_zero β) hw]
      using hpa

/-- The first new endpoint character is separated from the closure of the source set by
at least half its distance from the endpoint level. -/
theorem infDist_character_level_closure_ge {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) :
    let m := (g - C (g.eval e)).rootMultiplicity e
    let b := g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
      (ascPochhammer ℝ m).eval β
    0 < |b - g.eval e| / 2 ∧
      |b - g.eval e| / 2 ≤ Metric.infDist b (closure J) := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg e
  let m := (g - C (g.eval e)).rootMultiplicity e
  let b := g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
    (ascPochhammer ℝ m).eval β
  have hε : ε ≠ 0 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hba : b - g.eval e ≠ 0 := by
    dsimp [b]
    rw [add_sub_cancel_left]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero m hε) hmne)
      (ascPochhammer_pos m β hβ).ne'
  have hbound : ∀ r ∈ J, |b - g.eval e| / 2 ≤ |b - r| := by
    intro r hr
    have hsq := sq_sub_eval_le_sq_sub_character_of_self_tests hβ he hg hm hz (ht r hr)
    have habs : |g.eval e - r| ≤ |b - r| := (sq_le_sq).mp hsq
    have htriangle : |b - g.eval e| ≤ |b - r| + |g.eval e - r| := by
      simpa only [abs_sub_comm] using abs_sub_le b r (g.eval e)
    linarith
  have hclosed : IsClosed {r : ℝ | |b - g.eval e| / 2 ≤ |b - r|} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).abs)
  have hclosure : closure J ⊆ {r : ℝ | |b - g.eval e| / 2 ≤ |b - r|} :=
    closure_minimal hbound hclosed
  refine ⟨div_pos (abs_pos.mpr hba) (by norm_num), ?_⟩
  apply (Metric.le_infDist hJ.closure).mpr
  intro r hr
  change |b - g.eval e| / 2 ≤ |b - r|
  exact hclosure hr

/-- The first nonzero endpoint derivative has the exact unnormalized value in the
square-test order theorem. -/
theorem eval_endpoint_order_betaProductPowMap {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) (hpa : p.eval (g.eval e) = 0) :
    let m := (g - C (g.eval e)).rootMultiplicity e
    let b := g.eval e + ε ^ m * ((derivative^[m]) g).eval e /
      (ascPochhammer ℝ m).eval β
    ε ^ m * ((derivative^[m])
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)).eval e =
        (ascPochhammer ℝ m).eval β * p.eval b ∧ p.eval b ≠ 0 := by
  obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hg e
  have hb := character_level_not_mem_of_betaProduct_self_tests hβ he hg hm hz hmne ht
  have h := (eval_iterate_derivative_betaProductPowMap_of_vanishing hβ he hm hz hpa).2
  refine ⟨?_, fun hzero ↦ hb (hp.mem_of_isRoot hzero)⟩
  exact (div_eq_iff (ascPochhammer_pos _ β hβ).ne').mp h |>.trans (mul_comm _ _)

/-- An endpoint kernel level of order at least two forces the whole nonempty source set
to be the singleton endpoint level. -/
theorem source_eq_singleton_of_endpoint_order_ge_two {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits)
    (hm : 2 ≤ (g - C (g.eval e)).rootMultiplicity e) : J = {g.eval e} := by
  apply source_eq_singleton_of_betaProduct_self_tests hβ hg hJ ht he
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity (by lia :
    1 < (g - C (g.eval e)).rootMultiplicity e)
  simpa only [Function.iterate_one, derivative_sub, derivative_C, sub_zero, IsRoot.def] using h

/-- Endpoint multiplicities of all product powers of a tested level are independent of
the power, so sequence proofs need only evaluate the level at the endpoint. -/
theorem rootMultiplicity_betaProductPow_level {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits)
    {r : ℝ} (hr : r ∈ J) {n : ℕ} (hn : 0 < n) :
    (derivProductPow (X * (X + 1)) (betaCoeff β) (g - C r) n).rootMultiplicity e =
      if g.eval e = r then (g - C (g.eval e)).rootMultiplicity e else 0 := by
  have h := rootMultiplicity_betaProductPowMap_eq_endpoint_order hβ he hg ht
    ((IsRealRootedIn.X_sub_C hr).pow n)
  simpa only [derivProductPowMap_X_sub_C_pow (betaCoeff_zero β), eval_pow, eval_sub,
    eval_X, eval_C, pow_eq_zero_iff hn.ne', sub_eq_zero] using h

end RealRooted
