module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.EndpointSquareTests
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerEndpointDerivatives
import RealRooted.DerivativeProduct.IntervalClosure
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Generalized diamond endpoint simplicity from squared linear inputs

Testing `(g-r) *_β (g-r)` on any source set with two distinct values forces both endpoint
kernel derivatives to be nonzero. Every rooted source then has endpoint multiplicity zero
or one according to its value at `g(e)`, regardless of source multiplicity. No image
real-rootedness assumption is used.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Set

namespace RealRooted

/-- A split generalized diamond self-product is rooted in the diamond interval. -/
theorem isRealRootedIn_betaProduct_self_of_splits {β : ℝ} (hβ : 0 < β)
    {u : ℝ[X]} (hu : u ≠ 0) (hs : (betaProduct β u u).Splits) :
    IsRealRootedIn (Icc (-1) 0) (betaProduct β u u) := by
  have hcoeff : assocCoeff β⁻¹ 1 = betaCoeff β := by
    funext k
    rw [assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]
  have heq : assocProduct β⁻¹ (X * (X + 1)) u u = betaProduct β u u := by
    rw [assocProduct, coeff_two_X_mul_X_add_one, hcoeff]
    rfl
  have h := isRealRootedIn_of_splits_assocProduct_self (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    hu (heq ▸ hs)
  rwa [heq, setOf_eval_X_mul_X_add_one_nonpos] at h

private theorem diamond_endpoint_data {e ε : ℝ}
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) :
    (X * (X + 1) : ℝ[X]).eval e = 0 ∧
      (X * (X + 1) : ℝ[X]).derivative.eval e = ε ∧ ε ^ 2 = 1 ∧ ε ≠ 0 ∧
        Icc (-1 : ℝ) 0 ⊆ {r | 0 ≤ ε * (e - r)} := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by simp, by simp, by norm_num, one_ne_zero, ?_⟩
    intro r hr
    simp only [mem_ofPred_eq, one_mul, zero_sub]
    linarith [hr.2]
  · refine ⟨by norm_num, by norm_num [derivative_mul], by norm_num, by norm_num, ?_⟩
    intro r hr
    simp only [mem_ofPred_eq, neg_mul, one_mul]
    linarith [hr.1]

/-- The oriented first derivative formula at either generalized diamond endpoint. -/
theorem eval_derivative_betaProductPowMap {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) (g p : ℝ[X]) :
    ε * (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).derivative.eval e =
      β * (p.eval (g.eval e + ε * g.derivative.eval e / β) - p.eval (g.eval e)) := by
  obtain ⟨hw, hw', _, _, _⟩ := diamond_endpoint_data he
  have h := eval_derivative_derivProductPowMap (betaCoeff_zero β) hw g p
  rw [betaCoeff_one, hw'] at h
  have hb : β⁻¹ * ε * g.derivative.eval e = ε * g.derivative.eval e / β := by ring
  rw [hb] at h
  calc
    _ = β * (β⁻¹ * ε *
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).derivative.eval e) := by
      field_simp
    _ = _ := congrArg (β * ·) h

private theorem diamond_self_test_data {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {e ε : ℝ}
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {J : Set ℝ}
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) :
    (∀ r ∈ J, IsRealRootedIn {x | 0 ≤ ε * (e - x)}
      (derivProduct (X * (X + 1)) (betaCoeff β) (g - C r) (g - C r))) ∧
    (∀ r ∈ J, (derivProduct (X * (X + 1)) (betaCoeff β)
      (g - C r) (g - C r)).natDegree ≠ 0) := by
  have hgr (r : ℝ) : g - C r ≠ 0 := by
    intro h
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h
  constructor
  · intro r hr
    exact (isRealRootedIn_betaProduct_self_of_splits hβ (hgr r) (ht r hr)).mono
      (diamond_endpoint_data he).2.2.2.2
  · intro r _
    rw [natDegree_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) (hgr r) (hgr r), natDegree_sub_C]
    lia

/-- Two distinct source values whose squared linear images split force a nonzero kernel
first derivative at either endpoint. Connectedness of the source set is unnecessary. -/
theorem eval_derivative_ne_zero_of_betaProduct_self_tests {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nontrivial)
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) {e ε : ℝ}
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) : g.derivative.eval e ≠ 0 := by
  obtain ⟨r, hr, hra⟩ := hJ.exists_ne (g.eval e)
  obtain ⟨hloc, hd⟩ := diamond_self_test_data hβ hg he ht
  exact eval_derivative_ne_zero_of_self_test (betaCoeff_zero β)
    (diamond_endpoint_data he).1 (diamond_endpoint_data he).2.2.2.1 hra (hloc r hr) (hd r hr)

/-- Under squared-linear tests on any source set with two distinct values, the exact
endpoint multiplicity of every rooted source image is zero or one, independently of
source multiplicity. The image is not assumed to be real-rooted. -/
theorem rootMultiplicity_betaProductPowMap_of_self_tests {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nontrivial)
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) {e ε : ℝ}
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).rootMultiplicity e =
      if p.eval (g.eval e) = 0 then 1 else 0 := by
  obtain ⟨hw, hw', hs, hn, _⟩ := diamond_endpoint_data he
  obtain ⟨hloc, hd⟩ := diamond_self_test_data hβ hg he ht
  apply rootMultiplicity_derivProductPowMap_of_self_tests (betaCoeff_zero β) hw hn ?_
    (hg := eval_derivative_ne_zero_of_betaProduct_self_tests hβ hg hJ ht he)
    (ht := hloc) (hd := hd) hp
  rw [betaCoeff_one, hw']
  have h : ε * (β⁻¹ * ε) = β⁻¹ := by
    calc
      _ = β⁻¹ * ε ^ 2 := by ring
      _ = _ := by rw [hs, mul_one]
  rw [h]
  exact inv_pos.mpr hβ

/-- A zero endpoint kernel derivative forces every nonempty source set satisfying the
square tests to be the singleton endpoint level. -/
theorem source_eq_singleton_of_betaProduct_self_tests {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits) {e ε : ℝ}
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) (hzero : g.derivative.eval e = 0) :
    J = {g.eval e} := by
  obtain ⟨hloc, hd⟩ := diamond_self_test_data hβ hg he ht
  have hall (r : ℝ) (hr : r ∈ J) : r = g.eval e := by
    by_contra hra
    exact eval_derivative_ne_zero_of_self_test (betaCoeff_zero β)
      (diamond_endpoint_data he).1 (diamond_endpoint_data he).2.2.2.1
      hra (hloc r hr) (hd r hr) hzero
  obtain ⟨r, hr⟩ := hJ
  have haJ : g.eval e ∈ J := hall r hr ▸ hr
  ext r
  simp only [mem_singleton_iff]
  exact ⟨hall r, fun h ↦ h ▸ haJ⟩

end RealRooted
