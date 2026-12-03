module

import RealRooted.DerivativeProduct.Poisson
public import RealRooted.DerivativeProduct.PoissonPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.EndpointSquareTests
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.ProductPowerEndpointDerivatives
import RealRooted.BorceaBranden.Applications.PoissonStarTransport
import Mathlib.Tactic

/-!
# Poisson endpoint simplicity from squared linear inputs

For positive step `κ`, square tests on any source set with two distinct values force
`g'(0) ≠ 0`. The endpoint multiplicity of every rooted source image is determined by
its value at `g(0)` and is at most one, without an image splitting hypothesis.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial Set

namespace RealRooted.Poisson

/-- The first Poisson endpoint derivative is a divided difference of source values. -/
theorem eval_derivative_starCPowMap (κ : ℝ) (g p : ℝ[X]) :
    κ * (starCPowMap κ g p).derivative.eval 0 =
      p.eval (g.eval 0 + κ * g.derivative.eval 0) - p.eval (g.eval 0) := by
  simpa only [starCPowMap, derivative_X, eval_one, mul_one, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one] using
    eval_derivative_derivProductPowMap (w := (X : ℝ[X]))
      (c := fun k ↦ κ ^ k / (k.factorial : ℝ)) (by simp) (by simp) g p

private theorem poisson_self_test_data {κ : ℝ} (hκ : 0 < κ) {g : ℝ[X]}
    (hg : g.natDegree ≠ 0) {J : Set ℝ}
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits) :
    (∀ r ∈ J, IsRealRootedIn {x | 0 ≤ (1 : ℝ) * (0 - x)}
      (derivProduct X (fun k ↦ κ ^ k / (k.factorial : ℝ)) (g - C r) (g - C r))) ∧
    (∀ r ∈ J, (derivProduct X (fun k ↦ κ ^ k / (k.factorial : ℝ))
      (g - C r) (g - C r)).natDegree ≠ 0) := by
  have hw : (X : ℝ[X]).natDegree ≤ 2 := by simp
  have hgr (r : ℝ) : g - C r ≠ 0 := by
    intro h
    apply hg
    simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h
  constructor
  · intro r hr
    have hs : (assocProduct κ X (g - C r) (g - C r)).Splits := by
      rw [← starC_eq_assocProduct]
      exact ht r hr
    have h := isRealRootedIn_of_splits_assocProduct_self hκ hw (by norm_num [coeff_X]) (hgr r) hs
    rw [← starC_eq_assocProduct, starC_eq_derivProduct] at h
    exact h.mono (by intro x hx; simpa using hx)
  · intro r _
    rw [natDegree_derivProduct hw (by norm_num [coeff_X]) (by simp)
      (fun k ↦ by positivity) (hgr r) (hgr r), natDegree_sub_C]
    lia

/-- Two distinct squared-linear tests force the Poisson kernel derivative at zero to be
nonzero, for arbitrary source sets. -/
theorem eval_derivative_ne_zero_of_starC_self_tests {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nontrivial)
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits) :
    g.derivative.eval 0 ≠ 0 := by
  obtain ⟨r, hr, hra⟩ := hJ.exists_ne (g.eval 0)
  obtain ⟨hloc, hd⟩ := poisson_self_test_data hκ hg ht
  exact eval_derivative_ne_zero_of_self_test (by simp) (by simp) one_ne_zero
    hra (hloc r hr) (hd r hr)

/-- Square tests alone imply exact endpoint multiplicity zero or one for every Poisson
power-map image from a source set with two distinct values, including repeated sources. -/
theorem rootMultiplicity_starCPowMap_of_self_tests {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nontrivial)
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    (starCPowMap κ g p).rootMultiplicity 0 = if p.eval (g.eval 0) = 0 then 1 else 0 := by
  obtain ⟨hloc, hd⟩ := poisson_self_test_data hκ hg ht
  apply rootMultiplicity_derivProductPowMap_of_self_tests (by simp) (by simp) one_ne_zero ?_
    (eval_derivative_ne_zero_of_starC_self_tests hκ hg hJ ht) hloc hd hp
  simpa using hκ

/-- A zero Poisson endpoint kernel derivative forces a nonempty square-test source to be
the singleton endpoint level. -/
theorem source_eq_singleton_of_starC_self_tests {κ : ℝ} (hκ : 0 < κ)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.Nonempty)
    (ht : ∀ r ∈ J, (starC κ (g - C r) (g - C r)).Splits)
    (hzero : g.derivative.eval 0 = 0) : J = {g.eval 0} := by
  obtain ⟨hloc, hd⟩ := poisson_self_test_data hκ hg ht
  have hall (r : ℝ) (hr : r ∈ J) : r = g.eval 0 := by
    by_contra hra
    exact eval_derivative_ne_zero_of_self_test (by simp) (by simp) one_ne_zero
      hra (hloc r hr) (hd r hr) hzero
  obtain ⟨r, hr⟩ := hJ
  have haJ : g.eval 0 ∈ J := hall r hr ▸ hr
  ext r
  simp only [mem_singleton_iff]
  exact ⟨hall r, fun h ↦ h ▸ haJ⟩

end RealRooted.Poisson
