module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerIntervals
import RealRooted.DerivativeProduct.ProductPowerCriticalPoints
import RealRooted.DerivativeProduct.ProductPowerNegation
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.QuadraticSquareRootSum
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Every quadratic kernel for generalized diamond with `β ≥ 1`

If both endpoint levels lie in the interior of the source interval, the endpoint
self-square tests force the critical point into `[-1,0]`. Otherwise the endpoint-value
refinement already gives degree two. Negation handles negative leading coefficients.

Source: unpublished manuscript,
[RealRooted #2372](https://github.com/PerAlexandersson/RealRooted/issues/2372),
quadratic-kernel refinement, including ordinary diamond at `β = 1`.
-/

public section

open Polynomial Set

namespace RealRooted

private theorem betaProductPowMap_criterion_of_pos {β : ℝ} (hβ : 1 ≤ β)
    {g : ℝ[X]} (hd : g.natDegree = 2) (hg : 0 < g.coeff 2)
    {J : Set ℝ} (hJ : J.OrdConnected) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p) := by
  classical
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hc : assocCoeff β⁻¹ 1 = betaCoeff β := by
    funext k
    rw [assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβpos), inv_inv]
  have hA : 0 ≤ (X * (X + 1) : ℝ[X]).coeff 2 := by
    rw [coeff_two_X_mul_X_add_one]
    exact zero_le_one
  refine ⟨fun h p hp _ ↦ h p hp, fun h ↦ ?_⟩
  have htest : ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ
        (derivProductPowMap (X * (X + 1))
          (assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2)) g p) := by
    simpa only [coeff_two_X_mul_X_add_one, hc] using h
  have hresult : ∀ p : ℝ[X], IsRealRootedIn J p → IsRealRootedIn univ
      (derivProductPowMap (X * (X + 1))
        (assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2)) g p) := by
    by_cases he : g.eval (-1) ∈ interior J ∧ g.eval 0 ∈ interior J
    · have hself : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits := by
        intro r hr
        have hs := (h _ ((IsRealRootedIn.X_sub_C hr).pow 2) (by simp)).splits
        simpa only [pow_two, derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
          derivProductPowMap_X_sub_C (betaCoeff_zero β), betaProduct] using hs
      have hcrit := quadratic_derivative_roots_mem_Icc_of_endpoint_tests hβ hd hg
        (hself _ (interior_subset he.2)) (hself _ (interior_subset he.1))
      apply (derivProductPowMap_realRooted_iff_critical_points (inv_pos.mpr hβpos)
        natDegree_X_mul_X_add_one_le hA (by
          change 0 < g.leadingCoeff
          rwa [leadingCoeff, hd]) (by lia) hJ (by norm_num)
        setOf_eval_X_mul_X_add_one_nonpos hcrit (Or.inl (by rw [hd]; exact even_two))).mpr htest
    · apply (derivProductPowMap_realRooted_iff_Icc (inv_pos.mpr hβpos)
        natDegree_X_mul_X_add_one_le hA (by lia) hJ (by norm_num)
        setOf_eval_X_mul_X_add_one_nonpos).mpr
      intro p hp hpd
      have hb : (interiorEndpointValues g J (-1) 0).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        simp only [interiorEndpointValues, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hx hy
        grind
      exact htest p hp (hpd.trans (max_le le_rfl (by lia)))
  simpa only [coeff_two_X_mul_X_add_one, hc] using hresult

/-- For every real quadratic kernel and every source interval, generalized diamond with
`β ≥ 1` preserves all input degrees exactly when its linear and mixed quadratic tests pass. -/
theorem betaProductPowMap_realRooted_iff_degree_two {β : ℝ} (hβ : 1 ≤ β)
    {g : ℝ[X]} (hd : g.natDegree = 2) {J : Set ℝ} (hJ : J.OrdConnected) :
    (∀ p : ℝ[X], IsRealRootedIn J p →
      IsRealRootedIn univ (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p)) ↔
    ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≤ 2 →
      IsRealRootedIn univ (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p) := by
  have hne : g.coeff 2 ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by lia))
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hi := betaProductPowMap_criterion_of_pos hβ (g := -g)
      (by rwa [natDegree_neg]) (by simpa only [coeff_neg, neg_pos] using hn)
      (hJ.preimage_anti (fun _ _ h ↦ neg_le_neg h))
    rw [derivProductPowMap_realRooted_neg_iff,
      derivProductPowMap_realRooted_neg_degree_iff] at hi
    exact hi
  · exact betaProductPowMap_criterion_of_pos hβ hd hp hJ

end RealRooted
