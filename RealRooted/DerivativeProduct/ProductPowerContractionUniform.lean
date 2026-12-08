module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.Transform
public import RealRooted.RootLocation.Basic
public import RealRooted.RootDistance
import RealRooted.DerivativeProduct.ProductPowerContractionCompact
import RealRooted.DerivativeProduct.ProductPowerContractionSource
import RealRooted.DerivativeProduct.ProductPowerContractionLocation
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerSourceBounds
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Uniform concentration for product-power interval maps

Square tests bound the source interval. Pairing source roots in three classes leaves a
compact residual family of degree at most `3d`. Its weighted root-distance cost is bounded
independently of the source degree, and arbitrary-residual contraction gives the uniform
admissible reference and root concentration.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, uniform approach to the output interval.
-/

public section

open Polynomial Set

namespace RealRooted

/-- An interval-preserving product-power map has a uniformly bounded residual cost.
The admissible factors have degrees at most `2d`; the arbitrary real-rooted residual
has degree at most `3d`. The same constant works in every source degree. -/
theorem exists_bounded_residual_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ[X], IsRealRootedIn J p →
      ∃ (fs : List ℝ[X]) (r : ℝ[X]),
        (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
        (∀ f ∈ fs, f.natDegree ≤ 2 * g.natDegree) ∧
        IsRealRootedIn univ r ∧ r.natDegree ≤ 3 * g.natDegree ∧
        (fs.map natDegree).sum + r.natDegree = p.natDegree * g.natDegree ∧
        derivProductPowMap (X * (X + 1)) (betaCoeff β) g p =
          betaProduct β (betaProductList β fs) r ∧
        (β + r.natDegree - 1) *
          rootDistance r (generalizedGeometricPolynomial β r.natDegree) ≤ C := by
  have hself : ∀ r ∈ J, (betaProduct β (g - C r) (g - C r)).Splits := by
    intro r hr
    have ht := hT _ ((IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hr))
    simpa only [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
      derivProductPowMap_X_sub_C (betaCoeff_zero β), betaProduct] using ht
  have hsource := source_subset_Icc_of_betaProduct_self_tests hβ hg hself
  obtain ⟨C, hC0, hC⟩ := exists_bound_residual_cost hβ hg _ _ 3
  refine ⟨C, hC0, ?_⟩
  intro p hp
  obtain ⟨fs, q, hf, hD, hq, hqm, hq3, he⟩ :=
    exists_betaProductList_residual_of_interval hβ hg hJ hT hp
  let r := derivProductPowMap (X * (X + 1)) (betaCoeff β) g q
  have hr := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hq
  have hpd := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hp
  have hrd : r.natDegree = q.natDegree * g.natDegree := hr.2
  have hsum : (fs.map natDegree).sum + r.natDegree = p.natDegree * g.natDegree := by
    rw [he, natDegree_betaProduct hβ
      (betaProductList_ne_zero hβ (fun f hm => (hf f hm).ne_zero)) hr.1,
      natDegree_betaProductList hβ (fun f hm => (hf f hm).ne_zero)] at hpd
    exact hpd.2
  refine ⟨fs, r, hf, hD, IsRealRootedIn.univ_iff.mpr ⟨hr.1, hT q hq⟩,
    hrd.trans_le (Nat.mul_le_mul_right g.natDegree hq3), hsum, he, ?_⟩
  exact hC q hqm (hq.mono hsource) hq3 (hT q hq)

/-- Uniform approach to the admissible interval: the same nonnegative constant bounds
the distance to an admissible same-degree reference by `C / (β + N - 1)` for every
positive source degree, including outputs whose roots leave the interval. -/
theorem exists_uniform_reference_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≠ 0 →
      ∃ q : ℝ[X], IsRealRootedIn (Icc (-1 : ℝ) 0) q ∧
        q.natDegree = p.natDegree * g.natDegree ∧
        rootDistance (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p) q ≤
          C / (β + p.natDegree * g.natDegree - 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_bounded_residual_derivProductPowMap hβ hg hJ hT
  refine ⟨C, hC0, ?_⟩
  intro p hp hpn
  obtain ⟨fs, r, hf, _, hr, _, hsum, he, hcost⟩ := hC p hp
  have hpfs := isRealRootedIn_betaProductList hβ hf
  have hpd := natDegree_betaProductList hβ (fun f hm => (hf f hm).ne_zero)
  have hN : (betaProductList β fs).natDegree + r.natDegree ≠ 0 := by
    rw [hpd, hsum]
    exact Nat.mul_ne_zero hpn hg
  obtain ⟨q, hq, hqd, hdist⟩ := exists_admissible_reference_betaProduct hβ hpfs
    hr.ne_zero hr.splits hN
  rw [hpd, hsum] at hqd
  refine ⟨q, hq, hqd, ?_⟩
  have hsumr : ((fs.map natDegree).sum : ℝ) + r.natDegree =
      p.natDegree * g.natDegree := by exact_mod_cast hsum
  have hdeneq : β + (betaProductList β fs).natDegree + r.natDegree - 1 =
      β + p.natDegree * g.natDegree - 1 := by rw [hpd]; linarith
  rw [hdeneq] at hdist
  rw [he]
  refine hdist.trans (div_le_div_of_nonneg_right hcost ?_)
  have hN1 : (1 : ℝ) ≤ p.natDegree * g.natDegree := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero hpn hg)
  linarith

/-- Every output root lies in the uniformly shrinking enlargement
`[-1 - C / (β + N - 1), C / (β + N - 1)]`, with one constant for all source degrees. -/
theorem exists_uniform_root_location_derivProductPowMap {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ[X], IsRealRootedIn J p → p.natDegree ≠ 0 →
      IsRealRootedIn (Icc (-1 - C / (β + p.natDegree * g.natDegree - 1))
        (C / (β + p.natDegree * g.natDegree - 1)))
        (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_reference_derivProductPowMap hβ hg hJ hT
  refine ⟨C, hC0, ?_⟩
  intro p hp hpn
  obtain ⟨q, hq, hqd, hdist⟩ := hC p hp hpn
  have hpd := natDegree_derivProductPowMap natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg hp
  simpa only [zero_add] using IsRealRootedIn.of_rootDistance_le hpd.1 (hT p hp) hq
    (hpd.2.trans hqd.symm) hdist

end RealRooted
