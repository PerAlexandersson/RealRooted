module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.DerivativeProduct.ProductPower
public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.ProductPowerContractionPairing
import RealRooted.DerivativeProduct.ProductPowerRoots
import RealRooted.DerivativeProduct.ProductPowerPairLocation
import RealRooted.DerivativeProduct.KernelSufficiency
import Mathlib.Tactic

/-!
# Three source classes for compact generalized diamond maps

The two endpoint levels partition a preserving source interval into three classes.
Same-class pair images are admissible, so all source degrees reduce to an admissible
product and the image of a monic source residual of degree at most three.

Source: unpublished manuscript,
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374),
Section 4, bounded residual families.
-/

public section

open Polynomial Set

namespace RealRooted

/-- Every image of an interval-preserving generalized diamond power map factors into
admissible factors of degree at most `2d` and a monic source residual of degree at most
three. Source-root multiplicities, source endpoints, and arbitrary leading signs are allowed. -/
theorem exists_betaProductList_residual_of_interval {β : ℝ} (hβ : 0 < β)
    {g : ℝ[X]} (hg : g.natDegree ≠ 0) {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff β) g p).Splits)
    {p : ℝ[X]} (hp : IsRealRootedIn J p) :
    ∃ (fs : List ℝ[X]) (q : ℝ[X]),
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧
      (∀ f ∈ fs, f.natDegree ≤ 2 * g.natDegree) ∧
      IsRealRootedIn J q ∧ q.Monic ∧ q.natDegree ≤ 3 ∧
      derivProductPowMap (X * (X + 1)) (betaCoeff β) g p =
        betaProduct β (betaProductList β fs)
          (derivProductPowMap (X * (X + 1)) (betaCoeff β) g q) := by
  classical
  have hac : assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2) = betaCoeff β := by
    funext k
    rw [coeff_two_X_mul_X_add_one, assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]
  have hprod (f h : ℝ[X]) : assocProduct β⁻¹ (X * (X + 1)) f h =
      betaProduct β f h := by
    rw [assocProduct, hac]
    rfl
  have hpairs : ∀ r ∈ J, ∀ s ∈ J,
      (assocProduct β⁻¹ (X * (X + 1)) (g - C r) (g - C s)).Splits := by
    intro r hr s hs
    rw [hprod]
    have ht := hT _ ((IsRealRootedIn.X_sub_C hr).mul (IsRealRootedIn.X_sub_C hs))
    simpa only [derivProductPowMap_X_sub_C_mul (betaCoeff_zero β),
      derivProductPowMap_X_sub_C (betaCoeff_zero β), betaProduct] using ht
  let a := g.eval (-1)
  let b := g.eval 0
  let color : ℝ → Fin 3 := fun r =>
    if r < min a b then 0 else if r < max a b then 1 else 2
  apply exists_betaProductList_residual_of_finite_partition hβ hg color ?_ hp
  intro r hr s hs hrs
  rw [← hprod]
  apply (isRealRootedIn_assocProduct_levels_Icc_iff (inv_pos.mpr hβ)
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    hg hJ hpairs hr hs (by simp) (by simp) setOf_eval_X_mul_X_add_one_nonpos).mpr
  have hcuts : ¬ ((r < a ∧ a < s) ∨ (s < a ∧ a < r)) ∧
      ¬ ((r < b ∧ b < s) ∨ (s < b ∧ b < r)) := by
    dsimp only [color] at hrs
    split_ifs at hrs <;> norm_num at hrs
    · constructor <;> grind [le_min_iff]
    · constructor <;> grind [le_max_iff]
    · constructor <;> grind [le_min_iff, le_max_iff]
  exact hcuts

end RealRooted
