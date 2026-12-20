module

public import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.DiamondEndpointOrders
import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.Mathlib.Algebra.Polynomial.DerivativeMultiplicity
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-!
# Endpoint multiplicities of generalized diamond squares

At either endpoint a self-product has exactly the input multiplicity, for arbitrary
nonzero inputs. No splitting or root-location hypothesis is needed.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial

namespace RealRooted

/-- A generalized diamond square has exactly the input order at either endpoint, even
when the input is not real-rooted. -/
theorem rootMultiplicity_betaProduct_self_endpoint {β e ε : ℝ} (hβ : 0 < β)
    (he : e = 0 ∧ ε = 1 ∨ e = -1 ∧ ε = -1) {u : ℝ[X]} (hu : u ≠ 0) :
    (betaProduct β u u).rootMultiplicity e = u.rootMultiplicity e := by
  have hw : (X * (X + 1) : ℝ[X]).eval e = 0 := by rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  by_cases hv : u.eval e = 0
  · have hd : u.natDegree ≠ 0 := fun hzero => hu <| by
      rw [eq_C_of_natDegree_eq_zero hzero, eval_C] at hv
      rw [eq_C_of_natDegree_eq_zero hzero, hv, C_0]
    obtain ⟨hm, _, hz, hmne⟩ := rootMultiplicity_sub_C_eval_data hd e
    simp only [hv, C_0, sub_zero] at hm hz hmne
    have hε : ε ≠ 0 := by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    obtain ⟨hlow, htop⟩ := eval_iterate_derivative_betaProductPowMap_of_vanishing
      hβ he hm hz (p := X ^ 2) (by simp [hv])
    have hmap : derivProductPowMap (X * (X + 1)) (betaCoeff β) u (X ^ 2) = betaProduct β u u := by
      rw [derivProductPowMap_X_pow, derivProductPow_succ, derivProductPow_one (betaCoeff_zero β)]
      rfl
    rw [hmap] at hlow htop
    refine rootMultiplicity_eq_of_eval_iterate_derivative hlow fun hzero => ?_
    rw [hzero, mul_zero, zero_div, eval_pow, eval_X, hv, zero_add] at htop
    exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero (pow_ne_zero _ hε) hmne)
      (ascPochhammer_pos _ β hβ).ne') htop.symm
  · refine (rootMultiplicity_eq_zero ?_).trans (rootMultiplicity_eq_zero hv).symm
    rw [IsRoot.def, betaProduct, eval_derivProduct_of_eval_eq_zero hw, betaCoeff_zero, one_mul]
    exact mul_ne_zero hv hv

end RealRooted
