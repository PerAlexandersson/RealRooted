module

import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.DerivativeProduct.KernelInterlacing
public import RealRooted.DerivativeProduct.Commuting
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.Interlacing.Euclid
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Directed interlacing for generalized diamond products and quadratic commuters

The associative-product interlacing theorem applies after reparametrization by `β⁻¹`.
Every positive generalized-diamond parameter preserves directed weak interlacing,
including common and repeated roots. Differentiating and multiplying by `x(x+1)`
gives the corresponding theorem for commuting differential normal forms.

Source: the unpublished manuscript in
[RealRooted #2377](https://github.com/PerAlexandersson/RealRooted/issues/2377),
using the merged fixed-factor theory from issue #2369.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- Every positive generalized-diamond parameter preserves directed weak interlacing,
including common and repeated roots. -/
theorem StrictInterl.betaProduct {β : ℝ} (hβ : 0 < β) {f h g : ℝ[X]}
    (hfh : StrictInterl f h) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    StrictInterl (betaProduct β g f) (betaProduct β g h) := by
  have hc : assocCoeff β⁻¹ ((X * (X + 1) : ℝ[X]).coeff 2) = betaCoeff β := by
    funext k
    rw [coeff_two_X_mul_X_add_one, assocCoeff_one_eq_betaCoeff (inv_pos.mpr hβ), inv_inv]
  have hg' : IsRealRootedIn {r | (X * (X + 1) : ℝ[X]).eval r ≤ 0} g := by
    rwa [setOf_eval_X_mul_X_add_one_nonpos]
  simpa only [RealRooted.assocProduct, hc, RealRooted.betaProduct] using
    hfh.assocProduct (inv_pos.mpr hβ) natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) hg'

/-- The generalized-diamond directed-interlacing theorem allows zero inputs. -/
theorem Interl.betaProduct {β : ℝ} (hβ : 0 < β) {f h g : ℝ[X]}
    (hfh : Interl f h) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    Interl (betaProduct β g f) (betaProduct β g h) := by
  rcases hfh with rfl | rfl | hfh
  · exact Or.inl (derivProduct_zero_right _ _ _)
  · exact Or.inr (Or.inl (derivProduct_zero_right _ _ _))
  · exact (hfh.betaProduct hβ hg).toInterl

/-- Passing commuting normal forms preserve directed weak interlacing, allowing
constant inputs and zero outputs. -/
theorem Interl.normalForm {f h v : ℝ[X]} (hfh : Interl f h)
    (hv : IsRealRootedIn (Icc (-1) 0) v) :
    Interl (QuadraticDifferential.normalForm 0 v f) (QuadraticDifferential.normalForm 0 v h) := by
  have hout := hfh.derivative.betaProduct (by norm_num : (0 : ℝ) < 2) hv
  simp only [QuadraticDifferential.normalForm_apply, map_zero, zero_mul, zero_add]
  rcases hout with hz | hz | hs
  · exact Or.inl (by rw [hz, mul_zero])
  · exact Or.inr (Or.inl (by rw [hz, mul_zero]))
  · have hw : (X * (X + 1) : ℝ[X]).Splits :=
      Splits.X.mul (Splits.of_natDegree_le_one (by compute_degree))
    exact (hs.mul_both_of_splits hw (mul_ne_zero X_ne_zero
      (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero))).toInterl

end RealRooted
