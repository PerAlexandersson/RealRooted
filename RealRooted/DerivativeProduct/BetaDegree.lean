module

public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.Coefficients
public import RealRooted.FiniteFreeRootCount
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.CommutingInterlacing
import RealRooted.RootOrder
import Mathlib.Tactic

/-!
# Degree, leading sign, and root order for generalized diamond products

These consequences of the derivative-product API hold for every positive parameter,
independently of the more restrictive simultaneous two-pair theorem.
Source: the unpublished manuscript in RealRooted issue #2369, Theorems 2 and 3.
-/

public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- All generalized-diamond derivative weights are positive at a positive parameter. -/
theorem betaCoeff_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 < betaCoeff β k :=
  div_pos zero_lt_one (mul_pos (by positivity) (ascPochhammer_pos k β hβ))

/-- A positive generalized-diamond parameter gives nonzero products of nonzero inputs. -/
theorem betaProduct_ne_zero {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    betaProduct β f g ≠ 0 :=
  derivProduct_ne_zero natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hf hg

/-- The degree of a generalized diamond product is the sum of the factor degrees. -/
theorem natDegree_betaProduct {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (betaProduct β f g).natDegree = f.natDegree + g.natDegree :=
  natDegree_derivProduct natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hf hg

/-- Positive leading coefficients are preserved for every positive parameter. -/
theorem HasPosLeadingCoeff.betaProduct {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g) :
    HasPosLeadingCoeff (betaProduct β f g) :=
  leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hf.ne_zero hg.ne_zero hf hg

/-- Fixed-kernel generalized diamond multiplication preserves componentwise root order. -/
theorem RootwiseLE.betaProduct {β : ℝ} (hβ : 0 < β) {p f h : ℝ[X]} (hfh : RootwiseLE f h)
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hf : f ≠ 0) (hh : h ≠ 0)
    (hfs : f.Splits) (hhs : h.Splits) :
    RootwiseLE (betaProduct β p f) (betaProduct β p h) := by
  apply hfh.map_of_degree hf hh hfs hhs rfl (n := p.natDegree + f.natDegree)
  · intro q hq hqd
    rw [natDegree_betaProduct hβ hp.ne_zero hq, hqd]
  · intro q r _ _ hqr
    exact hqr.betaProduct hβ hp
  · intro a q
    exact betaProduct_C_mul_right β a p q

end RealRooted
