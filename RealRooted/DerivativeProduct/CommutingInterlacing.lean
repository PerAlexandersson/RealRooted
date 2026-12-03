module

public import RealRooted.DerivativeProduct.Commuting
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.RootLocation.Basic
import RealRooted.DerivativeProduct.Basic
import RealRooted.DerivativeProduct.KernelSymbol
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.BorceaBranden.FiniteOrderWeylPreserver
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol.Interlacing
import RealRooted.HermiteBiehler.Basic
import RealRooted.HermiteBiehler.Forward
import RealRooted.HermiteBiehler.Converse
import RealRooted.HermiteBiehler.ConverseLowDegree
import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv.ToMvPolynomial
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.Interlacing.Euclid
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer
import RealRooted.Basic.Coefficients
import RealRooted.MultivariateStability
import Mathlib.Tactic

/-!
# Directed interlacing for generalized diamond products and quadratic commuters

The fixed-kernel Weyl-symbol theorem transports Hermite–Biehler polynomials.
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

open BorceaBranden

private theorem complexificationLinearMap_betaProduct (β : ℝ) (g : ℝ[X]) (p : ℂ[X]) :
    complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff β) g) p =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        complexify (C (betaCoeff β k) * (X * (X + 1)) ^ k * (derivative^[k]) g) *
          (derivative^[k]) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [iterate_map_add, mul_add, Finset.sum_add_distrib]
  | monomial n a =>
    rw [complexificationLinearMap_monomial, derivProductLinearMap_apply, derivProduct]
    simp only [complexify, Polynomial.map_sum, Polynomial.map_mul, ← iterate_derivative_map,
      ← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul, Finset.mul_sum,
      Polynomial.map_pow, Polynomial.map_X]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem betaProduct_stable_or_zero {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1) 0) g) {p : ℂ[X]} (hp : IsUpperHalfPlaneStable p) :
    complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff β) g) p = 0 ∨
      IsUpperHalfPlaneStable
        (complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff β) g) p) := by
  have hmv : MvUpperHalfPlaneStable (p.toMvPolynomial ()) := by
    intro z hz
    rw [MvPolynomial.eval_toMvPolynomial]
    exact hp (z ()) (hz ())
  have hgw : IsRealRootedIn {r | (X * (X + 1) : ℝ[X]).eval r ≤ 0} g := by
    rwa [setOf_eval_X_mul_X_add_one_nonpos]
  have hc (j : ℕ) : ((ascPochhammer ℝ j).eval β)⁻¹ / (j.factorial : ℝ) = betaCoeff β j := by
    rw [betaCoeff, one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hout := DerivativeProduct.finiteOrderWeylOperator_stable ()
    (isPFMultiplierSequence_inv_ascPochhammer hβ)
    (fun n => inv_pos.mpr (ascPochhammer_pos n β hβ)) natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) hgw hmv
  have hder (j : ℕ) : iteratedPDerivAt () j (p.toMvPolynomial ()) =
      ((derivative^[j]) p).toMvPolynomial () := by
    rw [← MvPolynomial.iterate_pderiv_toMvPolynomial]
    induction j with
    | zero => rfl
    | succ j ih => rw [iteratedPDerivAt, ih, Function.iterate_succ_apply']
  have heq : finiteOrderWeylOperator () g.natDegree
      (fun j : Fin (g.natDegree + 1) =>
        (complexify (C (((ascPochhammer ℝ j).eval β)⁻¹ / ((j : ℕ).factorial : ℝ)) *
          (X * (X + 1)) ^ (j : ℕ) * (derivative^[j]) g)).toMvPolynomial ())
      (p.toMvPolynomial ()) =
        (complexificationLinearMap
          (derivProductLinearMap (X * (X + 1)) (betaCoeff β) g) p).toMvPolynomial () := by
    rw [finiteOrderWeylOperator, complexificationLinearMap_betaProduct,
      ← Fin.sum_univ_eq_sum_range]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hc, hder, map_sum, map_mul]
  rw [heq] at hout
  rcases hout with hz | hs
  · left
    exact Polynomial.toMvPolynomial_injective () (by rw [hz]; simp)
  · right
    intro z hz
    simpa only [MvPolynomial.eval_toMvPolynomial] using hs (fun _ => z) (fun _ => hz)

private theorem strictInterl_betaProduct_of_posLeadingCoeff {β : ℝ} (hβ : 0 < β)
    {f h g : ℝ[X]} (hfh : StrictInterl f h) (hfpos : HasPosLeadingCoeff f)
    (hhpos : HasPosLeadingCoeff h) (hg : IsRealRootedIn (Icc (-1) 0) g)
    (hgpos : HasPosLeadingCoeff g) :
    StrictInterl (betaProduct β g f) (betaProduct β g h) := by
  have hpos {p : ℝ[X]} (hp : HasPosLeadingCoeff p) :
      HasPosLeadingCoeff (betaProduct β g p) :=
    leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg.ne_zero hp.ne_zero hgpos hp
  have hb := hermiteBiehlerForwardPos hhpos hfpos hfh
  have hout := betaProduct_stable_or_zero hβ hg hb
  rw [complexificationLinearMap_hermiteBiehler] at hout
  have hstable : IsUpperHalfPlaneStable
      (hermiteBiehlerPolynomial (betaProduct β g h) (betaProduct β g f)) := by
    rcases hout with hz | hs
    · have hcoeff := congrArg
        (fun p : ℂ[X] => (p.coeff (betaProduct β g h).natDegree).re) hz
      have hzero : (betaProduct β g h).leadingCoeff = 0 := by
        simpa [hermiteBiehlerPolynomial, complexify, coeff_natDegree,
          derivProductLinearMap_apply, betaProduct] using hcoeff
      exact False.elim ((hpos hhpos).ne_zero (leadingCoeff_eq_zero.mp hzero))
    · exact hs
  by_cases hd : 1 ≤ (betaProduct β g h).natDegree
  · exact strictInterl_of_stable_general (hpos hhpos) (hpos hfpos) hstable hd
  · have hh0 : (betaProduct β g h).natDegree = 0 := by lia
    have hf0 : (betaProduct β g f).natDegree = 0 := by
      have := (natDegree_shape_of_stable (hpos hhpos) (hpos hfpos) hstable).1
      lia
    exact StrictInterl.of_degree_zero_degree_zero (hpos hfpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) (hpos hhpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) hf0 hh0

/-- Every positive generalized-diamond parameter preserves directed weak interlacing,
including common and repeated roots. -/
theorem StrictInterl.betaProduct {β : ℝ} (hβ : 0 < β) {f h g : ℝ[X]}
    (hfh : StrictInterl f h) (hg : IsRealRootedIn (Icc (-1) 0) g) :
    StrictInterl (betaProduct β g f) (betaProduct β g h) := by
  have hnorm {p : ℝ[X]} (hp : p ≠ 0) :
      HasPosLeadingCoeff (C p.leadingCoeff⁻¹ * p) := by
    change 0 < (C p.leadingCoeff⁻¹ * p).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
    exact one_pos
  have ha := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.1.1)
  have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.2.1.1)
  have hc := inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have hs := strictInterl_betaProduct_of_posLeadingCoeff hβ
    ((hfh.C_mul_left ha).C_mul_right hb) (hnorm hfh.1.1) (hnorm hfh.2.1.1)
    (hg.C_mul hc) (hnorm hg.ne_zero)
  simp only [betaProduct_C_mul_left, betaProduct_C_mul_right] at hs
  have hcancel {p : ℝ[X]} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
      C (a * b) * (C b⁻¹ * (C a⁻¹ * p)) = p := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    have heq : a * b * b⁻¹ * a⁻¹ = 1 := by field_simp
    rw [heq, C_1, one_mul]
  have hout := (hs.C_mul_left (mul_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
      (leadingCoeff_ne_zero.mpr hfh.1.1))).C_mul_right
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero) (leadingCoeff_ne_zero.mpr hfh.2.1.1))
  simpa only [hcancel (leadingCoeff_ne_zero.mpr hg.ne_zero)
      (leadingCoeff_ne_zero.mpr hfh.1.1),
    hcancel (leadingCoeff_ne_zero.mpr hg.ne_zero)
      (leadingCoeff_ne_zero.mpr hfh.2.1.1)] using hout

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
