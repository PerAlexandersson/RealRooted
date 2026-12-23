module

import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import RealRooted.MultivariateStability
import RealRooted.Basic.Coefficients
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import RealRooted.Basic.ProperPosition
import RealRooted.DerivativeProduct.KernelStability
import RealRooted.DerivativeProduct.SelectedVariable
import RealRooted.DerivativeProduct.Basic
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol.Interlacing
import RealRooted.HermiteBiehler.Basic
import RealRooted.HermiteBiehler.Forward
import RealRooted.HermiteBiehler.Converse
import RealRooted.HermiteBiehler.ConverseLowDegree
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Directed interlacing for associative derivative products

The selected-variable stability theorem transports Hermite–Biehler polynomials and preserves
directed weak interlacing for every admissible fixed kernel, including linear and constant
weights. Source: the unpublished manuscript in RealRooted issue #2369, Theorem 2.
-/

public section

noncomputable section

open Polynomial Set RealRooted.BorceaBranden

namespace RealRooted

private theorem strictInterl_assocProduct_of_posLeadingCoeff {a : ℝ} (ha : 0 < a)
    {w : ℝ[X]} (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    {f h g : ℝ[X]} (hfh : StrictInterl f h) (hfpos : HasPosLeadingCoeff f)
    (hhpos : HasPosLeadingCoeff h) (hg : IsRealRootedIn {r | w.eval r ≤ 0} g)
    (hgpos : HasPosLeadingCoeff g) :
    StrictInterl (RealRooted.assocProduct a w g f) (RealRooted.assocProduct a w g h) := by
  have hpos {p} : HasPosLeadingCoeff p → HasPosLeadingCoeff (RealRooted.assocProduct a w g p) :=
    fun hp => leadingCoeff_derivProduct_pos hw hA (assocCoeff_zero _ _)
      (assocCoeff_nonneg ha.le hA) hg.ne_zero hp.ne_zero hgpos hp
  have hmv : MvUpperHalfPlaneStable ((hermiteBiehlerPolynomial h f).toMvPolynomial ()) := by
    intro z hz
    rw [MvPolynomial.eval_toMvPolynomial]
    exact hermiteBiehlerForwardPos hhpos hfpos hfh (z ()) (hz ())
  have hout := hmv.assocProductAt_or_zero () ha hw hA hg
  rw [assocProductAt, derivProductAt_toMvPolynomial, complexificationLinearMap_hermiteBiehler]
    at hout
  have hstable : IsUpperHalfPlaneStable
      (hermiteBiehlerPolynomial (RealRooted.assocProduct a w g h)
        (RealRooted.assocProduct a w g f)) := by
    rcases hout with hz | hs
    · have hz' := Polynomial.toMvPolynomial_injective () (hz.trans (map_zero _).symm)
      refine False.elim ((hpos hhpos).ne_zero (leadingCoeff_eq_zero.mp ?_))
      simpa [hermiteBiehlerPolynomial, complexify, coeff_natDegree, derivProductLinearMap_apply,
        RealRooted.assocProduct] using
        congrArg (fun p : ℂ[X] => (p.coeff (RealRooted.assocProduct a w g h).natDegree).re) hz'
    · intro z hz
      simpa only [MvPolynomial.eval_toMvPolynomial, derivProductLinearMap_apply,
        RealRooted.assocProduct] using hs (fun _ => z) (fun _ => hz)
  by_cases hd : 1 ≤ (RealRooted.assocProduct a w g h).natDegree
  · exact strictInterl_of_stable_general (hpos hhpos) (hpos hfpos) hstable hd
  · have := (natDegree_shape_of_stable (hpos hhpos) (hpos hfpos) hstable).1
    exact StrictInterl.of_degree_zero_degree_zero (hpos hfpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) (hpos hhpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) (by lia) (by lia)

/-- Every associative derivative product with an admissible kernel preserves directed interlacing,
including common and repeated roots. -/
theorem StrictInterl.assocProduct {a : ℝ} (ha : 0 < a)
    {w : ℝ[X]} (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) {f h g : ℝ[X]}
    (hfh : StrictInterl f h) (hg : IsRealRootedIn {r | w.eval r ≤ 0} g) :
    StrictInterl (RealRooted.assocProduct a w g f) (RealRooted.assocProduct a w g h) := by
  have hcancel {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) : C c * (C c⁻¹ * p) = p := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hnorm {p : ℝ[X]} (hp : p ≠ 0) : HasPosLeadingCoeff (C p.leadingCoeff⁻¹ * p) :=
    hasPosLeadingCoeff_of_monic (monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)))
  have hf0 := leadingCoeff_ne_zero.mpr hfh.1.1
  have hh0 := leadingCoeff_ne_zero.mpr hfh.2.1.1
  have hg0 := leadingCoeff_ne_zero.mpr hg.ne_zero
  have hs := strictInterl_assocProduct_of_posLeadingCoeff ha hw hA
    ((hfh.C_mul_left (inv_ne_zero hf0)).C_mul_right (inv_ne_zero hh0))
    (hnorm hfh.1.1)
    (hnorm hfh.2.1.1)
    (hg.C_mul (inv_ne_zero hg0)) (hnorm hg.ne_zero)
  simp only [RealRooted.assocProduct, derivProduct_C_mul_left, derivProduct_C_mul_right] at hs
  simpa only [RealRooted.assocProduct, hcancel hg0, hcancel hf0, hcancel hh0] using
    (((hs.C_mul_left hf0).C_mul_left hg0).C_mul_right hh0).C_mul_right hg0

/-- Admissible fixed kernels preserve zero-aware directed interlacing. -/
theorem Interl.assocProduct {a : ℝ} (ha : 0 < a)
    {w : ℝ[X]} (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) {f h g : ℝ[X]}
    (hfh : Interl f h) (hg : IsRealRootedIn {r | w.eval r ≤ 0} g) :
    Interl (RealRooted.assocProduct a w g f) (RealRooted.assocProduct a w g h) := by
  rcases hfh with rfl | rfl | hfh
  · exact Or.inl (derivProduct_zero_right _ _ _)
  · exact Or.inr (Or.inl (derivProduct_zero_right _ _ _))
  · exact (hfh.assocProduct ha hw hA hg).toInterl

end RealRooted
