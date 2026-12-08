module

import RealRooted.DerivativeProduct.SelectedVariable
import RealRooted.DerivativeProduct.CommutingInterlacing
public import RealRooted.DerivativeProduct.DiamondStability
public import RealRooted.Basic.ProperPosition
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.DerivativeProduct.DiamondStrict
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol.Interlacing
import RealRooted.HermiteBiehler.Forward
import RealRooted.HermiteBiehler.Converse
import RealRooted.HermiteBiehler.ConverseLowDegree
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.ObreschkoffConverse.Forward
import RealRooted.ObreschkoffConverse.Regularization
import RealRooted.Wronskian.Forward
import RealRooted.Linear
import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv.ToMvPolynomial
import Mathlib.Tactic

/-!
# Directed interlacing under diamond multiplication

We specialize generalized-product interlacing at `β = 1`, including common and repeated roots.
Genuine strictness
is stated separately using coprimality and a positive-degree source pair.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Corollary 3.5 and Theorem 3.13; RealRooted issue #2363.
-/

public section

open Polynomial Set RealRooted.BorceaBranden

namespace RealRooted

/-- The selected-variable diamond operator on a univariate embedding is the complexification
of ordinary fixed-kernel diamond multiplication. -/
theorem diamondProductAt_toMvPolynomial {σ : Type*} (q : σ) (g : ℝ[X]) (p : ℂ[X]) :
    diamondProductAt q g (p.toMvPolynomial q) =
      (complexificationLinearMap
        (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g) p).toMvPolynomial q := by
  exact derivProductAt_toMvPolynomial q (X * (X + 1)) (betaCoeff 1) g p

/-- Fixed-kernel diamond multiplication preserves directed weak interlacing, including
repeated and common roots. All three polynomials may have either leading sign. -/
theorem StrictInterl.betaProduct_one {f h g : ℝ[X]} (hfh : StrictInterl f h)
    (hg : IsRealRootedIn (Icc (-1) 0) g) :
    StrictInterl (betaProduct 1 g f) (betaProduct 1 g h) := by
  exact hfh.betaProduct zero_lt_one hg

/-- Zero-aware directed interlacing is preserved by a nonzero interval kernel. -/
theorem Interl.betaProduct_one {f h g : ℝ[X]} (hfh : Interl f h)
    (hg : IsRealRootedIn (Icc (-1) 0) g) :
    Interl (betaProduct 1 g f) (betaProduct 1 g h) := by
  exact hfh.betaProduct zero_lt_one hg

/-- A simple interior diamond kernel preserves coprimality of a genuine strict interlacing
pair of positive-leading inputs. The positive-degree condition excludes two constants, whose
images are proportional copies of the kernel. -/
private theorem isCoprime_betaProduct_one_of_posLeadingCoeff {f h g : ℝ[X]} (hfh : StrictInterl f h)
    (hcop : IsCoprime f h) (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hdeg : f.natDegree ≠ 0 ∨ h.natDegree ≠ 0)
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hgs : HasSimpleRoots g) :
    IsCoprime (betaProduct 1 g f) (betaProduct 1 g h) := by
  let A := betaProduct 1 g f
  let B := betaProduct 1 g h
  have hAB : StrictInterl A B := hfh.betaProduct_one (hg.mono Ioo_subset_Icc_self)
  apply hAB.isCoprime_iff_no_common_root.mpr
  intro r hr
  have hno : ∀ t, f.IsRoot t → ¬ h.IsRoot t :=
    fun _ hf hh => hcop.not_isRoot_right hf hh
  have hsimple := hfh.hasSimpleRoots_of_isCoprime hcop
  have hAsimple : HasSimpleRoots A :=
    hasSimpleRoots_betaProduct_one ⟨hfh.1.1, hfh.1.2, hsimple.1⟩ hg hgs
  have hBsimple : HasSimpleRoots B :=
    hasSimpleRoots_betaProduct_one ⟨hfh.2.1.1, hfh.2.1.2, hsimple.2⟩ hg hgs
  have hall := allComboRealRooted_of_strictInterl hfh
  have hW (t : ℝ) := wronskian_eval_pos_of_strictInterl hfpos hhpos hfh hno
    (by have := hfh.natDegree_le; rcases hdeg with hf | hh <;> lia) t
  have hsourceSimple :=
    ObreschkoffConverse.combo_eq_zero_or_realRooted_simple_of_wronskian_eval_ne_zero hall
      (fun t hz => by
        have hw := hW t
        simp only [ObreschkoffConverse.wronskianPoly, eval_sub, eval_mul] at hz
        simp only [wronskian, eval_sub, eval_mul] at hw
        linarith)
  have hα : B.derivative.eval r ≠ 0 := hBsimple.eval_derivative_ne_zero hr.2
  have hβ : -A.derivative.eval r ≠ 0 := neg_ne_zero.mpr (hAsimple.eval_derivative_ne_zero hr.1)
  have hinne : C (B.derivative.eval r) * f + C (-A.derivative.eval r) * h ≠ 0 := by
    rcases hdeg with hf | hh
    · exact fun hz => ObreschkoffConverse.no_nontrivial_linear_relation_of_no_common_root
        hfpos.ne_zero hfh.1.2 hno (Nat.pos_of_ne_zero hf) hα hβ hz
    · intro hz
      apply ObreschkoffConverse.no_nontrivial_linear_relation_of_no_common_root
        hhpos.ne_zero hfh.2.1.2 (fun t ht hf => hno t hf ht)
        (Nat.pos_of_ne_zero hh) hβ hα
      simpa only [add_comm] using hz
  have hs := ((hsourceSimple _ _).resolve_left hinne)
  have houtSimple := hasSimpleRoots_betaProduct_one ⟨hs.1.1, hs.1.2, hs.2⟩ hg hgs
  rw [betaProduct_add_right, betaProduct_C_mul_right, betaProduct_C_mul_right] at houtSimple
  have houtRoot : (C (B.derivative.eval r) * A + C (-A.derivative.eval r) * B).IsRoot r := by
    simp only [IsRoot.def, eval_add, eval_mul, eval_C, hr.1.eq_zero, hr.2.eq_zero,
      mul_zero, add_zero]
  apply houtSimple.eval_derivative_ne_zero houtRoot
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    eval_add, eval_mul, eval_C]
  ring

/-- A simple interior diamond kernel preserves coprimality of a strict interlacing pair
when at least one source polynomial has positive degree. Leading signs are arbitrary. -/
theorem StrictInterl.isCoprime_betaProduct_one {f h g : ℝ[X]} (hfh : StrictInterl f h)
    (hcop : IsCoprime f h) (hdeg : f.natDegree ≠ 0 ∨ h.natDegree ≠ 0)
    (hg : IsRealRootedIn (Ioo (-1) 0) g) (hgs : HasSimpleRoots g) :
    IsCoprime (betaProduct 1 g f) (betaProduct 1 g h) := by
  let a := f.leadingCoeff⁻¹
  let b := h.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.1.1)
  have hb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.2.1.1)
  have hnorm := (hfh.C_mul_left ha).C_mul_right hb
  have hcopnorm : IsCoprime (C a * f) (C b * h) := by
    apply hnorm.isCoprime_iff_no_common_root.mpr
    intro r hr
    exact hcop.not_isRoot_right
      (by simpa [IsRoot.def, eval_mul, eval_C, ha] using hr.1)
      (by simpa [IsRoot.def, eval_mul, eval_C, hb] using hr.2)
  have hpos {p : ℝ[X]} (hp : p ≠ 0) :
      HasPosLeadingCoeff (C p.leadingCoeff⁻¹ * p) := by
    change 0 < (C p.leadingCoeff⁻¹ * p).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
    exact one_pos
  have hdegree : (C a * f).natDegree ≠ 0 ∨ (C b * h).natDegree ≠ 0 := by
    simpa only [natDegree_C_mul ha, natDegree_C_mul hb] using hdeg
  have hs := isCoprime_betaProduct_one_of_posLeadingCoeff hnorm hcopnorm
    (hpos hfh.1.1) (hpos hfh.2.1.1) hdegree hg hgs
  apply (hfh.betaProduct_one (hg.mono Ioo_subset_Icc_self)).isCoprime_iff_no_common_root.mpr
  intro r hr
  simp only [betaProduct_C_mul_right] at hs
  have hAr : (C a * RealRooted.betaProduct 1 g f).IsRoot r := by
    simp only [IsRoot.def, eval_mul, eval_C, hr.1.eq_zero, mul_zero]
  have hBr : (C b * RealRooted.betaProduct 1 g h).IsRoot r := by
    simp only [IsRoot.def, eval_mul, eval_C, hr.2.eq_zero, mul_zero]
  exact hs.not_isRoot_right hAr hBr

end RealRooted
