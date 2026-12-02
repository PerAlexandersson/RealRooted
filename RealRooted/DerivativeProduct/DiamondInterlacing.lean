module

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

The selected-variable stability theorem transports Hermite–Biehler pencils and therefore
preserves directed weak interlacing, including common and repeated roots. Genuine strictness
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
  rw [diamondProductAt, finiteOrderWeylOperator]
  change ∑ j : Fin (g.natDegree + 1),
      (complexify (C (betaCoeff 1 j) * (X * (X + 1)) ^ (j : ℕ) *
        (derivative^[j]) g)).toMvPolynomial q * iteratedPDerivAt q j (p.toMvPolynomial q) = _
  rw [complexificationLinearMap_diamond, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (complexify (C (betaCoeff 1 k) * (X * (X + 1)) ^ k * (derivative^[k]) g) *
        (derivative^[k]) p).toMvPolynomial q) (g.natDegree + 1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  congr 1
  rw [← MvPolynomial.iterate_pderiv_toMvPolynomial]
  induction (j : ℕ) with
  | zero => rfl
  | succ k ih => rw [iteratedPDerivAt, ih, Function.iterate_succ_apply']

private theorem strictInterl_betaProduct_one_of_posLeadingCoeff {f h g : ℝ[X]}
    (hfh : StrictInterl f h) (hfpos : HasPosLeadingCoeff f) (hhpos : HasPosLeadingCoeff h)
    (hg : IsRealRootedIn (Icc (-1) 0) g) (hgpos : HasPosLeadingCoeff g) :
    StrictInterl (betaProduct 1 g f) (betaProduct 1 g h) := by
  have hpos {p : ℝ[X]} (hp : HasPosLeadingCoeff p) :
      HasPosLeadingCoeff (betaProduct 1 g p) :=
    leadingCoeff_derivProduct_pos natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
      (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hg.ne_zero hp.ne_zero hgpos hp
  have hb : IsUpperHalfPlaneStable (hermiteBiehlerPolynomial h f) :=
    hermiteBiehlerForwardPos hhpos hfpos hfh
  have hmv : MvUpperHalfPlaneStable ((hermiteBiehlerPolynomial h f).toMvPolynomial ()) := by
    intro z hz
    rw [MvPolynomial.eval_toMvPolynomial]
    exact hb (z ()) (hz ())
  have hout := hmv.diamondProductAt () hg
  rw [diamondProductAt_toMvPolynomial, complexificationLinearMap_hermiteBiehler] at hout
  have hstable : IsUpperHalfPlaneStable
      (hermiteBiehlerPolynomial (betaProduct 1 g h) (betaProduct 1 g f)) := by
    intro z hz
    simpa only [MvPolynomial.eval_toMvPolynomial, derivProductLinearMap_apply, betaProduct] using
      (hout (fun _ => z) (fun _ => hz))
  by_cases hd : 1 ≤ (betaProduct 1 g h).natDegree
  · exact strictInterl_of_stable_general (hpos hhpos) (hpos hfpos) hstable hd
  · have hh0 : (betaProduct 1 g h).natDegree = 0 := by lia
    have hf0 : (betaProduct 1 g f).natDegree = 0 := by
      have := (natDegree_shape_of_stable (hpos hhpos) (hpos hfpos) hstable).1
      lia
    exact StrictInterl.of_degree_zero_degree_zero (hpos hfpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) (hpos hhpos).ne_zero
      (Splits.of_natDegree_le_one (by lia)) hf0 hh0

/-- Fixed-kernel diamond multiplication preserves directed weak interlacing, including
repeated and common roots. All three polynomials may have either leading sign. -/
theorem StrictInterl.betaProduct_one {f h g : ℝ[X]} (hfh : StrictInterl f h)
    (hg : IsRealRootedIn (Icc (-1) 0) g) :
    StrictInterl (betaProduct 1 g f) (betaProduct 1 g h) := by
  let a := f.leadingCoeff⁻¹
  let b := h.leadingCoeff⁻¹
  let c := g.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.1.1)
  have hb : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hfh.2.1.1)
  have hc : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have hnorm {p : ℝ[X]} (hp : p ≠ 0) :
      HasPosLeadingCoeff (C p.leadingCoeff⁻¹ * p) := by
    change 0 < (C p.leadingCoeff⁻¹ * p).leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)]
    exact one_pos
  have hs := strictInterl_betaProduct_one_of_posLeadingCoeff
    ((hfh.C_mul_left ha).C_mul_right hb) (hnorm hfh.1.1) (hnorm hfh.2.1.1)
    (hg.C_mul hc) (hnorm hg.ne_zero)
  simp only [betaProduct_C_mul_left, betaProduct_C_mul_right] at hs
  have hscale {p : ℝ[X]} {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
      C (u * v) * (C v⁻¹ * (C u⁻¹ * p)) = p := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    have he : u * v * v⁻¹ * u⁻¹ = 1 := by field_simp
    rw [he, C_1, one_mul]
  have hout := (hs.C_mul_left (mul_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)
      (leadingCoeff_ne_zero.mpr hfh.1.1))).C_mul_right
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero) (leadingCoeff_ne_zero.mpr hfh.2.1.1))
  simpa only [a, b, c, hscale (leadingCoeff_ne_zero.mpr hg.ne_zero)
      (leadingCoeff_ne_zero.mpr hfh.1.1),
    hscale (leadingCoeff_ne_zero.mpr hg.ne_zero) (leadingCoeff_ne_zero.mpr hfh.2.1.1)] using hout

/-- Zero-aware directed interlacing is preserved by a nonzero interval kernel. -/
theorem Interl.betaProduct_one {f h g : ℝ[X]} (hfh : Interl f h)
    (hg : IsRealRootedIn (Icc (-1) 0) g) :
    Interl (betaProduct 1 g f) (betaProduct 1 g h) := by
  rcases hfh with rfl | rfl | hfh
  · exact Or.inl (derivProduct_zero_right _ _ _)
  · exact Or.inr (Or.inl (derivProduct_zero_right _ _ _))
  · exact (hfh.betaProduct_one hg).toInterl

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
  have hAr : (C a * betaProduct 1 g f).IsRoot r := by
    simp only [IsRoot.def, eval_mul, eval_C, hr.1.eq_zero, mul_zero]
  have hBr : (C b * betaProduct 1 g h).IsRoot r := by
    simp only [IsRoot.def, eval_mul, eval_C, hr.2.eq_zero, mul_zero]
  exact hs.not_isRoot_right hAr hBr

end RealRooted
