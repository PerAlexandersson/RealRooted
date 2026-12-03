/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Hermite
public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Sign.Basic
import RealRooted.ConjugateProduct.Evaluation
import RealRooted.RootVieta.Newton
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted Hermite signatures with repeated roots

Section 3 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
Evaluation onto the distinct real roots and one coordinate per nonreal conjugate
pair is surjective. A real root contributes the sign of its weight times its
positive multiplicity. Multiplication by `I` negates the nonreal form, so that
form has signature zero. The kernel of evaluation accounts for repeated roots.

The inertia and matrix-signature API is reused from Tau Ceti (Apache-2.0).
-/

noncomputable section

public section

open Polynomial
open scoped ComplexConjugate

namespace Polynomial

private def conjugatePairForm {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    QuadraticForm ℝ (ι → ℂ) :=
  Complex.reLm.compQuadraticMap'
    (∑ z, w z • (QuadraticMap.sq : QuadraticMap ℂ ℂ ℂ).comp (LinearMap.proj z))

private theorem conjugatePairForm_apply {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (b : ι → ℂ) :
    conjugatePairForm w b = ∑ z, (w z * b z ^ 2).re := by
  simp [conjugatePairForm, QuadraticMap.sq_apply, pow_two]

private theorem sum_conjugate_pairs (s : Finset ℂ) (hc : ∀ z ∈ s, conj z ∈ s)
    (f : ℂ → ℝ) (hf : ∀ z ∈ s, f (conj z) = f z) :
    ∑ z ∈ s, f z =
      (∑ z ∈ s.filter (fun z => z.im = 0), f z) +
        2 * ∑ z ∈ s.filter (fun z => 0 < z.im), f z := by
  classical
  have hsum : ∑ z ∈ s.filter (fun z => z.im < 0), f z =
      ∑ z ∈ s.filter (fun z => 0 < z.im), f z := by
    apply Finset.sum_bij (fun z _ => conj z)
    · intro z hz
      obtain ⟨hz, hzneg⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hc z hz, by simpa only [Complex.conj_im] using neg_pos.mpr hzneg⟩
    · intro z hz w hw he
      exact (starRingEnd ℂ).injective he
    · intro z hz
      obtain ⟨hz, hzpos⟩ := Finset.mem_filter.mp hz
      refine ⟨conj z, Finset.mem_filter.mpr ⟨hc z hz, ?_⟩, ?_⟩
      · simpa only [Complex.conj_im] using neg_neg_of_pos hzpos
      · exact star_star z
    · intro z hz
      exact (hf z (Finset.mem_filter.mp hz).1).symm
  have hpoint (z : ℂ) : f z = (if z.im = 0 then f z else 0) +
      (if 0 < z.im then f z else 0) + (if z.im < 0 then f z else 0) := by
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · simp [hz, hz.ne, hz.not_gt]
    · simp [hz]
    · simp [hz, hz.ne', hz.not_gt]
  calc
    _ = ∑ z ∈ s, ((if z.im = 0 then f z else 0) +
        (if 0 < z.im then f z else 0) + (if z.im < 0 then f z else 0)) :=
      Finset.sum_congr rfl fun z _ => hpoint z
    _ = (∑ z ∈ s.filter (fun z => z.im = 0), f z) +
        (∑ z ∈ s.filter (fun z => 0 < z.im), f z) +
        ∑ z ∈ s.filter (fun z => z.im < 0), f z := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter]
    _ = _ := by rw [hsum]; ring

private theorem conjugatePairForm_sigNeg_eq_sigPos {ι : Type*} [Fintype ι]
    (w : ι → ℂ) : _root_.sigNeg (conjugatePairForm w) = _root_.sigPos (conjugatePairForm w) := by
  let e : (ι → ℂ) ≃ₗ[ℝ] (ι → ℂ) :=
    { toFun := fun b z => Complex.I * b z
      invFun := fun b z => -Complex.I * b z
      left_inv := by intro b; funext z; norm_num [← mul_assoc]
      right_inv := by intro b; funext z; norm_num [← mul_assoc]
      map_add' := by intro b c; funext z; simp only [Pi.add_apply, mul_add]
      map_smul' := by
        intro a b
        funext z
        simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
        ring }
  apply QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg (conjugatePairForm w) e
  intro b
  rw [conjugatePairForm_apply, conjugatePairForm_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z _
  change (w z * (Complex.I * b z) ^ 2).re = -(w z * b z ^ 2).re
  rw [mul_pow, Complex.I_sq, neg_one_mul, mul_neg, Complex.neg_re]

private theorem weightedHermiteMatrix_quadraticForm (p g : ℝ[X]) (b : Fin p.natDegree → ℝ) :
    (weightedHermiteMatrix p g).toQuadraticForm' b =
      ((p.complexRoots.map fun z => g.eval₂ Complex.ofRealHom z *
        (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) ^ 2).sum).re := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, weightedHermiteMatrix_eq_sum_complexRoots]
  have he (z : ℂ) : g.eval₂ Complex.ofRealHom z *
      (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) ^ 2 =
      ∑ i : Fin p.natDegree, ∑ j : Fin p.natDegree,
        (b i : ℂ) * (g.eval₂ Complex.ofRealHom z * z ^ (i.val + j.val)) * (b j : ℂ) := by
    rw [pow_two]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp only [he, Multiset.sum_map_sum, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem conjugate_eval₂ (g : ℝ[X]) (z : ℂ) :
    g.eval₂ Complex.ofRealHom (conj z) = conj (g.eval₂ Complex.ofRealHom z) := by
  induction g using Polynomial.induction_on' with
  | add g h ihg ihh => simp only [eval₂_add, map_add, ihg, ihh]
  | monomial j a =>
    simp only [eval₂_monomial, map_mul, map_pow, Complex.ofRealHom_eq_coe,
      Complex.conj_ofReal]

private theorem complexRoots_count_conj (p : ℝ[X]) (z : ℂ) :
    p.complexRoots.count (conj z) = p.complexRoots.count z := by
  classical
  calc
    _ = (p.complexRoots.map (starRingEnd ℂ)).count (conj z) := by
      rw [complexRoots_map_conj]
    _ = _ := Multiset.count_map_eq_count' (starRingEnd ℂ) _ (starRingEnd ℂ).injective _

private theorem complexRoots_toFinset_conj (p : ℝ[X]) (z : ℂ)
    (hz : z ∈ p.complexRoots.toFinset) : conj z ∈ p.complexRoots.toFinset := by
  classical
  apply Multiset.mem_toFinset.mpr
  rw [← complexRoots_map_conj]
  exact Multiset.mem_map.mpr ⟨z, Multiset.mem_toFinset.mp hz, rfl⟩

private theorem weightedHermiteMatrix_quadraticForm_sum (p g : ℝ[X])
    (b : Fin p.natDegree → ℝ) :
    (weightedHermiteMatrix p g).toQuadraticForm' b =
      (∑ z ∈ p.complexRoots.toFinset.filter (fun z => z.im = 0),
        (p.complexRoots.count z : ℝ) * (g.eval₂ Complex.ofRealHom z *
          (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) ^ 2).re) +
      2 * ∑ z ∈ p.complexRoots.toFinset.filter (fun z => 0 < z.im),
        (p.complexRoots.count z : ℝ) * (g.eval₂ Complex.ofRealHom z *
          (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) ^ 2).re := by
  classical
  rw [weightedHermiteMatrix_quadraticForm, Finset.sum_multiset_map_count]
  simp only [Complex.re_sum, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero]
  apply sum_conjugate_pairs _ (complexRoots_toFinset_conj p) _
  intro z hz
  rw [complexRoots_count_conj, conjugate_eval₂]
  have he : (∑ i : Fin p.natDegree, (b i : ℂ) * conj z ^ i.val) =
      conj (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) := by
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal]
  rw [he, ← map_pow]
  simp only [Complex.conj_re, Complex.conj_im, neg_mul_neg]

private def rootCoordinateForm (p g : ℝ[X]) : QuadraticForm ℝ
    (((p.complexRoots.toFinset.filter fun z => z.im = 0) → ℝ) ×
      ((p.complexRoots.toFinset.filter fun z => 0 < z.im) → ℂ)) :=
  (QuadraticMap.weightedSumSquares ℝ
    (fun z : p.complexRoots.toFinset.filter (fun z => z.im = 0) =>
      (p.complexRoots.count (z : ℂ) : ℝ) * (g.eval₂ Complex.ofRealHom z).re)).prod
    (conjugatePairForm fun z : p.complexRoots.toFinset.filter (fun z => 0 < z.im) =>
      ((2 * (p.complexRoots.count (z : ℂ) : ℝ) : ℝ) : ℂ) *
      g.eval₂ Complex.ofRealHom z)

private theorem rootCoordinateForm_comp (p g : ℝ[X]) :
    (rootCoordinateForm p g).comp (conjugateNodeEvaluation p.complexRoots.toFinset p.natDegree) =
      (weightedHermiteMatrix p g).toQuadraticForm' := by
  classical
  ext b
  rw [weightedHermiteMatrix_quadraticForm_sum]
  simp only [rootCoordinateForm, QuadraticMap.comp_apply, QuadraticMap.prod_apply,
    QuadraticMap.weightedSumSquares_apply, conjugatePairForm_apply,
    conjugateNodeEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
  have he (z : ℂ) (hz : z.im = 0) :
      (g.eval₂ Complex.ofRealHom z *
        (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val) ^ 2).re =
      (g.eval₂ Complex.ofRealHom z).re *
        (∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val).re ^ 2 := by
    have hzconj : conj z = z := Complex.conj_eq_iff_im.mpr hz
    have hr : ((∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val).re : ℂ) =
        ∑ i : Fin p.natDegree, (b i : ℂ) * z ^ i.val := by
      apply Complex.conj_eq_iff_re.mp
      simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, hzconj]
    rw [← hr, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [smul_eq_mul]
  apply congrArg₂ (· + ·)
  · rw [← Finset.sum_coe_sort (p.complexRoots.toFinset.filter (fun z => z.im = 0))]
    apply Finset.sum_congr rfl
    intro z hz
    rw [he z (Finset.mem_filter.mp z.property).2]
    ring
  · rw [← Finset.sum_coe_sort (p.complexRoots.toFinset.filter (fun z => 0 < z.im)),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z hz
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring

private theorem sum_real_root_sign {p : ℝ[X]} (hp : p ≠ 0) (g : ℝ[X]) :
    (∑ z ∈ p.complexRoots.toFinset.filter (fun z => z.im = 0),
      (SignType.sign ((p.complexRoots.count z : ℝ) * (g.eval₂ Complex.ofRealHom z).re) : ℤ)) =
      ∑ r ∈ p.roots.toFinset, (SignType.sign (g.eval r) : ℤ) := by
  classical
  have hmap : p.map Complex.ofRealHom ≠ 0 :=
    map_ne_zero hp
  apply Finset.sum_bij (fun z _ => z.re)
  · intro z hz
    obtain ⟨hz, hz0⟩ := Finset.mem_filter.mp hz
    have hzreal : (z.re : ℂ) = z := (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr hz0))
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    apply Complex.ofReal_injective
    have hzroot := (mem_roots hmap).mp (Multiset.mem_toFinset.mp hz)
    rw [IsRoot, eval_map, ← hzreal] at hzroot
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) = 0 at hzroot
    rw [eval₂_at_apply] at hzroot
    exact hzroot
  · intro z hz w hw he
    apply Complex.ext he
    exact (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm
  · intro r hr
    refine ⟨(r : ℂ), Finset.mem_filter.mpr ⟨?_, Complex.ofReal_im r⟩, Complex.ofReal_re r⟩
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hmap).mpr
    change (p.map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0
    rw [eval_map, eval₂_at_apply, (mem_roots hp).mp (Multiset.mem_toFinset.mp hr), map_zero]
  · intro z hz
    obtain ⟨hz, hz0⟩ := Finset.mem_filter.mp hz
    have hzreal : (z.re : ℂ) = z := (Complex.conj_eq_iff_re.mp
      (Complex.conj_eq_iff_im.mpr hz0))
    have hcount : 0 < (p.complexRoots.count z : ℝ) := by
      exact_mod_cast Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    have hval : (g.eval₂ Complex.ofRealHom z).re = g.eval z.re := by
      rw [← hzreal]
      change (g.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re)).re = _
      rw [eval₂_at_apply]
      rfl
    rw [hval, sign_mul, sign_pos hcount, one_mul]

/-- The weighted Hermite matrix signature is the sum of the weight signs over
the distinct real roots. Repeated roots are allowed. -/
theorem weightedHermiteMatrix_signature {p : ℝ[X]} (hp : p.Monic) (hd : p.natDegree ≠ 0)
    (g : ℝ[X]) :
    Matrix.signature (weightedHermiteMatrix p g) =
      ∑ r ∈ p.roots.toFinset, (SignType.sign (g.eval r) : ℤ) := by
  classical
  have hs : p.complexRoots.toFinset.card ≤ p.natDegree := by
    calc
      _ ≤ p.complexRoots.card := Multiset.toFinset_card_le _
      _ = p.natDegree := by
        rw [complexRoots, ← (IsAlgClosed.splits (p.map Complex.ofRealHom)).natDegree_eq_card_roots,
          hp.natDegree_map]
  have he := conjugateNodeEvaluation_surjective p.complexRoots.toFinset
    (Nat.pos_of_ne_zero hd) hs (complexRoots_toFinset_conj p)
  rw [Matrix.signature_def, ← rootCoordinateForm_comp,
    QuadraticForm.sigPos_comp_of_surjective _ he, QuadraticForm.sigNeg_comp_of_surjective _ he]
  let w : (p.complexRoots.toFinset.filter fun z => z.im = 0) → ℝ :=
    fun z => (p.complexRoots.count (z : ℂ) : ℝ) * (g.eval₂ Complex.ofRealHom z).re
  have hreal : (_root_.sigPos (QuadraticMap.weightedSumSquares ℝ w) : ℤ) -
      (_root_.sigNeg (QuadraticMap.weightedSumSquares ℝ w) : ℤ) =
      ∑ z, (SignType.sign (w z) : ℤ) := by
    rw [← Matrix.toQuadraticForm'_diagonal, ← Matrix.signature_def, Matrix.signature_diagonal]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : 0 < w z
    · simp only [ite_eq_left hz, sign_pos hz, SignType.coe_one]
    · by_cases hneg : w z < 0
      · simp only [ite_eq_right hz, ite_eq_left hneg, sign_neg hneg, SignType.coe_neg_one]
      · have hz0 : w z = 0 := le_antisymm (le_of_not_gt hz) (le_of_not_gt hneg)
        simp only [hz0, sign_zero, SignType.coe_zero, lt_self_iff_false, ite_false]
  have hprod : (_root_.sigPos (rootCoordinateForm p g) : ℤ) -
      (_root_.sigNeg (rootCoordinateForm p g) : ℤ) =
      (_root_.sigPos (QuadraticMap.weightedSumSquares ℝ w) : ℤ) -
        (_root_.sigNeg (QuadraticMap.weightedSumSquares ℝ w) : ℤ) := by
    rw [rootCoordinateForm, QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod,
      conjugatePairForm_sigNeg_eq_sigPos, Nat.cast_add, Nat.cast_add]
    ring
  rw [hprod, hreal]
  change (∑ z : p.complexRoots.toFinset.filter (fun z => z.im = 0),
    (SignType.sign ((p.complexRoots.count (z : ℂ) : ℝ) *
      (g.eval₂ Complex.ofRealHom z).re) : ℤ)) = _
  exact (Finset.sum_coe_sort (p.complexRoots.toFinset.filter (fun z => z.im = 0))
    (fun z => (SignType.sign ((p.complexRoots.count z : ℝ) *
      (g.eval₂ Complex.ofRealHom z).re) : ℤ))).trans (sum_real_root_sign hp.ne_zero g)

/-- The matrix signature used in the weighted Hermite theorem is the number of
positive eigenvalues minus the number of negative eigenvalues, with multiplicity. -/
theorem weightedHermiteMatrix_signature_eq_sum_eigenvalues (p g : ℝ[X]) :
    Matrix.signature (weightedHermiteMatrix p g) =
      ∑ i : Fin p.natDegree,
        if 0 < (weightedHermiteMatrix_isHermitian p g).eigenvalues i then (1 : ℤ)
        else if (weightedHermiteMatrix_isHermitian p g).eigenvalues i < 0 then -1 else 0 := by
  classical
  let hH := weightedHermiteMatrix_isHermitian p g
  have hdet : IsUnit (hH.eigenvectorUnitary : Matrix (Fin p.natDegree) (Fin p.natDegree) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  conv_lhs => rw [hH.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.signature_congr hdet]
  exact Matrix.signature_diagonal _

end Polynomial
