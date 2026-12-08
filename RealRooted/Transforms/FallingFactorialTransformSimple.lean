module

public import RealRooted.Transforms.FallingFactorialTransform
public import RealRooted.SimpleRoots
import RealRooted.SimpleRoots.Transforms
import RealRooted.MultiplierSequence.InvPochhammerSimple
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Simple roots under the weighted falling-factorial criterion

The inverse reciprocal-Pochhammer multiplier separates nonzero roots.
Together with the positive endpoints in the weighted falling-factorial
criterion, this strengthens the conclusion to simple negative roots.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The weighted falling-factorial criterion also gives simple roots, because the
reciprocal rising-factorial multiplier in its inverse separates nonzero roots. -/
theorem hasSimpleRoots_of_fallingFactorialTransform {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    (hdeg : (fallingFactorialTransform α s n p).natDegree = n)
    (hlc : HasPosLeadingCoeff (fallingFactorialTransform α s n p))
    (hsp : (fallingFactorialTransform α s n p).Splits)
    (hroots : ∀ r ∈ (fallingFactorialTransform α s n p).roots, r < 0) :
    HasSimpleRoots p := by
  have hproperties := fallingFactorialTransform_negative_roots hα hs hp hdeg hlc hsp hroots
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hproperties
  let q := basisTransform touchard (fallingFactorialTransform α s n p)
  have hqeq : q = diagonalOperator
      (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p :=
    touchard_fallingFactorialTransform α s n p
  have hqdegree : q.natDegree = n := by
    rw [hqeq]
    apply natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_diagonalOperator_le _ _).trans hp)
    rw [coeff_diagonalOperator, ← hproperties.1, coeff_natDegree]
    exact mul_ne_zero (mul_ne_zero (ascPochhammer_pos _ α hα).ne'
      (pow_ne_zero _ (inv_ne_zero hs.ne'))) (leadingCoeff_ne_zero.mpr hp0)
  have hqconstant : 0 < q.coeff 0 := by
    rw [hqeq, coeff_diagonalOperator]
    simpa only [Nat.sub_zero, pow_zero, mul_one] using
      mul_pos (ascPochhammer_pos n α hα) hproperties.2.1
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hqconstant
  have hqsplit : q.Splits := by
    have htouch : IsPFPolynomial q := touchardTransformPreservesPF
      (IsPFPolynomial.of_realRooted_nonneg
        ((hasNonnegCoeffs_iff_pos_leadingCoeff_and_roots_nonpos hsp).mpr
          ⟨hlc, fun t ht => (hroots t ht).le⟩).1 hsp)
    exact (htouch.ne_zero_and_splits hq0).2
  have hqrdegree : q.reverse.natDegree = n := by
    rw [reverse_natDegree, (natTrailingDegree_eq_zero.mpr (Or.inr hqconstant.ne')),
      Nat.sub_zero, hqdegree]
  have hqrconstant : q.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hq0
  let r := diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹) q.reverse
  have hrsimple : HasSimpleRoots r :=
    hasSimpleRoots_diagonalOperator_inv_ascPochhammer hα hqsplit.reverse hqrconstant
  have hrsplit : r.Splits :=
    splits_diagonalOperator_inv_ascPochhammer hα hqsplit.reverse hqrconstant
  have hrdegree : r.natDegree = n := by
    change (diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹) q.reverse).natDegree = n
    rw [natDegree_diagonalOperator_inv_ascPochhammer hα
      (reverse_eq_zero.not.mpr hq0), hqrdegree]
  have hqreflect : reciprocalShift n q = q.reverse := by
    change q.reflect n = q.reflect q.natDegree
    rw [hqdegree]
  have hrreflect : reciprocalShift n r = r.reverse := by
    change r.reflect n = r.reflect r.natDegree
    rw [hrdegree]
  have hinv := fallingFactorialTransform_inverse (s := s) hα n p hp
  change reciprocalShift n (diagonalOperator (fun k => ((ascPochhammer ℝ k).eval α)⁻¹)
    (reciprocalShift n q)) = p.comp (C s⁻¹ * X) at hinv
  rw [hqreflect] at hinv
  change reciprocalShift n r = p.comp (C s⁻¹ * X) at hinv
  rw [hrreflect] at hinv
  have hout := hrsimple.reverse hrsplit
  rw [hinv] at hout
  have hscale := hout.comp_C_mul_X_add_C (a := s) (b := 0) hs.ne'
  simpa only [C_0, add_zero, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc,
    ← C_mul, inv_mul_cancel₀ hs.ne', C_1, one_mul, comp_X] using hscale

end RealRooted
