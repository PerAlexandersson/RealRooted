/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullSchurRows
public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.ClosedDiskRealMinors
public import RealRooted.ConjugateProduct.Spectral
public import RealRooted.ConjugateProduct.Multiplicity
import RealRooted.ConjugateProduct.FirstOrderGuardDifferential
import RealRooted.ConjugateProduct.SchurDeterminantNormalization
import RealRooted.ConjugateProduct.SchurDeterminantIdentity
import RealRooted.ConjugateProduct.ClosedDiskReality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact first-order dominance guards

The epsilon coefficients zero and one are `D_k(R)` and `2 R D_k'(R)`.
The full determinant retains the coefficient scale `‖c_n‖^(2n)`. At a
positive squared radius these identities give exactly the value and
derivative vanishing guards in Polytool. Under containment the endpoint
is the maximal squared root modulus, whose multiplicity is the sum of
squares of the dominant-root multiplicities.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

/-- The constant coefficient of every full first-order Schur row is the
radial Schur minor, with exactly the code's normalization. -/
theorem coeff_firstOrderFullSchurRow_zero (p : ℂ[X]) {k : ℕ} (hk : k ≤ p.natDegree)
    {R : ℝ} (hR : R ≠ 0) :
    (firstOrderFullSchurRow p k R).coeff 0 = (realRadialSchurMinor p k).eval R := by
  rw [firstOrderFullSchurRow, coeff_firstOrderFullRow, coeff_firstOrderMinor_zero,
    eval_realRadialSchurMinor, eval_radialSchurMinor p.coeff hk
      (Complex.ofReal_ne_zero.mpr hR)]
  have hd := RingHom.map_det (evalRingHom (R : ℂ))
    (schurPolynomialMatrix p.coeff p.natDegree k)
  change ((schurPolynomialMatrix p.coeff p.natDegree k).det).eval (R : ℂ) =
    ((schurPolynomialMatrix p.coeff p.natDegree k).map (eval (R : ℂ))).det at hd
  rw [← hd]

/-- The first epsilon coefficient is `2 R D_k'(R)` even at singular Schur
matrices. There is no division by `D_k(R)`. -/
theorem coeff_firstOrderFullSchurRow_one (p : ℂ[X]) {k : ℕ} (hk : k ≤ p.natDegree)
    {R : ℝ} (hR : R ≠ 0) :
    (firstOrderFullSchurRow p k R).coeff 1 =
      2 * R * (realRadialSchurMinor p k).derivative.eval R := by
  rw [firstOrderFullSchurRow, coeff_firstOrderFullRow,
    coeff_firstOrderMinor_one_eq_two_mul_derivative _
      (det_schurPolynomialMatrix p.coeff hk) (Complex.ofReal_ne_zero.mpr hR)]
  have he : (radialSchurMinor p.coeff p.natDegree k).derivative.eval (R : ℂ) =
      (((realRadialSchurMinor p k).derivative.eval R : ℝ) : ℂ) := by
    rw [← map_realRadialSchurMinor p hk, derivative_map]
    exact eval_map_apply (p := (realRadialSchurMinor p k).derivative) Complex.ofRealHom R
  rw [he]
  norm_num [Complex.mul_re]

/-- Real descent of the full determinant identity retains the exact common
coefficient scale, rather than making the radial polynomial monic. -/
theorem realRadialSchurMinor_eq_norm_pow_mul {p : ℂ[X]} (hp : p ≠ 0) :
    realRadialSchurMinor p p.natDegree =
      C (‖p.leadingCoeff‖ ^ (2 * p.natDegree)) * p.realConjugateProduct := by
  apply (Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective)
  rw [map_realRadialSchurMinor p le_rfl, Polynomial.map_mul, map_C,
    map_realConjugateProduct, radialSchurMinor_eq_norm_pow_mul_conjugateProduct hp]
  congr 2
  exact (Complex.ofReal_pow _ _).symm

/-- The constant full-row guard vanishes exactly at a root of the conjugate
product, with no change of coefficient scale. -/
theorem coeff_firstOrderFullSchurRow_zero_eq_zero_iff {p : ℂ[X]} (hp : p ≠ 0)
    {R : ℝ} (hR : R ≠ 0) :
    (firstOrderFullSchurRow p p.natDegree R).coeff 0 = 0 ↔
      p.conjugateProduct.eval (R : ℂ) = 0 := by
  have hs : ‖p.leadingCoeff‖ ^ (2 * p.natDegree) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp))
  rw [coeff_firstOrderFullSchurRow_zero p le_rfl hR,
    realRadialSchurMinor_eq_norm_pow_mul hp, eval_mul, eval_C,
    mul_eq_zero, or_iff_right hs, ← eval_realConjugateProduct,
    Complex.ofReal_eq_zero]

/-- At nonzero squared radius, the linear full-row guard vanishes exactly
when the conjugate-product derivative vanishes. -/
theorem coeff_firstOrderFullSchurRow_one_eq_zero_iff {p : ℂ[X]} (hp : p ≠ 0)
    {R : ℝ} (hR : R ≠ 0) :
    (firstOrderFullSchurRow p p.natDegree R).coeff 1 = 0 ↔
      p.conjugateProduct.derivative.eval (R : ℂ) = 0 := by
  have hs : ‖p.leadingCoeff‖ ^ (2 * p.natDegree) ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp))
  rw [coeff_firstOrderFullSchurRow_one p le_rfl hR,
    realRadialSchurMinor_eq_norm_pow_mul hp, derivative_C_mul, eval_mul, eval_C,
    mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hR), mul_eq_zero,
    or_iff_right hs, ← eval_derivative_realConjugateProduct, Complex.ofReal_eq_zero]

/-- Under containment, a vanishing full determinant places the tested
radius at the maximal squared root modulus. -/
theorem eq_sq_rootRadius_of_full_row_zero {p : ℂ[X]} (hd : p.natDegree ≠ 0)
    {R : ℝ} (hR : R ≠ 0)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (hzero : (firstOrderFullSchurRow p p.natDegree R).coeff 0 = 0) :
    R = p.rootRadius ^ 2 := by
  have hp := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  have hroot := (coeff_firstOrderFullSchurRow_zero_eq_zero_iff hp hR).mp hzero
  obtain ⟨z, hz, he⟩ := exists_norm_eq_rootRadius hd
  exact le_antisymm ((isGreatest_real_roots_conjugateProduct hd).2 hroot)
    (by simpa only [he] using hdisk z (isRoot_of_mem_roots hz))

/-- With the disk condition and zero constant guard, the derivative guard
is exactly the sum-of-squared-multiplicities failure condition. -/
theorem full_row_one_eq_zero_iff_sum_sq_ge_two {p : ℂ[X]} (hd : p.natDegree ≠ 0)
    {R : ℝ} (hR : R ≠ 0)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (hzero : (firstOrderFullSchurRow p p.natDegree R).coeff 0 = 0) :
    (firstOrderFullSchurRow p p.natDegree R).coeff 1 = 0 ↔
      2 ≤ ∑ z ∈ p.dominantRoots, p.rootMultiplicity z ^ 2 := by
  have hp := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hd)
  rw [coeff_firstOrderFullSchurRow_one_eq_zero_iff hp hR,
    eq_sq_rootRadius_of_full_row_zero hd hR hdisk hzero,
    ← rootMultiplicity_conjugateProduct]
  have hroot := (isGreatest_real_roots_conjugateProduct hd).1
  constructor
  · intro h
    have ht := (one_lt_rootMultiplicity_iff_isRoot (monic_conjugateProduct p).ne_zero).mpr
      ⟨hroot, h⟩
    lia
  · intro h
    exact ((one_lt_rootMultiplicity_iff_isRoot (monic_conjugateProduct p).ne_zero).mp
      (by lia)).2

/-- Under containment and a zero constant guard, the derivative guard is
equivalent to failure of a unique simple dominant root. -/
theorem full_row_one_eq_zero_iff_not_hasUniqueSimpleDominantRoot
    {p : ℂ[X]} (hd : p.natDegree ≠ 0) {R : ℝ} (hR : R ≠ 0)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (hzero : (firstOrderFullSchurRow p p.natDegree R).coeff 0 = 0) :
    (firstOrderFullSchurRow p p.natDegree R).coeff 1 = 0 ↔
      ¬p.HasUniqueSimpleDominantRoot := by
  rw [full_row_one_eq_zero_iff_sum_sq_ge_two hd hR hdisk hzero,
    not_hasUniqueSimpleDominantRoot_iff hd, rootMultiplicity_conjugateProduct]
  lia

end Polynomial
