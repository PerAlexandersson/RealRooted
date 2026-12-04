/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import RealRooted.ConjugateProduct.Multiplicity
import RealRooted.ConjugateProduct.SchurDeterminantIdentity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Determinant order and simple boundary roots

At nonzero radius, the exact radial monomial and leading-coefficient scale
do not change determinant order. Under containment, an order bounded by the
sum of boundary multiplicities forces each boundary multiplicity to be one.
This isolates the arithmetic step from the matrix nullity bound.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open scoped Polynomial

namespace Polynomial

/-- The determinant and the monic conjugate product have the same order at
nonzero radius; the original radial and coefficient factors are nonvanishing. -/
theorem rootMultiplicity_det_schurPolynomialMatrix
    {p : ℂ[X]} (hp : p ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det.rootMultiplicity r =
      p.conjugateProduct.rootMultiplicity r := by
  have hc : (‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree) ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)))
  have hd : (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det =
      X ^ (p.natDegree * (p.natDegree - 1) / 2) *
        (C ((‖p.leadingCoeff‖ : ℂ) ^ (2 * p.natDegree)) * p.conjugateProduct) := by
    rw [det_schurPolynomialMatrix p.coeff le_rfl,
      radialSchurMinor_eq_norm_pow_mul_conjugateProduct hp]
  have hne : (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (C_ne_zero.mpr hc) (monic_conjugateProduct p).ne_zero)
  have hx : (X ^ (p.natDegree * (p.natDegree - 1) / 2) : ℂ[X]).rootMultiplicity r = 0 := by
    apply rootMultiplicity_eq_zero
    intro h
    exact (pow_ne_zero _ hr) (by simpa only [IsRoot, eval_pow, eval_X] using h)
  rw [hd, rootMultiplicity_mul (hd ▸ hne), hx, zero_add, rootMultiplicity_C_mul hc]

/-- A boundary root of a contained nonzero polynomial attains its root
radius. The radius parameter is the squared root radius. -/
theorem eq_sq_rootRadius_of_boundary_root
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ}
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    {z : ℂ} (hz : p.IsRoot z) (hzR : ‖z‖ ^ 2 = R) : R = p.rootRadius ^ 2 := by
  have hdegree := natDegree_le_of_dvd (dvd_iff_isRoot.mpr hz) hp
  rw [natDegree_X_sub_C] at hdegree
  have hd : p.natDegree ≠ 0 := by lia
  obtain ⟨w, hw, hwr⟩ := exists_norm_eq_rootRadius hd
  have hwle := hdisk w (isRoot_of_mem_roots hw)
  rw [hwr] at hwle
  have hzle := norm_le_rootRadius ((mem_roots hp).mpr hz)
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hzle 2
  exact le_antisymm (hzR ▸ hsq) hwle

/-- If the Schur determinant order is no greater than total boundary
multiplicity, all boundary roots of a contained polynomial are simple. -/
theorem rootMultiplicity_eq_one_of_det_order_le_sum
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (horder : (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det.rootMultiplicity
      (R : ℂ) ≤
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z) :
    ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1 := by
  classical
  intro z hz hzR
  have hrad := eq_sq_rootRadius_of_boundary_root hp hdisk hz hzR
  have hfilter : p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R) = p.dominantRoots := by
    ext w
    simp only [Finset.mem_filter, dominantRoots, hrad]
    exact and_congr_right fun _ => sq_eq_sq₀ (norm_nonneg _) (rootRadius_nonneg _)
  rw [rootMultiplicity_det_schurPolynomialMatrix hp (Complex.ofReal_ne_zero.mpr hR.ne'),
    hrad, rootMultiplicity_conjugateProduct, ← hrad, hfilter] at horder
  have hle (w : ℂ) (_ : w ∈ p.dominantRoots) :
      p.rootMultiplicity w ≤ p.rootMultiplicity w ^ 2 := Nat.le_self_pow two_ne_zero _
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
    (Nat.le_antisymm (Finset.sum_le_sum hle) horder)
  have hmem : z ∈ p.dominantRoots := by
    rw [← hfilter]
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hz), hzR⟩
  have hm := heq z hmem
  have hpos := (rootMultiplicity_pos hp).mpr hz
  nlinarith


/-- Under containment with simple boundary roots, the Schur determinant
order is bounded above by total boundary multiplicity. -/
theorem det_order_le_sum_of_boundary_simple
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R)
    (hsimple : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 = R → p.rootMultiplicity z = 1) :
    (schurPolynomialMatrix p.coeff p.natDegree p.natDegree).det.rootMultiplicity (R : ℂ) ≤
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z := by
  classical
  rw [rootMultiplicity_det_schurPolynomialMatrix hp (Complex.ofReal_ne_zero.mpr hR.ne')]
  by_cases hroot : p.conjugateProduct.IsRoot (R : ℂ)
  · have hdegree := natDegree_le_of_dvd (dvd_iff_isRoot.mpr hroot)
      (monic_conjugateProduct p).ne_zero
    rw [natDegree_X_sub_C, natDegree_conjugateProduct] at hdegree
    have hd : p.natDegree ≠ 0 := by intro h; rw [h] at hdegree; norm_num at hdegree
    obtain ⟨w, hw, hwr⟩ := exists_norm_eq_rootRadius hd
    have hrad : R = p.rootRadius ^ 2 :=
      le_antisymm ((isGreatest_real_roots_conjugateProduct hd).2 hroot)
        (by simpa only [hwr] using hdisk w (isRoot_of_mem_roots hw))
    have hfilter : p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R) = p.dominantRoots := by
      ext z
      simp only [Finset.mem_filter, dominantRoots, hrad]
      exact and_congr_right fun _ => sq_eq_sq₀ (norm_nonneg _) (rootRadius_nonneg _)
    rw [hrad, rootMultiplicity_conjugateProduct, ← hrad, ← hfilter]
    apply Finset.sum_le_sum
    intro z hz
    have hmem := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    have he := hsimple z (isRoot_of_mem_roots hmem) (Finset.mem_filter.mp hz).2
    rw [he, one_pow]
  · rw [rootMultiplicity_eq_zero hroot]
    exact Nat.zero_le _

end Polynomial
