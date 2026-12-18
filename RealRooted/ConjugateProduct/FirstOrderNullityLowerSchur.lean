/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import RealRooted.ConjugateProduct.Resultant
public import Mathlib.LinearAlgebra.Matrix.Rank
import RealRooted.ConjugateProduct.FirstOrderNullityUpperSchur
import RealRooted.ConjugateProduct.SchurDeterminantIdentity
import RealRooted.ConjugateProduct.FirstOrderNullityUpperCoefficients
import RealRooted.ConjugateProduct.FirstOrderNullityUpperReflection
import RealRooted.ConjugateProduct.FirstOrderNullityLowerSylvester
import RealRooted.ConjugateProduct.FirstOrderNullityLowerReflection

/-!
# The lower Schur nullity bound and the boundary nullity identity

The full block kernel injects back into the coefficient-product kernel.
Common-divisor relations give the lower gcd-degree bound, and boundary
multiplicities survive in the reflected gcd. Under containment the two
bounds agree, proving the Schur–Bezout nullity formula.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

open Matrix
open scoped Polynomial

namespace Polynomial

private theorem natDegree_gcd_le_finrank_ker_schur_of_degree
    {p : ℂ[X]} (hp : p ≠ 0) {n : ℕ} (hn : p.natDegree = n) {r : ℂ} (hr : r ≠ 0) :
    (EuclideanDomain.gcd p (p.reciprocalConjugate r)).natDegree ≤
      Module.finrank ℂ (LinearMap.ker
        ((schurPolynomialMatrix p.coeff n n).map (eval r)).mulVecLin) := by
  classical
  cases n with
  | zero =>
    have hd := natDegree_le_of_dvd
      (EuclideanDomain.gcd_dvd_left p (p.reciprocalConjugate r)) hp
    rw [hn] at hd
    exact hd.trans (Nat.zero_le _)
  | succ n =>
    have he := finrank_ker_schurPolynomialMatrix_eq_radial p.coeff (n + 1) le_rfl hr
    have hec := congrArg
      (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ =>
        Module.finrank ℂ (LinearMap.ker M.mulVecLin))
      (eval_radialSchurMatrix hn r)
    have hes := finrank_ker_coefficient_products_eq_sylvester
      (q := p.reciprocalConjugate r) hp hn
    have hl := natDegree_le_finrank_ker_sylvester_of_dvd hp hn
      (by simpa only [hn] using natDegree_reciprocalConjugate_le p r)
      (EuclideanDomain.gcd_dvd_left p (p.reciprocalConjugate r))
      (EuclideanDomain.gcd_dvd_right p (p.reciprocalConjugate r))
    exact hl.trans_eq (he.trans (hec.trans hes)).symm

/-- At every nonzero radius, the Schur nullity is exactly the degree of the
gcd with the original-degree reflected conjugate. No containment is needed. -/
theorem finrank_ker_schurPolynomialMatrix_eq_gcd
    {p : ℂ[X]} (hp : p ≠ 0) {r : ℂ} (hr : r ≠ 0) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map (eval r)).mulVecLin) =
      (EuclideanDomain.gcd p (p.reciprocalConjugate r)).natDegree := by
  exact le_antisymm (finrank_ker_schurPolynomialMatrix_le_gcd hp hr)
    (natDegree_gcd_le_finrank_ker_schur_of_degree hp rfl hr)

/-- Every boundary-root multiplicity contributes to Schur nullity at
positive squared radius, even if other roots are outside the disk. -/
theorem sum_le_finrank_ker_schurPolynomialMatrix
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z) ≤
      Module.finrank ℂ (LinearMap.ker
        ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
          (eval (R : ℂ))).mulVecLin) := by
  rw [finrank_ker_schurPolynomialMatrix_eq_gcd hp (Complex.ofReal_ne_zero.mpr hR.ne')]
  exact sum_le_natDegree_gcd_reciprocalConjugate hp hR

/-- The Schur–Bezout nullity identity under containment: the actual kernel
dimension is total boundary multiplicity, including repeated boundary roots. -/
theorem finrank_ker_schurPolynomialMatrix_eq_sum
    {p : ℂ[X]} (hp : p ≠ 0) {R : ℝ} (hR : 0 < R)
    (hdisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) :
    Module.finrank ℂ (LinearMap.ker
      ((schurPolynomialMatrix p.coeff p.natDegree p.natDegree).map
        (eval (R : ℂ))).mulVecLin) =
      ∑ z ∈ p.roots.toFinset.filter (fun z => ‖z‖ ^ 2 = R), p.rootMultiplicity z := by
  exact le_antisymm (finrank_ker_schurPolynomialMatrix_le_sum hp hR hdisk)
    (sum_le_finrank_ker_schurPolynomialMatrix hp hR)

end Polynomial
