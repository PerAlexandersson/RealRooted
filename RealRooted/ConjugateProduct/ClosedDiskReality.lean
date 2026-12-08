/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskRealMinors
public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Real coefficients of the polynomial Schur minors

The real radial minors used in the closed-disk chain embed back to the exact
polynomial determinants used by Polytool, including at squared radius zero.
Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open scoped ComplexConjugate

/-- Conjugation of a polynomial Schur entry interchanges its row and column. -/
theorem map_conj_schurPolynomialMatrix_entry (c : ℕ → ℂ) (d k : ℕ)
    (i j : Fin k) :
    ((schurPolynomialMatrix c d k) i j).map (starRingEnd ℂ) =
      (schurPolynomialMatrix c d k) j i := by
  simp only [schurPolynomialMatrix, Polynomial.map_sum, Polynomial.map_sub,
    Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, Complex.conj_conj,
    min_comm j.val i.val]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Nat.add_comm i.val j.val]
  ring

/-- Conjugation fixes every normalized radial Schur minor as a polynomial. -/
theorem map_conj_radialSchurMinor (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d) :
    (radialSchurMinor c d k).map (starRingEnd ℂ) = radialSchurMinor c d k := by
  have hG : ((schurPolynomialMatrix c d k).det).map (starRingEnd ℂ) =
      (schurPolynomialMatrix c d k).det := by
    change (mapRingHom (starRingEnd ℂ)) (schurPolynomialMatrix c d k).det = _
    rw [RingHom.map_det]
    have he : (mapRingHom (starRingEnd ℂ)).mapMatrix (schurPolynomialMatrix c d k) =
        (schurPolynomialMatrix c d k).transpose := by
      apply Matrix.ext
      intro i j
      exact map_conj_schurPolynomialMatrix_entry c d k i j
    rw [he, Matrix.det_transpose]
  have he := congrArg (Polynomial.map (starRingEnd ℂ)) (det_schurPolynomialMatrix c hk)
  rw [hG, Polynomial.map_mul, Polynomial.map_pow, map_X,
    det_schurPolynomialMatrix c hk] at he
  exact ((mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero : (X : ℂ[X]) ≠ 0))) he).symm

/-- Every radial-minor coefficient has zero imaginary part. -/
theorem radialSchurMinor_coeff_im (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d) (i : ℕ) :
    ((radialSchurMinor c d k).coeff i).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  exact (coeff_map (starRingEnd ℂ) i).symm.trans
    (congrArg (fun q : ℂ[X] => q.coeff i) (map_conj_radialSchurMinor c hk))

/-- Real descent recovers the exact radial minor, rather than only its real
values on positive radii. Thus the closed-disk chain uses the code's `D_k`. -/
theorem map_realRadialSchurMinor (p : ℂ[X]) {k : ℕ} (hk : k ≤ p.natDegree) :
    (realRadialSchurMinor p k).map Complex.ofRealHom =
      radialSchurMinor p.coeff p.natDegree k := by
  ext i
  rw [coeff_map, coeff_realRadialSchurMinor]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · change 0 = ((radialSchurMinor p.coeff p.natDegree k).coeff i).im
    exact (radialSchurMinor_coeff_im p.coeff hk i).symm

end Polynomial
