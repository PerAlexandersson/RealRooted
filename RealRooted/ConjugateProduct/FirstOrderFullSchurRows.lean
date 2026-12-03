/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderFullRows
public import RealRooted.ConjugateProduct.FirstOrderRows
public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# The full first-order rows for the polynomial Schur matrix

The coefficient vector is ascending, indices are zero-based, and `R` is
the squared radius. All epsilon coefficients and their common scale are
retained. The constant and tangent matrices are Hermitian at real radii.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

@[expose] public noncomputable section

namespace Polynomial

open Matrix
open scoped ComplexConjugate

/-- The complete first-order row of order `k` for the code's Schur matrix.
The determinant is divided by exactly `R^(k(k-1)/2)`. -/
def firstOrderFullSchurRow (p : ℂ[X]) (k : ℕ) (R : ℝ) : ℝ[X] :=
  firstOrderFullRow
    ((schurPolynomialMatrix p.coeff p.natDegree k).map (eval (R : ℂ)))
    (firstOrderSchurVariation (schurPolynomialMatrix p.coeff p.natDegree k) (R : ℂ)) R

/-- Restriction to a leading block preserves the code's polynomial Schur
matrix, including its zero-based exponents. -/
theorem schurPolynomialMatrix_submatrix (c : ℕ → ℂ) (d : ℕ) {n k : ℕ} (hk : k ≤ n) :
    (schurPolynomialMatrix c d n).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      schurPolynomialMatrix c d k := by
  ext i j
  rfl

/-- The first variation commutes with leading-block restriction because
the diagonal indices start at zero in both matrices. -/
theorem firstOrderSchurVariation_submatrix {n k : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ[X]) (hk : k ≤ n) (R : ℂ) :
    (firstOrderSchurVariation G R).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      firstOrderSchurVariation (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) R := by
  ext i j
  rfl

/-- Conjugation interchanges the row and column of the polynomial Schur
matrix, before any specialization or determinant is taken. -/
theorem map_conj_schurPolynomialMatrix_apply (c : ℕ → ℂ) (d k : ℕ) (i j : Fin k) :
    ((schurPolynomialMatrix c d k) i j).map (starRingEnd ℂ) =
      (schurPolynomialMatrix c d k) j i := by
  simp only [schurPolynomialMatrix, Polynomial.map_sum, Polynomial.map_sub,
    Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, Complex.conj_conj,
    min_comm j.val i.val]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Nat.add_comm i.val j.val]
  ring

private theorem isHermitian_eval_of_map_conj {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℂ[X])
    (hG : ∀ i j, (G i j).map (starRingEnd ℂ) = G j i) (R : ℝ) :
    (G.map (eval (R : ℂ))).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h := eval_map_apply (p := G j i) (starRingEnd ℂ) (R : ℂ)
  rw [hG j i] at h
  change (G i j).eval (conj (R : ℂ)) = conj ((G j i).eval (R : ℂ)) at h
  rw [Complex.conj_ofReal] at h
  exact h.symm

/-- The evaluated Schur matrix is Hermitian at every real squared radius. -/
theorem isHermitian_eval_schurPolynomialMatrix (c : ℕ → ℂ) (d k : ℕ) (R : ℝ) :
    ((schurPolynomialMatrix c d k).map (eval (R : ℂ))).IsHermitian :=
  isHermitian_eval_of_map_conj _ (map_conj_schurPolynomialMatrix_apply c d k) R

/-- The entrywise radial derivative of the Schur matrix is Hermitian at
every real squared radius. -/
theorem isHermitian_eval_derivative_schurPolynomialMatrix
    (c : ℕ → ℂ) (d k : ℕ) (R : ℝ) :
    ((schurPolynomialMatrix c d k).map (fun q => q.derivative.eval (R : ℂ))).IsHermitian := by
  apply isHermitian_eval_of_map_conj ((schurPolynomialMatrix c d k).map derivative)
  intro i j
  exact ((derivative_map _ _).symm.trans
    (congrArg derivative (map_conj_schurPolynomialMatrix_apply c d k i j)))

/-- The code's corrected radial variation is Hermitian at every real
squared radius, with the zero-based diagonal correction. -/
theorem isHermitian_firstOrderSchurVariation (c : ℕ → ℂ) (d k : ℕ) (R : ℝ) :
    (firstOrderSchurVariation (schurPolynomialMatrix c d k) (R : ℂ)).IsHermitian := by
  let A := (schurPolynomialMatrix c d k).map (eval (R : ℂ))
  let V := (schurPolynomialMatrix c d k).map (fun q => q.derivative.eval (R : ℂ))
  let J : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i => (i.val : ℂ)
  have hA := isHermitian_eval_schurPolynomialMatrix c d k R
  have hV := isHermitian_eval_derivative_schurPolynomialMatrix c d k R
  have hJ : J.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    exact star_natCast i.val
  rw [firstOrderSchurVariation_eq]
  change (((2 * (R : ℂ)) • V - J * A - A * J)ᴴ = _)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hJ.eq, hA.eq, hV.eq]
  simp only [map_mul, map_ofNat, Complex.star_def, Complex.conj_ofReal]
  change (2 * (R : ℂ)) • V - A * J - J * A =
    (2 * (R : ℂ)) • V - J * A - A * J
  abel

end Polynomial
