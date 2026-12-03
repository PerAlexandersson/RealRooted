/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomial radial normalization of Schur–Cohn minors

We use exactly the ascending coefficient convention of Polytool's
`exact-stability/src/parametric/schur.rs`, as recorded in
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
The matrix indices start at zero. Removing `X ^ (k * (k - 1) / 2)` from a
leading determinant is exact polynomial division, even at zero radius.
The coefficients retain their common scale; they are not made monic.
-/

@[expose] public section

noncomputable section

namespace Polynomial

open scoped ComplexConjugate

/-- The leading `k × k` block of the polynomial Schur matrix of a degree-`d`
coefficient vector `c`, in ascending order, with squared radius `X`. -/
def schurPolynomialMatrix (c : ℕ → ℂ) (d k : ℕ) : Matrix (Fin k) (Fin k) ℂ[X] :=
  fun i j => ∑ l ∈ Finset.range (min i.val j.val + 1),
    (C (conj (c (d - i.val + l)) * c (d - j.val + l)) * X ^ (d + l) -
      C (c (i.val - l) * conj (c (j.val - l))) * X ^ (i.val + j.val - l))

/-- The polynomial Schur matrix after dividing row `i` by `X ^ i`.
Its determinant is the radial minor, without division at the evaluation point. -/
def radialSchurMatrix (c : ℕ → ℂ) (d k : ℕ) : Matrix (Fin k) (Fin k) ℂ[X] :=
  fun i j => ∑ l ∈ Finset.range (min i.val j.val + 1),
    (C (conj (c (d - i.val + l)) * c (d - j.val + l)) * X ^ (d + l - i.val) -
      C (c (i.val - l) * conj (c (j.val - l))) * X ^ (j.val - l))

/-- The radial Schur leading minor `D_k`, with the common coefficient scale
retained. For `k ≤ d` this is `det G_k / X ^ (k * (k - 1) / 2)`. -/
def radialSchurMinor (c : ℕ → ℂ) (d k : ℕ) : ℂ[X] :=
  (radialSchurMatrix c d k).det

/-- Row factorization of the polynomial Schur matrix. -/
theorem schurPolynomialMatrix_eq_diagonal_mul (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d) :
    schurPolynomialMatrix c d k =
      Matrix.diagonal (fun i : Fin k => (X : ℂ[X]) ^ i.val) * radialSchurMatrix c d k := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.diagonal_mul, schurPolynomialMatrix, radialSchurMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlj : l ≤ j.val := by
    have := Finset.mem_range.1 hl
    lia
  have hid : i.val ≤ d := i.isLt.le.trans hk
  have hhigh : i.val + (d + l - i.val) = d + l := by lia
  have hlow : i.val + (j.val - l) = i.val + j.val - l := by lia
  simp only [mul_sub]
  congr 1 <;> rw [← mul_assoc, mul_comm (X ^ i.val), mul_assoc, ← pow_add]
  · rw [hhigh]
  · rw [hlow]

/-- Exact radial factorization of every leading determinant, as a polynomial
identity. In particular it survives specialization at squared radius zero. -/
theorem det_schurPolynomialMatrix (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d) :
    (schurPolynomialMatrix c d k).det =
      X ^ (k * (k - 1) / 2) * radialSchurMinor c d k := by
  have hsum : (∑ i : Fin k, i.val) = k * (k - 1) / 2 :=
    (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) k).trans (Finset.sum_range_id k)
  rw [schurPolynomialMatrix_eq_diagonal_mul c hk, Matrix.det_mul, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, hsum]
  rfl

/-- Polytool's removal of the radial monomial is exact division by a monic
polynomial, with no nonzero-radius hypothesis. -/
theorem det_schurPolynomialMatrix_divByMonic (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d) :
    (schurPolynomialMatrix c d k).det /ₘ X ^ (k * (k - 1) / 2) =
      radialSchurMinor c d k := by
  rw [det_schurPolynomialMatrix c hk, mul_divByMonic_cancel_left _ (monic_X_pow _)]

/-- At nonzero squared radius, the polynomial radial minor agrees with the
ordinary quotient of determinant values. -/
theorem eval_radialSchurMinor (c : ℕ → ℂ) {d k : ℕ} (hk : k ≤ d)
    {r : ℂ} (hr : r ≠ 0) :
    (radialSchurMinor c d k).eval r =
      ((schurPolynomialMatrix c d k).det).eval r / r ^ (k * (k - 1) / 2) := by
  rw [det_schurPolynomialMatrix c hk, eval_mul, eval_pow, eval_X,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hr)]

/-- A common coefficient scale multiplies the radial Schur matrix by its
squared complex norm. The scale is not discarded by normalization. -/
theorem radialSchurMatrix_const_mul (c : ℕ → ℂ) (d k : ℕ) (a : ℂ) :
    radialSchurMatrix (fun j => a * c j) d k =
      C (conj a * a) • radialSchurMatrix c d k := by
  apply Matrix.ext
  intro i j
  simp only [radialSchurMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    map_mul, mul_sub]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← mul_assoc, ← C_mul]
  congr 1 <;> congr 1 <;> ring

/-- The order-`k` radial minor retains the factor `‖a‖ ^ (2 * k)` under a
common scale `a` on every coefficient. This also holds for `a = 0`. -/
theorem radialSchurMinor_const_mul (c : ℕ → ℂ) (d k : ℕ) (a : ℂ) :
    radialSchurMinor (fun j => a * c j) d k =
      C ((‖a‖ : ℂ) ^ (2 * k)) * radialSchurMinor c d k := by
  rw [radialSchurMinor, radialSchurMatrix_const_mul, Matrix.det_smul,
    Fintype.card_fin, ← C_pow, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← pow_mul]
  rfl

end Polynomial
