/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderRows
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Real coefficient rows of the normalized affine Schur pencil

We retain all coefficients, including zeros, and the original common scale.
For Hermitian constant and variation matrices the determinant is real at
real epsilon, so real descent is the exact row used by Polytool.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

@[expose] public noncomputable section

namespace Polynomial

/-- The real coefficient row of `det(G + ε L) / R^(k(k-1)/2)`. The radius
is squared, indices start at zero, and coefficients are not truncated. -/
def firstOrderFullRow {k : ℕ} (G L : Matrix (Fin k) (Fin k) ℂ) (R : ℝ) : ℝ[X] :=
  lsum (fun i => (monomial i).comp Complex.reLm) (firstOrderMinor G L (R : ℂ))

/-- Real descent retains the real part of each coefficient of the entire
normalized affine determinant. -/
theorem coeff_firstOrderFullRow {k : ℕ} (G L : Matrix (Fin k) (Fin k) ℂ) (R : ℝ)
    (i : ℕ) :
    (firstOrderFullRow G L R).coeff i = ((firstOrderMinor G L (R : ℂ)).coeff i).re := by
  have he (q : ℂ[X]) :
      (lsum (fun j => (monomial j).comp Complex.reLm) q : ℝ[X]).coeff i =
        (q.coeff i).re := by
    induction q using Polynomial.induction_on' with
    | add q s ihq ihs =>
      simp only [map_add, coeff_add, Complex.add_re, ihq, ihs]
    | monomial j a =>
      by_cases hij : j = i
      · subst j
        simp [lsum_apply]
      · simp [lsum_apply, Ne.symm hij]
  exact he _

/-- The complete row of order `k` has degree at most `k`, including when
its leading coefficients or the entire polynomial vanish. -/
theorem natDegree_firstOrderFullRow_le {k : ℕ} (G L : Matrix (Fin k) (Fin k) ℂ) (R : ℝ) :
    (firstOrderFullRow G L R).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_firstOrderFullRow, coeff_eq_zero_of_natDegree_lt
    ((natDegree_firstOrderMinor_le G L (R : ℂ)).trans_lt hi), Complex.zero_re]

/-- Evaluation of the full real row is the real part of the normalized
affine determinant evaluated at a real epsilon. -/
theorem eval_firstOrderFullRow {k : ℕ} (G L : Matrix (Fin k) (Fin k) ℂ) (R ε : ℝ) :
    (firstOrderFullRow G L R).eval ε =
      ((G + (ε : ℂ) • L).det / (R : ℂ) ^ (k * (k - 1) / 2)).re := by
  have he (q : ℂ[X]) :
      (lsum (fun j => (monomial j).comp Complex.reLm) q : ℝ[X]).eval ε =
        (q.eval (ε : ℂ)).re := by
    induction q using Polynomial.induction_on' with
    | add q s ihq ihs =>
      simp only [map_add, eval_add, Complex.add_re, ihq, ihs]
    | monomial j a =>
      simp [lsum_apply, Complex.mul_re, ← Complex.ofReal_pow]
  exact (he _).trans (congrArg Complex.re (eval_firstOrderMinor G L (R : ℂ) (ε : ℂ)))

end Polynomial
