/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskSchurCoefficients
public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
import RealRooted.ConjugateProduct.ClosedDiskSchurKernel
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Dilation of radial Schur minors

The squared-radius convention is exactly the one used by Polytool's polynomial
Schur matrix, as recorded in RealRooted issue #2708. Dilation retains the
common coefficient scale and does not make the input polynomial monic.
-/

public noncomputable section

namespace Polynomial

open Matrix
open scoped ComplexConjugate

/-- The normalized radial minor at `r²` is the unit-radius Schur determinant
of `p(r X)`. The row and column dilation factors cancel exactly. -/
theorem eval_radialSchurMinor_sq_eq_det_unit (p : ℂ[X]) {r : ℝ} (hr : r ≠ 0)
    {k : ℕ} (hk : k ≤ p.natDegree) :
    (radialSchurMinor p.coeff p.natDegree k).eval ((r : ℂ) ^ 2) =
      (unitSchurMatrix (p.comp (C (r : ℂ) * X)) k).det := by
  let q := p.comp (C (r : ℂ) * X)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hdeg : q.natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul hrC, natDegree_X, mul_one]
  let E : Matrix (Fin k) (Fin k) ℂ := diagonal fun i => (r : ℂ) ^ i.val
  have hE : E.det ≠ 0 := by
    dsimp only [E]
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hrC
  have heq : E * (evalRingHom ((r : ℂ) ^ 2)).mapMatrix
        (radialSchurMatrix p.coeff p.natDegree k) = unitSchurMatrix q k * E := by
    apply Matrix.ext
    intro i j
    simp only [E, diagonal_mul, mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply,
      coe_evalRingHom, radialSchurMatrix, eval_finsetSum, eval_sub, eval_mul, eval_C,
      eval_pow, eval_X, unitSchurMatrix, schurKernelMatrix, schurKernelEntry, hdeg,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlij : l ≤ i.val ∧ l ≤ j.val := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] using hl
    have hi : i.val < p.natDegree := i.isLt.trans_le hk
    have hj : j.val < p.natDegree := j.isLt.trans_le hk
    have hni : p.natDegree - (i.val - l) = p.natDegree - i.val + l := by lia
    have hnj : p.natDegree - (j.val - l) = p.natDegree - j.val + l := by lia
    simp only [q, comp_C_mul_X_coeff, map_mul, map_pow, Complex.conj_ofReal, hni, hnj]
    have hh : (r : ℂ) ^ i.val * ((r : ℂ) ^ 2) ^ (p.natDegree + l - i.val) =
        (r : ℂ) ^ (p.natDegree - i.val + l) *
          (r : ℂ) ^ (p.natDegree - j.val + l) * (r : ℂ) ^ j.val := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      lia
    have hl : (r : ℂ) ^ i.val * ((r : ℂ) ^ 2) ^ (j.val - l) =
        (r : ℂ) ^ (i.val - l) * (r : ℂ) ^ (j.val - l) * (r : ℂ) ^ j.val := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      lia
    linear_combination
      (conj (p.coeff (p.natDegree - i.val + l)) *
        p.coeff (p.natDegree - j.val + l)) * hh -
      (p.coeff (i.val - l) * conj (p.coeff (j.val - l))) * hl
  have hd := congrArg Matrix.det heq
  rw [det_mul, det_mul, ← RingHom.map_det] at hd
  apply mul_left_cancel₀ hE
  exact hd.trans (mul_comm _ _)

end Polynomial
