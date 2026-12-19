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
  have hE : E.det ≠ 0 := by simp [E, det_diagonal, Finset.prod_eq_zero_iff, hrC]
  have key : ∀ a b c d e : ℕ, a + 2 * b = c + d + e →
      (r : ℂ) ^ a * ((r : ℂ) ^ 2) ^ b = (r : ℂ) ^ c * (r : ℂ) ^ d * (r : ℂ) ^ e :=
    fun a b c d e h => by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, h]
  have heq : E * (evalRingHom ((r : ℂ) ^ 2)).mapMatrix
        (radialSchurMatrix p.coeff p.natDegree k) = unitSchurMatrix q k * E := by
    ext i j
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
    linear_combination
      (conj (p.coeff (p.natDegree - i.val + l)) * p.coeff (p.natDegree - j.val + l)) *
        key i.val (p.natDegree + l - i.val) (p.natDegree - i.val + l)
          (p.natDegree - j.val + l) j.val (by lia) -
      (p.coeff (i.val - l) * conj (p.coeff (j.val - l))) *
        key i.val (j.val - l) (i.val - l) (j.val - l) j.val (by lia)
  have hd := congrArg Matrix.det heq
  rw [det_mul, det_mul, ← RingHom.map_det] at hd
  exact mul_left_cancel₀ hE (hd.trans (mul_comm _ _))

end Polynomial
