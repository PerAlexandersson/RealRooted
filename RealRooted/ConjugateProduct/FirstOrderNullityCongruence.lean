/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Constant congruences of polynomial matrix curves

Evaluation and differentiation commute with a constant congruence, and
an invertible constant congruence preserves determinant root orders.
These identities transport a kernel-adapted block calculation back to
the original polynomial curve without discarding its coefficient scale.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

open Matrix
open scoped Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- Evaluation commutes with congruence by a constant complex matrix. -/
theorem map_eval_conjTranspose_mul_mul (G : Matrix ι ι ℂ[X]) (U : Matrix ι ι ℂ)
    (r : ℂ) :
    ((Uᴴ.map Polynomial.C) * G * U.map Polynomial.C).map (Polynomial.eval r) =
      Uᴴ * G.map (Polynomial.eval r) * U := by
  classical
  have hC (A : Matrix ι ι ℂ) :
      (Polynomial.evalRingHom r).mapMatrix (A.map Polynomial.C) = A := by
    apply Matrix.ext
    intro i j
    exact Polynomial.eval_C
  change (Polynomial.evalRingHom r).mapMatrix _ = _
  rw [map_mul, map_mul, hC, hC]
  rfl

/-- The polynomial derivative commutes with constant congruence. -/
theorem map_derivative_conjTranspose_mul_mul (G : Matrix ι ι ℂ[X]) (U : Matrix ι ι ℂ) :
    ((Uᴴ.map Polynomial.C) * G * U.map Polynomial.C).map Polynomial.derivative =
      (Uᴴ.map Polynomial.C) * G.map Polynomial.derivative * U.map Polynomial.C := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Polynomial.derivative_sum,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_zero,
    zero_add, add_zero, Finset.sum_mul]

/-- An invertible constant congruence preserves every determinant root
order, including the zero-determinant convention. -/
theorem rootMultiplicity_det_conjTranspose_mul_mul
    [DecidableEq ι]
    (G : Matrix ι ι ℂ[X]) (U : Matrix ι ι ℂ) (hU : IsUnit U) (r : ℂ) :
    (((Uᴴ.map Polynomial.C) * G * U.map Polynomial.C).det).rootMultiplicity r =
      G.det.rootMultiplicity r := by
  have hdet (A : Matrix ι ι ℂ) : (A.map Polynomial.C).det = Polynomial.C A.det :=
    (RingHom.map_det Polynomial.C A).symm
  have hUdet : U.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det U).mp hU)
  have hstar : Uᴴ.det ≠ 0 := by
    rw [det_conjTranspose]
    exact star_ne_zero.mpr hUdet
  rw [det_mul, det_mul, hdet, hdet]
  rw [mul_comm (Polynomial.C Uᴴ.det * G.det), ← mul_assoc, ← Polynomial.C_mul]
  exact Polynomial.rootMultiplicity_C_mul (mul_ne_zero hUdet hstar)

end Matrix
