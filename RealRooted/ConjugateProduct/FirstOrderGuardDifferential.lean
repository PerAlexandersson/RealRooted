/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.FirstOrderRows
import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.RingTheory.Derivation.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The first coefficient of a normalized Schur variation

Jacobi's formula applies at singular matrices as well. The diagonal correction
in `2 R G' - J G - G J` cancels the derivative of the radial monomial.
Thus the coefficient of epsilon is exactly `2 R D'(R)`, with no division by
the determinant and no simplicity assumption.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

namespace Polynomial

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- Jacobi's formula for a polynomial matrix, evaluated at an arbitrary point.
The adjugate formula includes singular matrices. -/
theorem eval_derivative_det_eq_trace (G : Matrix (Fin k) (Fin k) K[X]) (r : K) :
    G.det.derivative.eval r =
      ((G.map (eval r)).adjugate * (G.map (fun p => p.derivative.eval r))).trace := by
  have h := (derivative' (R := K)).leibniz_det G
  change G.det.derivative = (G.adjugate * G.map derivative).trace at h
  rw [h]
  change (evalRingHom r) _ = _
  rw [AddMonoidHom.map_trace (evalRingHom r), ← RingHom.mapMatrix_apply,
    map_mul, RingHom.map_adjugate]
  rfl

/-- The first coefficient of an affine determinant is its adjugate pairing
with the linear variation. No nonsingularity hypothesis is required. -/
theorem coeff_det_X_add_C_one (L G : Matrix (Fin k) (Fin k) K) :
    (Matrix.det ((X : K[X]) • L.map C + G.map C)).coeff 1 =
      (G.adjugate * L).trace := by
  have h := eval_derivative_det_eq_trace ((X : K[X]) • L.map C + G.map C) 0
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at h
  simp only [zero_add, Nat.cast_zero, mul_one] at h
  have he : (((X : K[X]) • L.map C + G.map C).map (eval 0)) = G := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      eval_add, eval_mul, eval_X, eval_C, zero_mul, zero_add]
  have hd : (((X : K[X]) • L.map C + G.map C).map
      (fun p => p.derivative.eval 0)) = L := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      derivative_add, derivative_mul, derivative_X, derivative_C, mul_zero,
      one_mul, add_zero, eval_C]
  rwa [he, hd] at h

/-- The diagonal conjugation correction subtracts twice its trace from the
logarithmic determinant variation, including at a singular constant matrix. -/
theorem trace_adjugate_firstOrderSchurVariation
    (G : Matrix (Fin k) (Fin k) K[X]) (r : K) :
    ((G.map (eval r)).adjugate * firstOrderSchurVariation G r).trace =
      2 * r * G.det.derivative.eval r -
        2 * (∑ i : Fin k, (i.val : K)) * G.det.eval r := by
  let A := G.map (eval r)
  let J : Matrix (Fin k) (Fin k) K := diagonal fun i => (i.val : K)
  have he : A.det = G.det.eval r := (RingHom.map_det (evalRingHom r) G).symm
  rw [firstOrderSchurVariation_eq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
    trace_sub, trace_sub, trace_smul]
  change 2 * r * (A.adjugate * G.map (fun p => p.derivative.eval r)).trace -
    (A.adjugate * (J * A)).trace - (A.adjugate * (A * J)).trace = _
  have hleft : (A.adjugate * (J * A)).trace = A.det * J.trace := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, mul_adjugate,
      Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
  have hright : (A.adjugate * (A * J)).trace = A.det * J.trace := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
  rw [hleft, hright, ← eval_derivative_det_eq_trace, he]
  simp only [J, trace_diagonal]
  ring

/-- Exact radial normalization cancels the diagonal correction. This is the
code's identity `E_{k,1} = 2 R D_k'(R)` for every nonzero squared radius. -/
theorem coeff_firstOrderMinor_one_eq_two_mul_derivative
    (G : Matrix (Fin k) (Fin k) K[X]) {D : K[X]}
    (hD : G.det = X ^ (k * (k - 1) / 2) * D) {r : K} (hr : r ≠ 0) :
    (firstOrderMinor (G.map (eval r)) (firstOrderSchurVariation G r) r).coeff 1 =
      2 * r * D.derivative.eval r := by
  let m := k * (k - 1) / 2
  have hs : (∑ i : Fin k, (i.val : K)) = (m : K) := by
    rw [← Nat.cast_sum]
    exact congrArg (fun n : ℕ => (n : K))
      ((Fin.sum_univ_eq_sum_range (fun i : ℕ => i) k).trans (Finset.sum_range_id k))
  rw [firstOrderMinor, coeff_C_mul, coeff_det_X_add_C_one,
    trace_adjugate_firstOrderSchurVariation, hs, hD, derivative_mul]
  simp only [eval_add, eval_mul, eval_pow, eval_X]
  change (r ^ m)⁻¹ *
    (2 * r * ((X ^ m).derivative.eval r * D.eval r + r ^ m * D.derivative.eval r) -
      2 * (m : K) * (r ^ m * D.eval r)) = _
  have hp : r * (X ^ m : K[X]).derivative.eval r = (m : K) * r ^ m := by
    cases m with
    | zero => simp only [pow_zero, derivative_one, eval_zero, mul_zero, Nat.cast_zero,
        zero_mul]
    | succ n =>
      rw [derivative_X_pow_succ]
      simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring
  field_simp
  linear_combination 2 * D.eval r * hp

end Polynomial
