/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskSchurKernel
public import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Ring

/-!
# Schur-transform coefficients and unit-radius leading matrices

The normalization is that of the polynomial Schur matrix in
https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

@[expose] public noncomputable section

namespace Polynomial

open scoped ComplexConjugate

/-- The unit-radius Schur matrix, with the original coefficient scale. -/
def unitSchurMatrix (p : ℂ[X]) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  schurKernelMatrix (fun j => p.coeff (p.natDegree - j)) p.coeff k

/-- The real first pivot in the Schur criterion. -/
def schurPivot (p : ℂ[X]) : ℝ := ‖p.leadingCoeff‖ ^ 2 - ‖p.coeff 0‖ ^ 2

/-- The coefficients of the Schur transform in the original degree stratum. -/
theorem coeff_schurTransform_of_lt (p : ℂ[X]) {j : ℕ} (hj : j < p.natDegree) :
    p.schurTransform.coeff j = conj p.leadingCoeff * p.coeff (j + 1) -
      p.coeff 0 * conj (p.coeff (p.natDegree - (j + 1))) := by
  rw [schurTransform, coeff_divX, coeff_sub, coeff_C_mul, coeff_C_mul, conjReverse,
    coeff_reverse, natDegree_map, revAt_le (by lia), coeff_map]

/-- The complex expression for the first pivot is real, with its exact norm scale. -/
theorem ofReal_schurPivot (p : ℂ[X]) :
    (p.schurPivot : ℂ) =
      conj p.leadingCoeff * p.leadingCoeff - p.coeff 0 * conj (p.coeff 0) := by
  rw [schurPivot, Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.mul_conj]

/-- Positivity of the first pivot is exactly the first Schur inequality. -/
theorem schurPivot_pos_iff (p : ℂ[X]) :
    0 < p.schurPivot ↔ ‖p.coeff 0‖ < ‖p.leadingCoeff‖ := by
  unfold schurPivot
  constructor <;> intro h <;> nlinarith [norm_nonneg p.leadingCoeff, norm_nonneg (p.coeff 0)]

/-- The leading coefficient of the Schur transform is the first pivot. -/
theorem leadingCoeff_schurTransform_eq {p : ℂ[X]}
    (h : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) (hd : p.natDegree ≠ 0) :
    p.schurTransform.leadingCoeff = (p.schurPivot : ℂ) := by
  rw [leadingCoeff, natDegree_schurTransform h,
    coeff_schurTransform_of_lt p (by lia), Nat.sub_add_cancel (by lia),
    Nat.sub_self, ← leadingCoeff, ofReal_schurPivot]

/-- A strict first Schur inequality makes the transform nonzero, including in degree one. -/
theorem schurTransform_ne_zero_of_norm_lt {p : ℂ[X]}
    (h : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) (hd : p.natDegree ≠ 0) :
    p.schurTransform ≠ 0 := by
  apply leadingCoeff_ne_zero.1
  rw [leadingCoeff_schurTransform_eq h hd, Complex.ofReal_ne_zero]
  exact (schurPivot_pos_iff p).2 h |>.ne'

/-- The determinant of the first leading block is the first pivot. -/
theorem det_unitSchurMatrix_one (p : ℂ[X]) :
    (unitSchurMatrix p 1).det = (p.schurPivot : ℂ) := by
  rw [Matrix.det_unique]
  change schurKernelEntry (fun j => p.coeff (p.natDegree - j)) p.coeff 0 0 = _
  simp only [schurKernelEntry, Nat.min_self, zero_add, Finset.sum_range_one, Nat.sub_zero,
    ofReal_schurPivot, coeff_natDegree]

/-- The Schur transform acts on the two coefficient sequences by the exact
kernel transformation, without making the polynomial monic. -/
theorem unitSchurMatrix_schurTransform {p : ℂ[X]}
    (h : ‖p.coeff 0‖ < ‖p.leadingCoeff‖) {k : ℕ}
    (hk : k ≤ p.schurTransform.natDegree) :
    unitSchurMatrix p.schurTransform k =
      schurKernelMatrix
        (fun j => conj p.leadingCoeff * p.coeff (p.natDegree - j) -
          p.coeff 0 * conj (p.coeff j))
        (fun j => conj p.leadingCoeff * p.coeff (j + 1) -
          p.coeff 0 * conj (p.coeff (p.natDegree - (j + 1)))) k := by
  have hd := natDegree_schurTransform h
  have hup (j : ℕ) (hj : j < k) :
      p.schurTransform.coeff (p.schurTransform.natDegree - j) =
        conj p.leadingCoeff * p.coeff (p.natDegree - j) -
          p.coeff 0 * conj (p.coeff j) := by
    rw [hd, coeff_schurTransform_of_lt p (by lia)]
    have he : p.natDegree - 1 - j + 1 = p.natDegree - j := by lia
    rw [he, Nat.sub_sub_self (by lia)]
  apply Matrix.ext
  intro i j
  simp only [unitSchurMatrix, schurKernelMatrix]
  unfold schurKernelEntry
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [hup _ (by lia), hup _ (by lia), coeff_schurTransform_of_lt p (by lia),
    coeff_schurTransform_of_lt p (by lia)]

end Polynomial
