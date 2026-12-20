/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

/-!
# An eigenvalue bound from weighted column sums

The finite weighted triangle-inequality argument applies over any normed field.
It is the finite-dimensional step in a polynomial root-disk argument.
-/

public section

namespace Matrix

/-- Strict positive weighted column bounds bound the norm of any scalar admitting
an explicit nonzero eigenvector. -/
theorem norm_lt_of_weighted_column_sum_lt
    {K ι : Type*} [NormedField K] [Fintype ι]
    (A : Matrix ι ι K) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (r : ℝ) (hcol : ∀ j, ∑ i, w i * ‖A i j‖ < r * w j)
    (μ : K) (v : ι → K) (hv : ∃ j, v j ≠ 0)
    (heig : ∀ i, μ * v i = ∑ j, A i j * v j) : ‖μ‖ < r := by
  classical
  obtain ⟨j₀, hj₀⟩ := hv
  have hV : 0 < ∑ j, w j * ‖v j‖ :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (norm_nonneg _))
      ⟨j₀, Finset.mem_univ _, mul_pos (hw _) (norm_pos_iff.mpr hj₀)⟩
  refine lt_of_mul_lt_mul_right (a := ∑ j, w j * ‖v j‖) ?_ hV.le
  calc ‖μ‖ * ∑ j, w j * ‖v j‖ = ∑ i, w i * ‖∑ j, A i j * v j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← heig, norm_mul]; ring
    _ ≤ ∑ i, ∑ j, w i * ‖A i j‖ * ‖v j‖ :=
        Finset.sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i).le).trans_eq
            (by simp only [Finset.mul_sum, norm_mul, mul_assoc])
    _ = ∑ j, (∑ i, w i * ‖A i j‖) * ‖v j‖ := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ < ∑ j, (r * w j) * ‖v j‖ :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hcol j).le (norm_nonneg _))
          ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_right (hcol j₀) (norm_pos_iff.mpr hj₀)⟩
    _ = r * ∑ j, w j * ‖v j‖ := by simp only [Finset.mul_sum, mul_assoc]

end Matrix
