/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Cryer
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Cryer.Strict
import RealRooted.Mathlib.LinearAlgebra.Matrix.SignRegularStrictification
public import RealRooted.Mathlib.Topology.Instances.Matrix.Determinant

/-!
# The nonsingular finite Cryer closure

This leaf turns nonnegative initial-column minors of a nonsingular
lower-triangular matrix into total nonnegativity. The proof strictifies the
consecutive minors by Gaussian multiplication, applies the strict
consecutive-column criterion, and passes to the Gaussian limit.
-/

public section

open Filter Topology

namespace Matrix

/-- A nonsingular lower-triangular real matrix with nonnegative initial-column
minors is totally nonnegative. -/
theorem HasNonnegInitialColumnMinors.isTotallyNonneg_of_upper_zero_of_det_ne_zero
    {N : Nat} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.HasNonnegInitialColumnMinors)
    (hupper : ∀ i j, i < j → A i j = 0) (hdet : A.det ≠ 0) :
    A.IsTotallyNonneg := by
  have hAinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  intro k rows cols hrows hcols
  have hDlim : Tendsto (fun a : ℝ => ((gaussianMatrix N a * A).submatrix rows cols).det) atTop
      (𝓝 ((A.submatrix rows cols).det)) :=
    ((continuous_id.matrix_submatrix rows cols).matrix_det.continuousAt.tendsto).comp
      (tendsto_gaussianMatrix_mul_atTop A)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hDlim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  refine (pos_minor_of_pos_consecutive_column_minors (gaussianMatrix N a * A) ?_ rows cols
    hrows hcols).le
  intro m c hmc sourceRows hsourceRows
  exact det_gaussianMatrix_mul_pos_of_fixed_column_minors hAinj ha hsourceRows
    ((Fin.strictMono_castLE hmc).comp (Fin.strictMono_natAdd c)) fun sourceRows' hsourceRows' =>
    hA.consecutiveColumnMinor_nonneg A hupper hdet hmc sourceRows' hsourceRows'

end Matrix
