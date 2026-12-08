/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import RealRooted.ConjugateProduct.FirstOrderNullityUpperBlocks

/-!
# The reverse coefficient-block kernel bound

For commuting `C,D` with `D` invertible, a vector in the block kernel is
determined by its first component. Applying `D⁻¹` to that component injects
the full block kernel into `ker(AD-BC)`.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- The block kernel injects back into the coefficient-product kernel when
the commuting lower-right coefficient block is invertible. -/
theorem finrank_ker_fromBlocks_le_mul_sub_mul
    (A B C D : Matrix ι ι K) (hCD : C * D = D * C) (hD : IsUnit D) :
    Module.finrank K (LinearMap.ker (fromBlocks A B C D).mulVecLin) ≤
      Module.finrank K (LinearMap.ker (A * D - B * C).mulVecLin) := by
  exact (finrank_ker_mul_sub_mul_eq_fromBlocks A B C D hCD hD).symm.le

end Matrix
