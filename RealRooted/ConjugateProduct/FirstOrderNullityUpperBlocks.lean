/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kernel bounds for commuting coefficient blocks

The map `x ↦ (Dx,-Cx)` injects the kernel of `AD-BC` into the kernel of
`[A B; C D]` when `C` and `D` commute and `D` is invertible. This transports
Sylvester nullity bounds to Schur coefficient products.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A commuting invertible lower-right block gives an injection from the
coefficient-product kernel into the full block kernel. -/
theorem finrank_ker_mul_sub_mul_le_fromBlocks
    (A B C D : Matrix ι ι K) (hCD : C * D = D * C) (hD : IsUnit D) :
    Module.finrank K (LinearMap.ker (A * D - B * C).mulVecLin) ≤
      Module.finrank K (LinearMap.ker (fromBlocks A B C D).mulVecLin) := by
  let H := A * D - B * C
  let S := fromBlocks A B C D
  have hzero (x : LinearMap.ker H.mulVecLin) :
      S *ᵥ Sum.elim (D *ᵥ x.val) (-(C *ᵥ x.val)) = 0 := by
    rw [fromBlocks_mulVec]
    have ht : A *ᵥ (D *ᵥ x.val) + B *ᵥ (-(C *ᵥ x.val)) = 0 := by
      rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, ← sub_mulVec]
      exact x.property
    have hb : C *ᵥ (D *ᵥ x.val) + D *ᵥ (-(C *ᵥ x.val)) = 0 := by
      rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, hCD, sub_self]
    change Sum.elim _ _ = _
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, ht, hb, Sum.elim_zero_zero]
  let F : LinearMap.ker H.mulVecLin →ₗ[K] LinearMap.ker S.mulVecLin :=
    { toFun := fun x => ⟨Sum.elim (D *ᵥ x.val) (-(C *ᵥ x.val)), hzero x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext i
        cases i <;> simp [mulVec_add, add_comm]
      map_smul' := by
        intro a x
        apply Subtype.ext
        funext i
        cases i <;> simp [mulVec_smul] }
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply (mulVec_injective_iff_isUnit.mpr hD)
    exact funext fun i => congrArg (fun z => z.val (.inl i)) h
  exact F.finrank_le_finrank_of_injective hF

omit [DecidableEq ι] in
/-- Simultaneous reindexing preserves matrix nullity. -/
theorem finrank_ker_submatrix_equiv {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K) (e : κ ≃ ι) :
    Module.finrank K (LinearMap.ker (A.submatrix e e).mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) := by
  classical
  have h₁ := (A.submatrix e e).mulVecLin.finrank_range_add_finrank_ker
  have h₂ := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h₁ h₂
  change (A.submatrix e e).rank + _ = Fintype.card κ at h₁
  change A.rank + _ = Fintype.card ι at h₂
  rw [rank_submatrix, Fintype.card_congr e] at h₁
  exact Nat.add_left_cancel (h₁.trans h₂.symm)

end Matrix
