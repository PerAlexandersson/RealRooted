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

The map `x ↦ (Dx,-Cx)` identifies the kernel of `AD-BC` with the kernel of
`[A B; C D]` when `C` and `D` commute and `D` is invertible. Both nullity
bounds follow from this single bijection.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- A commuting invertible lower-right block identifies the coefficient-product
kernel with the full block kernel. -/
theorem finrank_ker_mul_sub_mul_eq_fromBlocks
    (A B C D : Matrix ι ι K) (hCD : C * D = D * C) (hD : IsUnit D) :
    Module.finrank K (LinearMap.ker (A * D - B * C).mulVecLin) =
      Module.finrank K (LinearMap.ker (fromBlocks A B C D).mulVecLin) := by
  have key (x : ι → K) : fromBlocks A B C D *ᵥ Sum.elim (D *ᵥ x) (-(C *ᵥ x)) =
      Sum.elim ((A * D - B * C) *ᵥ x) 0 := by
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, ← sub_mulVec]
    · rw [mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← sub_eq_add_neg, hCD, sub_self]
  let G : (ι → K) →ₗ[K] (ι ⊕ ι → K) :=
    (LinearEquiv.sumArrowLequivProdArrow ι ι K K).symm ∘ₗ D.mulVecLin.prod (-C.mulVecLin)
  have hG (x : ι → K) : G x = Sum.elim (D *ᵥ x) (-(C *ᵥ x)) := rfl
  let F := LinearMap.codRestrict (LinearMap.ker (fromBlocks A B C D).mulVecLin)
    (G ∘ₗ (LinearMap.ker (A * D - B * C).mulVecLin).subtype) fun x => by
      have := x.property
      simp only [LinearMap.mem_ker, mulVecLin_apply] at this ⊢
      rw [LinearMap.comp_apply, Submodule.subtype_apply, hG, key, this]
      exact Sum.elim_zero_zero
  refine (LinearEquiv.ofBijective F ⟨fun x y h => ?_, fun y => ?_⟩).finrank_eq
  · exact Subtype.ext ((mulVec_injective_iff_isUnit.mpr hD)
      (funext fun i => congrArg (fun z => z.val (.inl i)) h))
  · obtain ⟨x, hx⟩ := (mulVec_surjective_iff_isUnit.mpr hD) (y.val ∘ Sum.inl)
    have hy : fromBlocks A B C D *ᵥ y.val = 0 := y.property
    have hb : C *ᵥ (y.val ∘ Sum.inl) + D *ᵥ (y.val ∘ Sum.inr) = 0 :=
      congrArg (· ∘ Sum.inr) ((fromBlocks_mulVec ..).symm.trans hy)
    have hv : y.val ∘ Sum.inr = -(C *ᵥ x) := by
      apply mulVec_injective_iff_isUnit.mpr hD
      rw [mulVec_neg, mulVec_mulVec, ← hCD, ← mulVec_mulVec, hx]
      exact eq_neg_of_add_eq_zero_right hb
    have hyx : y.val = G x := funext (Sum.rec (fun i => (congrFun hx i).symm) (congrFun hv))
    have h0 := key x
    rw [← hG, ← hyx, hy] at h0
    exact ⟨⟨x, (congrArg (· ∘ Sum.inl) h0).symm⟩, Subtype.ext hyx.symm⟩

/-- A commuting invertible lower-right block gives an injection from the
coefficient-product kernel into the full block kernel. -/
theorem finrank_ker_mul_sub_mul_le_fromBlocks
    (A B C D : Matrix ι ι K) (hCD : C * D = D * C) (hD : IsUnit D) :
    Module.finrank K (LinearMap.ker (A * D - B * C).mulVecLin) ≤
      Module.finrank K (LinearMap.ker (fromBlocks A B C D).mulVecLin) := by
  exact (finrank_ker_mul_sub_mul_eq_fromBlocks A B C D hCD hD).le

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
