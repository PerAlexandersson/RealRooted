/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
import RealRooted.ConjugateProduct.FirstOrderNullityUpperBlocks
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NoncommRing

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
  let S := fromBlocks A B C D
  let H := A * D - B * C
  have hdet := (isUnit_iff_isUnit_det D).mp hD
  have hDN : D * D⁻¹ = 1 := mul_nonsing_inv D hdet
  have hND : D⁻¹ * D = 1 := nonsing_inv_mul D hdet
  have hNC : D⁻¹ * C = C * D⁻¹ := by
    calc
      _ = (D⁻¹ * C) * (D * D⁻¹) := by rw [hDN, mul_one]
      _ = D⁻¹ * (C * D) * D⁻¹ := by noncomm_ring
      _ = D⁻¹ * (D * C) * D⁻¹ := by rw [hCD]
      _ = (D⁻¹ * D) * C * D⁻¹ := by noncomm_ring
      _ = _ := by rw [hND, one_mul]
  have hv (y : LinearMap.ker S.mulVecLin) :
      y.val ∘ Sum.inr = -(C *ᵥ (D⁻¹ *ᵥ (y.val ∘ Sum.inl))) := by
    have hb : C *ᵥ (y.val ∘ Sum.inl) + D *ᵥ (y.val ∘ Sum.inr) = 0 := by
      have hy := y.property
      change S *ᵥ y.val = 0 at hy
      rw [fromBlocks_mulVec] at hy
      exact congrArg (fun f => f ∘ Sum.inr) hy
    have h := congrArg (fun v => D⁻¹ *ᵥ v) hb
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hND, one_mulVec, mulVec_zero,
      hNC, ← mulVec_mulVec] at h
    apply eq_neg_iff_add_eq_zero.mpr
    exact (add_comm _ _).trans h
  have him (y : LinearMap.ker S.mulVecLin) :
      H *ᵥ (D⁻¹ *ᵥ (y.val ∘ Sum.inl)) = 0 := by
    have ht : A *ᵥ (y.val ∘ Sum.inl) + B *ᵥ (y.val ∘ Sum.inr) = 0 := by
      have hy := y.property
      change S *ᵥ y.val = 0 at hy
      rw [fromBlocks_mulVec] at hy
      exact congrArg (fun f => f ∘ Sum.inl) hy
    rw [hv y, mulVec_neg, ← sub_eq_add_neg] at ht
    change (A * D - B * C) *ᵥ _ = 0
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec (y.val ∘ Sum.inl) D D⁻¹, hDN, one_mulVec]
    exact ht
  let F : LinearMap.ker S.mulVecLin →ₗ[K] LinearMap.ker H.mulVecLin :=
    { toFun := fun y => ⟨D⁻¹ *ᵥ (y.val ∘ Sum.inl), him y⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change D⁻¹ *ᵥ (_ + _) = _
        exact mulVec_add _ _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        change D⁻¹ *ᵥ (c • _) = _
        exact mulVec_smul _ _ _ }
  have hF : Function.Injective F := by
    intro x y h
    have hu := congrArg (fun z => D *ᵥ z.val) h
    change D *ᵥ (D⁻¹ *ᵥ (x.val ∘ Sum.inl)) =
      D *ᵥ (D⁻¹ *ᵥ (y.val ∘ Sum.inl)) at hu
    rw [mulVec_mulVec, mulVec_mulVec, hDN, one_mulVec, one_mulVec] at hu
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun hu i
    | inr i =>
      have he := (hv x).trans
        ((congrArg (fun u => -(C *ᵥ (D⁻¹ *ᵥ u))) hu).trans (hv y).symm)
      exact congrFun he i
  exact F.finrank_le_finrank_of_injective hF

end Matrix
