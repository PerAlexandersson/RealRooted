module

public import RealRooted.CommonInterleaver.RightPencil
public import RealRooted.LiuOppositeSigns
public import RealRooted.LiuOppositeSigns.NoCommonRoots
public import RealRooted.Compatibility.Pair

/-!
# Common-root deletion for Liu's opposite-sign theorem

This module isolates the algebraic reduction that deletes a shared linear
factor and restores the original compatible pair afterward.
-/

@[expose] public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

/-- If two compatible polynomials have a common root, deleting that shared
linear factor preserves compatibility. -/
theorem compatible_deleteRootFactor_of_common_root {f g : ℝ[X]} {r : ℝ}
    (h : Compatible f g) (hrf : f.IsRoot r) (hrg : g.IsRoot r) :
    Compatible (deleteRootFactor f r) (deleteRootFactor g r) := by
  intro α β hα hβ
  have hfactor : C α * f + C β * g = (X - C r) *
      (C α * deleteRootFactor f r + C β * deleteRootFactor g r) := by
    linear_combination (-C α) * factor_deleteRootFactor_of_isRoot hrf -
      C β * factor_deleteRootFactor_of_isRoot hrg
  have hne := X_sub_C_ne_zero r
  rcases h α β hα hβ with h0 | ⟨h1, h2⟩
  · exact Or.inl ((mul_eq_zero.mp (hfactor ▸ h0)).resolve_left hne)
  · rw [hfactor] at h1 h2
    exact Or.inr ⟨right_ne_zero_of_mul h1,
      (splits_mul_iff_right hne (Polynomial.Splits.X_sub_C r)).mp h2⟩

/-- Common-root branch for the unreduced Liu statement: peel one common
linear factor and require compatibility of the cofactors. -/
def CommonRootDeletionCompatibleBranch (f g : ℝ[X]) : Prop :=
  ∃ r : ℝ, f.IsRoot r ∧ g.IsRoot r ∧
    Compatible (deleteRootFactor f r) (deleteRootFactor g r)

namespace CommonRootDeletionCompatibleBranch

theorem compatible {f g : ℝ[X]}
    (h : CommonRootDeletionCompatibleBranch f g) :
    Compatible f g := by
  rcases h with ⟨r, hfr, hgr, hcompat⟩
  have hmul :=
    hcompat.mul_common_factor
      (d := X - C r)
      (Polynomial.Splits.X_sub_C r)
  have hf_def : (X - C r) * deleteRootFactor f r = f :=
    factor_deleteRootFactor_of_isRoot hfr
  have hg_def : (X - C r) * deleteRootFactor g r = g :=
    factor_deleteRootFactor_of_isRoot hgr
  simpa [hf_def, hg_def] using hmul

/-- Compatible polynomials with a common root satisfy the common-root deletion
branch. -/
theorem of_compatible_of_not_noCommonRoots {f g : ℝ[X]}
    (hcompat : Compatible f g) (hno : ¬ NoCommonRoots f g) :
    CommonRootDeletionCompatibleBranch f g := by
  rcases exists_common_root_of_not_noCommonRoots hno with ⟨r, hfr, hgr⟩
  exact ⟨r, hfr, hgr,
    compatible_deleteRootFactor_of_common_root hcompat hfr hgr⟩

end CommonRootDeletionCompatibleBranch

/-- Corrected unreduced branch predicate: either Liu's no-common largest-root
branch holds, or a common root can be peeled and the cofactors are compatible.
-/
def RootCountBranchesWithCommon (f g : ℝ[X]) : Prop :=
  RootCountBranches f g ∨ CommonRootDeletionCompatibleBranch f g

/-- Reduced common-root branch predicate.  In the ordinary root-count branch we
remember the no-common-root hypothesis, so no-common reverse statements can be
used after splitting off the common-root case. -/
def RootCountBranchesReduced (f g : ℝ[X]) : Prop :=
  (NoCommonRoots f g ∧ RootCountBranches f g) ∨
    CommonRootDeletionCompatibleBranch f g

namespace RootCountBranchesReduced

/-- Forget the extra no-common-root witness in the reduced branch predicate. -/
theorem withCommon {f g : ℝ[X]}
    (h : RootCountBranchesReduced f g) :
    RootCountBranchesWithCommon f g := by
  rcases h with hbranches | hcommon
  · exact Or.inl hbranches.2
  · exact Or.inr hcommon

end RootCountBranchesReduced

end LiuOppositeSigns
end RealRooted
