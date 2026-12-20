module

public import RealRooted.LiuOppositeSigns.RootCountBranches.CommonRootDeletion
public import RealRooted.LiuOppositeSigns.RootCountBranches.NoCommonCrossing
public import RealRooted.LiuOppositeSigns
import RealRooted.LiuOppositeSigns.RootDeletion
import RealRooted.CommonInterleaver.SuccDegreeLowDegree
public import RealRooted.Compatibility.Pair

/-!
# The published forward direction of Liu Theorem 2.1 is false

The published statement of Liu Theorem 2.1 omits the common-root branch.  Its
forward direction fails already for `X` and `-(X ^ 2)`.  The corrected
theorem is `compatible_iff_rootCountBranchesWithCommon`.
-/

public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

/-- The nonconstant forward half of the published Liu Theorem 2.1, without the
common-root branch, is false when the endpoints share their largest root. The
minimal counterexample is `X` and `-(X ^ 2)`. -/
theorem not_forall_rootCountBranches_of_compatible :
    ¬ ∀ {f g : ℝ[X]},
      f.Splits → g.Splits → OppositeLeadingSigns f g →
        f.natDegree ≠ 0 → g.natDegree ≠ 0 →
          Compatible f g → RootCountBranches f g := by
  intro hforward
  have hbase : Compatible (1 : ℝ[X]) (-X) :=
    Compatible.of_allComboRealRooted <|
      (allComboRealRooted_of_natDegree_le_one
        hasPosLeadingCoeff_one
        (by unfold HasPosLeadingCoeff; simp)
        (by simp) (by simp)).neg_right
  have hgsplits : (-(X ^ 2) : ℝ[X]).Splits := (Polynomial.Splits.X.pow 2).neg
  obtain ⟨r, s, hleft | hright⟩ := hforward (f := (X : ℝ[X])) (g := -(X ^ 2))
    Polynomial.Splits.X hgsplits (by norm_num [OppositeLeadingSigns]) (by simp) (by simp)
    (by simpa [pow_two] using hbase.mul_common_factor (d := (X : ℝ[X])) Polynomial.Splits.X)
  · have hgap :=
      hleft.count.natDegree_abs_sub_le_one
        (deleteRootFactor_splits_of_isRoot
          Polynomial.Splits.X hleft.f_largest.isRoot)
        hgsplits
    norm_num [natDegree_deleteRootFactor, Polynomial.natDegree_neg,
      Polynomial.natDegree_pow] at hgap
  · have hr : r = 0 := by simpa [Polynomial.IsRoot.def] using hright.f_largest.isRoot
    have hs : s = 0 := by simpa [Polynomial.IsRoot.def] using hright.g_largest.isRoot
    simpa [hr, hs] using hright.largest_lt

end LiuOppositeSigns
end RealRooted
