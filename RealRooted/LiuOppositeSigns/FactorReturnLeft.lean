module

public import RealRooted.LiuOppositeSigns.DeletionBranches
public import RealRooted.LiuOppositeSigns.XSub.QuadraticCubic
import RealRooted.LiuOppositeSigns.XSub.IntervalRootCount.RightSuccessor
import RealRooted.LiuOppositeSigns.XSub.IntervalRootCount.SameDegree
public import RealRooted.LiuOppositeSigns
import RealRooted.LiuOppositeSigns.PositiveSplitPair
public import RealRooted.Compatibility.Pair
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Linear

/-!
# Liu left factor return: same- and successor-degree cases

In a left Liu branch the largest root `r` of `f` is deleted.  After translating
`r` to the origin and restoring the deleted factor as `X`, compatibility of the
restored pair follows once every positive right combination splits.  In the
same-degree and successor-degree cases these combinations are the
positive-split x-subtraction pencils.
-/

public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

/-- For a left Liu branch, if every positive right combination of the
translated restored pair splits, then that pair is compatible. -/
theorem LeftRootCountBranch.compatible_translated_of_rightFamily_splits
    {f g : ℝ[X]} {r s : ℝ}
    (hf : f.Splits) (hg : g.Splits) (hsgn : OppositeLeadingSigns f g)
    (hleft : LeftRootCountBranch f g r s)
    (hright : ∀ μ : ℝ, 0 < μ →
      (X * (deleteRootFactor f r).comp (X + C r) +
          C μ * g.comp (X + C r)).Splits) :
    Compatible
      (X * (deleteRootFactor f r).comp (X + C r))
      (g.comp (X + C r)) := by
  have hdelete_rr :
      deleteRootFactor f r ≠ 0 ∧ (deleteRootFactor f r).Splits :=
    hleft.delete_ne_zero_and_splits hsgn.left_ne_zero hf
  have hdelete_shift_rr :
      (deleteRootFactor f r).comp (X + C r) ≠ 0 ∧
        ((deleteRootFactor f r).comp (X + C r)).Splits :=
    isRealRooted_comp_X_add_C hdelete_rr.1 hdelete_rr.2 r
  have hrestored_split :
      (X * (deleteRootFactor f r).comp (X + C r)).Splits :=
    (isRealRooted_X_mul hdelete_shift_rr.1 hdelete_shift_rr.2).2
  have hg_shift_split : (g.comp (X + C r)).Splits :=
    (isRealRooted_comp_X_add_C hsgn.right_ne_zero hg r).2
  exact Compatible.of_splits_of_pos_right_family hrestored_split hg_shift_split
    hright

/-- Same-degree left Liu branch: after translating the deleted largest root of
`f` to the origin, every positive right combination of the restored pair
splits.  The sign-normalized deletion pair has right endpoint one degree
higher, so this is the right-successor x-subtraction pencil. -/
theorem LeftRootCountBranch.translated_rightFamily_splits_of_natDegree_eq
    {f g : ℝ[X]} {r s : ℝ}
    (hf : f.Splits) (hg : g.Splits) (hsgn : OppositeLeadingSigns f g)
    (hleft : LeftRootCountBranch f g r s)
    (hdeg : f.natDegree = g.natDegree) :
    ∀ μ : ℝ, 0 < μ →
      (X * (deleteRootFactor f r).comp (X + C r) +
          C μ * g.comp (X + C r)).Splits :=
  hleft.translated_rightFamily_splits_of_xSubRightFamily hf hg hsgn
    fun _ _ hpair hpnn hqnn hpdeg hqdeg =>
      positiveSplitRightSuccDegreeTranslatedXSubRightFamily r hpair hpnn hqnn <| by
        rw [hpdeg, hqdeg]
        exact (hleft.delete_natDegree_add_one_eq_of_sameDegree hsgn.left_ne_zero hdeg).symm

/-- Successor-degree left Liu branch: after translating the deleted largest
root of `f` to the origin, every positive right combination of the restored
pair splits.  The sign-normalized deletion pair has equal endpoint degrees, so
this is the same-degree x-subtraction pencil. -/
theorem LeftRootCountBranch.translated_rightFamily_splits_of_natDegree_eq_succ
    {f g : ℝ[X]} {r s : ℝ}
    (hf : f.Splits) (hg : g.Splits) (hsgn : OppositeLeadingSigns f g)
    (hleft : LeftRootCountBranch f g r s)
    (hdeg : f.natDegree = g.natDegree + 1) :
    ∀ μ : ℝ, 0 < μ →
      (X * (deleteRootFactor f r).comp (X + C r) +
          C μ * g.comp (X + C r)).Splits :=
  hleft.translated_rightFamily_splits_of_xSubRightFamily hf hg hsgn
    fun _ _ hpair hpnn hqnn hpdeg hqdeg =>
      positiveSplitSameDegreeTranslatedXSubRightFamily r hpair hpnn hqnn <| by
        rw [hpdeg, hqdeg]
        exact hleft.delete_natDegree_eq_of_succDegree hsgn.left_ne_zero hdeg

end LiuOppositeSigns
end RealRooted
