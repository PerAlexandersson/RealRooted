module

public import RealRooted.LiuOppositeSigns.DeletionBranches
import RealRooted.LiuOppositeSigns.XSub.IntervalRootCount.LeftSuccessor
public import RealRooted.LiuOppositeSigns
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Liu left factor return: two-degree case

In a left Liu branch where `f` has degree two more than `g`, the
sign-normalized deletion pair has left endpoint one degree higher.  After
translating the deleted largest root to the origin, the positive right
combinations of the restored pair are left-successor x-subtraction pencils.
-/

public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

/-- Two-degree left Liu branch: after translating the deleted largest root of
`f` to the origin, every positive right combination of the restored pair
splits. -/
theorem LeftRootCountBranch.translated_rightFamily_splits_of_natDegree_eq_add_two
    {f g : ℝ[X]} {r s : ℝ}
    (hf : f.Splits) (hg : g.Splits) (hsgn : OppositeLeadingSigns f g)
    (hleft : LeftRootCountBranch f g r s)
    (hdeg : f.natDegree = g.natDegree + 2) :
    ∀ μ : ℝ, 0 < μ →
      (X * (deleteRootFactor f r).comp (X + C r) +
          C μ * g.comp (X + C r)).Splits :=
  hleft.translated_rightFamily_splits_of_xSubRightFamily hf hg hsgn
    fun _ _ hpair hpnn hqnn hpdeg hqdeg =>
      positiveSplitLeftSuccDegreeTranslatedXSubRightFamily r hpair hpnn hqnn <| by
        rw [hpdeg, hqdeg]
        exact hleft.delete_natDegree_eq_succ_of_twoDegree hsgn.left_ne_zero hdeg

end LiuOppositeSigns
end RealRooted
