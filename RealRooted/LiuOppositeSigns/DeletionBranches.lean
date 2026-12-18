module

import RealRooted.LiuOppositeSigns.PositiveSplitPair
public import RealRooted.LiuOppositeSigns.RootCountBranches.Interfaces
public import RealRooted.LiuOppositeSigns
public import RealRooted.Compatibility.Pair

/-!
# Liu deletion-branch transport

This module restores compatibility of a pair from the translated deletion pair
selected by Liu's left or right root-count branch.  The factor-return proof of
the reverse direction is in `RealRooted.LiuOppositeSigns.FactorReturnAssembly`.
-/

public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

namespace LeftRootCountBranch

theorem compatible_of_translated_restore
    {f g : ℝ[X]} {r s : ℝ} (h : LeftRootCountBranch f g r s)
    (hcompat : Compatible
      (X * (deleteRootFactor f r).comp (X + C r)) (g.comp (X + C r))) :
    Compatible f g :=
  Compatible.of_comp_X_add_C r <| by
    simpa [h.left_comp_X_add_C_eq_X_mul_deleteRootFactor_comp] using hcompat

/-- For a left Liu branch, every positive right combination of the translated
restored pair splits, provided the translated x-subtraction pencil splits for
every positive-split pair with nonnegative translates and the degrees of the
deletion pair. -/
theorem translated_rightFamily_splits_of_xSubRightFamily
    {f g : ℝ[X]} {r s : ℝ} (hleft : LeftRootCountBranch f g r s)
    (hf : f.Splits) (hg : g.Splits) (hsgn : OppositeLeadingSigns f g)
    (hfamily : ∀ p q : ℝ[X], PositiveSplitRootCountPair p q →
      HasNonnegCoeffs (p.comp (X + C r)) → HasNonnegCoeffs (q.comp (X + C r)) →
      p.natDegree = (deleteRootFactor f r).natDegree → q.natDegree = g.natDegree →
      ∀ μ : ℝ, 0 < μ → (X * p.comp (X + C r) - C μ * q.comp (X + C r)).Splits) :
    ∀ μ : ℝ, 0 < μ →
      (X * (deleteRootFactor f r).comp (X + C r) +
          C μ * g.comp (X + C r)).Splits := by
  intro μ hμ
  have hroots :=
    hleft.deletionPair_roots_le_left_largest hsgn.left_ne_zero
  rcases hleft.positiveSplitDeletionCount hsgn hf hg with hpair | hpair
  · have hqnn :
        HasNonnegCoeffs ((deleteRootFactor f r).comp (X + C r)) :=
      hasNonnegCoeffs_comp_X_add_C_of_roots_le
        hpair.left_pos hpair.left_splits hroots.1
    have hGnn : HasNonnegCoeffs ((-g).comp (X + C r)) := by
      refine hasNonnegCoeffs_comp_X_add_C_of_roots_le
        hpair.right_pos hpair.right_splits ?_
      exact fun t ht => hroots.2 t (by simpa [Polynomial.roots_neg] using ht)
    have hsplit :=
      hfamily _ _ hpair hqnn hGnn rfl (Polynomial.natDegree_neg g) μ hμ
    simpa [sub_eq_add_neg, mul_neg] using hsplit
  · have hQnn :
        HasNonnegCoeffs ((-(deleteRootFactor f r)).comp (X + C r)) := by
      refine hasNonnegCoeffs_comp_X_add_C_of_roots_le
        hpair.left_pos hpair.left_splits ?_
      exact fun t ht => hroots.1 t (by simpa [Polynomial.roots_neg] using ht)
    have hgnn : HasNonnegCoeffs (g.comp (X + C r)) :=
      hasNonnegCoeffs_comp_X_add_C_of_roots_le
        hpair.right_pos hpair.right_splits hroots.2
    have hsplit :=
      hfamily _ _ hpair hQnn hgnn (Polynomial.natDegree_neg _) rfl μ hμ
    simpa [sub_eq_add_neg, mul_neg, neg_add_rev, add_comm] using hsplit.neg

end LeftRootCountBranch

namespace RightRootCountBranch

theorem compatible_of_translated_restore
    {f g : ℝ[X]} {r s : ℝ} (h : RightRootCountBranch f g r s)
    (hcompat : Compatible (f.comp (X + C s))
      (X * (deleteRootFactor g s).comp (X + C s))) :
    Compatible f g :=
  Compatible.of_comp_X_add_C s <| by
    simpa [h.right_comp_X_add_C_eq_X_mul_deleteRootFactor_comp] using hcompat

end RightRootCountBranch

end LiuOppositeSigns
end RealRooted
