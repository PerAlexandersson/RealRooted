module

public import RealRooted.LiuOppositeSigns.RootCountBranches.NoCommonCrossing.Witnesses
public import RealRooted.LiuOppositeSigns
public import RealRooted.Compatibility.Pair
public import RealRooted.SimpleRoots

/-!
# No-common-root crossing analysis for Liu's opposite-sign theorem

This module re-exports the crossing witnesses and keeps the two caller
boundaries of the no-common-root argument: the left/right Theorem 2.1 branch
predicate from the cross-owned-gap invariant, and strictly positive
combinations from compatibility.
-/

public section

open Polynomial Filter

namespace RealRooted
namespace LiuOppositeSigns

/-- Opposite-sign caller boundary for the finite Liu count descent from the
cross-owned finite-gap input.  This avoids asking for the stronger original
one-sided `≤ 1` strict-upper bounds, which do not hold in every deletion
orientation. -/
theorem RootCountBranches.of_crossOwned
    {f g : ℝ[X]} (hsgn : OppositeLeadingSigns f g)
    (hf : f.Splits) (hg : g.Splits)
    (hf_deg : f.natDegree ≠ 0) (hg_deg : g.natDegree ≠ 0)
    (hsimple_f : HasSimpleRoots f) (hsimple_g : HasSimpleRoots g)
    (hno : NoCommonRoots f g) (hcross : CrossOwnedNotOddGaps f g) :
    RootCountBranches f g := by
  obtain ⟨r, s, hr, hs⟩ := exists_largestRoots hf hg hsgn hf_deg hg_deg
  exact RootCountBranches.of_crossOwned_consecutive_roots
    hsgn.left_ne_zero hsgn.right_ne_zero hr hs
    (fun _ hc => hsimple_f.roots_count_eq_one hc)
    (fun _ hc => hsimple_g.roots_count_eq_one hc)
    hno hcross

/-- In the no-common, nonconstant splitting regime, compatibility supplies the
strictly positive-combination real-rootedness hypothesis.  A zero positive
combination would make every root of `g` a root of `f`, contradicting the
no-common-root hypothesis. -/
theorem posComboRealRooted_of_compatible_noCommon_nonconstant
    {f g : ℝ[X]} (hcompat : Compatible f g) (hno : NoCommonRoots f g)
    (hg : g.Splits) (hg_deg : g.natDegree ≠ 0) :
    PosComboRealRooted f g := by
  intro α β hα hβ
  refine (hcompat α β hα.le hβ.le).resolve_left fun hzero => ?_
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (hg.roots_ne_zero hg_deg)
  have hgr := (mem_roots'.1 hr).2
  exact hno r (by simpa [hgr.eq_zero, hα.ne'] using congrArg (eval r) hzero) hgr

end LiuOppositeSigns
end RealRooted
