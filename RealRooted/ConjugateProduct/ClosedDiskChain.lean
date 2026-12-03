/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.ClosedDiskRealMinors
public import RealRooted.ConjugateProduct.ClosedDiskRightPositive
import RealRooted.ConjugateProduct.ClosedDiskRadial
import RealRooted.ConjugateProduct.ClosedDiskDilation
import RealRooted.ConjugateProduct.ClosedDiskUnitCriterion
import RealRooted.ConjugateProduct.ClosedDiskSchurCoefficients
import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.LeftRight

/-!
# The RightPositive closed-disk chain

For the polynomial Schur matrix and radial monomial normalization used by
Polytool, all roots lie in the closed disk of squared radius `R ≥ 0` exactly
when every radial leading minor is RightPositive at `R`. The common coefficient
scale is retained, and repeated boundary roots and squared radius zero are
included. Source: https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public noncomputable section

namespace Polynomial

open Filter Topology

/-- At a positive squared radius, positivity of the code's radial leading
minors is exactly Schur stability of the dilated polynomial. -/
theorem isSchurStable_dilate_iff_realRadialSchurMinors {p : ℂ[X]} (hp : p ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (p.comp (C (Real.sqrt s : ℂ) * X)).IsSchurStable ↔
      ∀ k, 0 < k → k ≤ p.natDegree → 0 < (realRadialSchurMinor p k).eval s := by
  have hr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hrC : (Real.sqrt s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  let q := p.comp (C (Real.sqrt s : ℂ) * X)
  have hq : q ≠ 0 := (comp_C_mul_X_eq_zero_iff (by simpa using hrC)).not.2 hp
  have hdeg : q.natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_C_mul hrC, natDegree_X, mul_one]
  have he (k : ℕ) (hk : k ≤ p.natDegree) :
      (realRadialSchurMinor p k).eval s = (unitSchurMatrix q k).det.re := by
    rw [eval_realRadialSchurMinor]
    have h := eval_radialSchurMinor_sq_eq_det_unit p hr hk
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.le] at h
    exact congrArg Complex.re h
  rw [isSchurStable_iff_unitSchurMinors hq, hdeg]
  constructor <;> intro h k hk hkn
  · rw [he k hkn]
    exact h k hk hkn
  · rw [← he k hkn]
    exact h k hk hkn

/-- The RightPositive radial leading-minor chain is equivalent to containment
of every root in the closed disk. This includes multiple boundary roots and
`R = 0`, with the original coefficient scale retained. -/
theorem forall_isRoot_norm_sq_le_iff_rightPositive {p : ℂ[X]} (hp : p ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) ↔
      ∀ k : Fin p.natDegree, (realRadialSchurMinor p (k.val + 1)).RightPositive R := by
  rw [forall_isRoot_norm_sq_le_iff_eventually_isSchurStable hp hR,
    forall_rightPositive_iff_eventually_pos]
  apply eventually_congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [isSchurStable_dilate_iff_realRadialSchurMinors hp (hR.trans_lt hs)]
  constructor
  · intro h k
    exact h (k.val + 1) (by lia) (by lia)
  · intro h k hk hkn
    have hi : k - 1 < p.natDegree := by lia
    have h' := h ⟨k - 1, hi⟩
    simpa only [Nat.sub_add_cancel (by lia : 1 ≤ k)] using h'

/-- The same closed-disk criterion indexed by the natural leading orders
`1,...,d`, as in the implementation. -/
theorem forall_isRoot_norm_sq_le_iff_rightPositive_orders {p : ℂ[X]} (hp : p ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ R) ↔
      ∀ k, 0 < k → k ≤ p.natDegree → (realRadialSchurMinor p k).RightPositive R := by
  rw [forall_isRoot_norm_sq_le_iff_rightPositive hp hR]
  constructor
  · intro h k hk hkn
    have hi : k - 1 < p.natDegree := by lia
    simpa only [Nat.sub_add_cancel (by lia : 1 ≤ k)] using h ⟨k - 1, hi⟩
  · intro h k
    exact h (k.val + 1) (by lia) (by lia)

end Polynomial
