/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distinct-root sign sums at an endpoint

The counting step of Section 3 of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
These identities concern the sign sums over distinct roots. Identifying those
sums with weighted Hermite matrix signatures is a separate theorem.
-/

public section

namespace Finset

/-- The signs of a displacement and its square count points strictly to the
right, without any condition on whether the endpoint belongs to the set. -/
theorem two_mul_card_filter_lt_eq_sum_sign (s : Finset ℝ) (R : ℝ) :
    2 * ((s.filter fun r => R < r).card : ℤ) =
      (∑ r ∈ s, (SignType.sign ((r - R) ^ 2) : ℤ)) +
        ∑ r ∈ s, (SignType.sign (r - R) : ℤ) := by
  classical
  have h (r : ℝ) :
      (if R < r then (2 : ℤ) else 0) =
        (SignType.sign ((r - R) ^ 2) : ℤ) + (SignType.sign (r - R) : ℤ) := by
    rcases lt_trichotomy r R with hr | rfl | hr
    · have hneg : r - R < 0 := sub_neg.mpr hr
      have hs : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero hneg.ne
      simp only [ite_eq_right hr.not_gt, sign_pos hs, sign_neg hneg,
        SignType.coe_one, SignType.coe_neg_one, add_neg_cancel]
    · simp only [lt_self_iff_false, ite_false, sub_self, zero_pow two_ne_zero,
        sign_zero, SignType.coe_zero, add_zero]
    · have hpos : 0 < r - R := sub_pos.mpr hr
      have hs : 0 < (r - R) ^ 2 := sq_pos_of_ne_zero hpos.ne'
      simp only [ite_eq_left hr, sign_pos hs, sign_pos hpos, SignType.coe_one]
      norm_num
  calc
    _ = ∑ r ∈ s, if R < r then (2 : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by simp_rw [h]; rw [Finset.sum_add_distrib]

/-- If the endpoint belongs to a finite set, its single zero displacement
accounts for the subtraction of one in the endpoint count. -/
theorem two_mul_card_filter_lt_eq_card_add_sum_sign_sub_one (s : Finset ℝ) {R : ℝ}
    (hR : R ∈ s) :
    2 * ((s.filter fun r => R < r).card : ℤ) =
      (s.card : ℤ) + (∑ r ∈ s, (SignType.sign (r - R) : ℤ)) - 1 := by
  classical
  have hsq : ∑ r ∈ s, (SignType.sign ((r - R) ^ 2) : ℤ) = (s.card : ℤ) - 1 := by
    have h (r : ℝ) : (SignType.sign ((r - R) ^ 2) : ℤ) =
        1 - if r = R then 1 else 0 := by
      by_cases hr : r = R
      · simp only [hr, sub_self, zero_pow two_ne_zero, sign_zero,
          SignType.coe_zero, ite_true, sub_self]
      · rw [sign_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))]
        simp only [SignType.coe_one, ite_eq_right hr, sub_zero]
    simp_rw [h]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', ite_eq_left hR]
  rw [two_mul_card_filter_lt_eq_sum_sign s R, hsq]
  ring

end Finset

namespace Polynomial

/-- Distinct real roots strictly above an arbitrary endpoint are counted by the
sign sums for the linear and squared endpoint weights. Repeated roots are allowed. -/
theorem two_mul_card_roots_gt_eq_sum_sign (p : ℝ[X]) (R : ℝ) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      (∑ r ∈ p.roots.toFinset, (SignType.sign ((r - R) ^ 2) : ℤ)) +
        ∑ r ∈ p.roots.toFinset, (SignType.sign (r - R) : ℤ) :=
  Finset.two_mul_card_filter_lt_eq_sum_sign _ _

/-- At a real root, the endpoint count is the total distinct-root count plus
the linear-weight sign sum, minus one. No simplicity hypothesis is needed. -/
theorem two_mul_card_roots_gt_eq_card_add_sum_sign_sub_one {p : ℝ[X]} (hp : p ≠ 0)
    {R : ℝ} (hR : p.IsRoot R) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      (p.roots.toFinset.card : ℤ) +
        (∑ r ∈ p.roots.toFinset, (SignType.sign (r - R) : ℤ)) - 1 :=
  Finset.two_mul_card_filter_lt_eq_card_add_sum_sign_sub_one _
    (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hR))

end Polynomial
