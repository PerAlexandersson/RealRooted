/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripEffective
public import RealRooted.CubicDiscriminant
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.Mathlib.Algebra.Polynomial.IntervalSignChanges
import RealRooted.Wronskian.PolarLaguerre
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact prefix certificates for the weighted three-state strip

This file verifies the finite exact certificates of RealRooted issue #2094 for the normalized
rows `Q_n = weightedStripRow rho e n`, writing `δ = 1 - e`.

* Explicit formulas for `Q_3, ..., Q_10`, checked against the scalar recurrence.
* The prefix of Theorem B: for `rho ≥ 1/12` and `e ≤ 1` the rows `Q_0, ..., Q_9` split.  We use
  the quadratic discriminants of `Q_4, Q_5`, the positive cubic discriminant certificates of
  `Q_6, Q_7`, and the positive quartic discriminant certificates of `Q_8, Q_9`.  In place of
  the root-collision argument of the issue, a quartic with one real root and positive
  discriminant splits because its cubic cofactor has positive discriminant; the real root
  comes from an explicit sign change at `-2 / a_1`.
* The failure set at `(rho, e) = (1/16, 1)`: among the rows `n < 16`, exactly
  `n ∈ {7, 8, 9, 10}` fail to split.  The good rows are certified by exact sign changes,
  evaluated in `ℚ` by the kernel; the bad rows violate the polar Laguerre inequality.

The analytic tail for `1/2 < e ≤ 1`, which extends the prefix to all rows (Theorem B) and the
failure set to all `n ≥ 16`, is in `WeightedThreeStateStripEventual`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Explicit rows -/

/-- The row `Q_3 = 1 + (3δ + rho) x`. -/
theorem weightedStripRow_three (rho e : ℝ) :
    weightedStripRow rho e 3 = 1 + C (3 * (1 - e) + rho) * X := by
  obtain ⟨h0, h1, h2⟩ := weightedStripRow_initial rho e
  rw [weightedStripRow_add_three rho e 0, h0, h1, h2]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- The row `Q_4 = 1 + (6δ + 4 rho) x + δ x ^ 2` of issue #2094. -/
theorem weightedStripRow_four (rho e : ℝ) :
    weightedStripRow rho e 4 = 1 + C (6 * (1 - e) + 4 * rho) * X + C (1 - e) * X ^ 2 := by
  obtain ⟨-, h1, h2⟩ := weightedStripRow_initial rho e
  rw [weightedStripRow_add_three rho e 1, weightedStripRow_three, h1, h2]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- The row `Q_5 = 1 + 10 (δ + rho) x + (5δ + rho (1 + δ)) x ^ 2` of issue #2094. -/
theorem weightedStripRow_five (rho e : ℝ) :
    weightedStripRow rho e 5 = 1 + C (10 * ((1 - e) + rho)) * X +
      C (5 * (1 - e) + rho * (1 + (1 - e))) * X ^ 2 := by
  obtain ⟨-, -, h2⟩ := weightedStripRow_initial rho e
  rw [weightedStripRow_add_three rho e 2, weightedStripRow_four, weightedStripRow_three, h2]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- The row `Q_6` of issue #2094. -/
theorem weightedStripRow_six (rho e : ℝ) :
    weightedStripRow rho e 6 = 1 + C (15 * (1 - e) + 20 * rho) * X +
      C (15 * (1 - e) + 6 * rho * (1 + (1 - e)) + rho ^ 2) * X ^ 2 + C (1 - e) * X ^ 3 := by
  rw [weightedStripRow_add_three rho e 3, weightedStripRow_five, weightedStripRow_four,
    weightedStripRow_three]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The row `Q_7` of issue #2094. -/
theorem weightedStripRow_seven (rho e : ℝ) :
    weightedStripRow rho e 7 = 1 + C (21 * (1 - e) + 35 * rho) * X +
      C (35 * (1 - e) + 21 * rho * (1 + (1 - e)) + 7 * rho ^ 2) * X ^ 2 +
      C (7 * (1 - e) + rho * (1 + 2 * (1 - e))) * X ^ 3 := by
  rw [weightedStripRow_add_three rho e 4, weightedStripRow_six, weightedStripRow_five,
    weightedStripRow_four]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The row `Q_8` of issue #2094. -/
theorem weightedStripRow_eight (rho e : ℝ) :
    weightedStripRow rho e 8 = 1 + C (28 * (1 - e) + 56 * rho) * X +
      C (70 * (1 - e) + 56 * rho * (1 + (1 - e)) + 28 * rho ^ 2) * X ^ 2 +
      C (28 * (1 - e) + 8 * rho * (1 + 2 * (1 - e)) + rho ^ 2 * (2 + (1 - e))) * X ^ 3 +
      C (1 - e) * X ^ 4 := by
  rw [weightedStripRow_add_three rho e 5, weightedStripRow_seven, weightedStripRow_six,
    weightedStripRow_five]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The row `Q_9` of issue #2094. -/
theorem weightedStripRow_nine (rho e : ℝ) :
    weightedStripRow rho e 9 = 1 + C (36 * (1 - e) + 84 * rho) * X +
      C (126 * (1 - e) + 126 * rho * (1 + (1 - e)) + 84 * rho ^ 2) * X ^ 2 +
      C (84 * (1 - e) + 36 * rho * (1 + 2 * (1 - e)) + 9 * rho ^ 2 * (2 + (1 - e)) +
        rho ^ 3) * X ^ 3 +
      C (9 * (1 - e) + rho * (1 + 3 * (1 - e))) * X ^ 4 := by
  rw [weightedStripRow_add_three rho e 6, weightedStripRow_eight, weightedStripRow_seven,
    weightedStripRow_six]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-- The row `Q_10`, needed for the failure set at `(rho, e) = (1/16, 1)`. -/
theorem weightedStripRow_ten (rho e : ℝ) :
    weightedStripRow rho e 10 = 1 + C (45 * (1 - e) + 120 * rho) * X +
      C (42 * (5 * (1 - e) + 6 * rho * (1 + (1 - e)) + 5 * rho ^ 2)) * X ^ 2 +
      C (5 * (42 * (1 - e) + 24 * rho * (1 + 2 * (1 - e)) + 9 * rho ^ 2 * (2 + (1 - e)) +
        2 * rho ^ 3)) * X ^ 3 +
      C (45 * (1 - e) + 10 * rho * (1 + 3 * (1 - e)) + 3 * rho ^ 2 * (1 + (1 - e))) * X ^ 4 +
      C (1 - e) * X ^ 5 := by
  rw [weightedStripRow_add_three rho e 7, weightedStripRow_nine, weightedStripRow_eight,
    weightedStripRow_seven]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_pow]
  ring

/-! ### Discriminant certificates for `rho ≥ 1/12` -/

/-- The cubic coefficient discriminant of a quadratic with constant term one. -/
private theorem cubicDiscr_one_add_quadratic (a b : ℝ) :
    cubicDiscr (1 + C a * X + C b * X ^ 2) = b ^ 2 * (a ^ 2 - 4 * b) := by
  rw [show (1 + C a * X + C b * X ^ 2 : ℝ[X]) = C 0 * X ^ 3 + C b * X ^ 2 + C a * X + C 1 by
    rw [C_0, C_1]
    ring, cubicDiscr_of_coeffs]
  ring

/-- The cubic coefficient discriminant of a cubic with constant term one. -/
private theorem cubicDiscr_one_add_cubic (a b c : ℝ) :
    cubicDiscr (1 + C a * X + C b * X ^ 2 + C c * X ^ 3) =
      18 * c * b * a - 4 * b ^ 3 + b ^ 2 * a ^ 2 - 4 * c * a ^ 3 - 27 * c ^ 2 := by
  rw [show (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 : ℝ[X]) =
      C c * X ^ 3 + C b * X ^ 2 + C a * X + C 1 by
    rw [C_1]
    ring, cubicDiscr_of_coeffs]
  ring

/-- The discriminant of a quartic `a X ^ 4 + b X ^ 3 + c X ^ 2 + d X + e`, written in the
coefficients `a = p.coeff 4`, ..., `e = p.coeff 0`. -/
def quarticDiscr (p : ℝ[X]) : ℝ :=
  256 * p.coeff 4 ^ 3 * p.coeff 0 ^ 3
    - 192 * p.coeff 4 ^ 2 * p.coeff 3 * p.coeff 1 * p.coeff 0 ^ 2
    - 128 * p.coeff 4 ^ 2 * p.coeff 2 ^ 2 * p.coeff 0 ^ 2
    + 144 * p.coeff 4 ^ 2 * p.coeff 2 * p.coeff 1 ^ 2 * p.coeff 0
    - 27 * p.coeff 4 ^ 2 * p.coeff 1 ^ 4
    + 144 * p.coeff 4 * p.coeff 3 ^ 2 * p.coeff 2 * p.coeff 0 ^ 2
    - 6 * p.coeff 4 * p.coeff 3 ^ 2 * p.coeff 1 ^ 2 * p.coeff 0
    - 80 * p.coeff 4 * p.coeff 3 * p.coeff 2 ^ 2 * p.coeff 1 * p.coeff 0
    + 18 * p.coeff 4 * p.coeff 3 * p.coeff 2 * p.coeff 1 ^ 3
    + 16 * p.coeff 4 * p.coeff 2 ^ 4 * p.coeff 0
    - 4 * p.coeff 4 * p.coeff 2 ^ 3 * p.coeff 1 ^ 2
    - 27 * p.coeff 3 ^ 4 * p.coeff 0 ^ 2
    + 18 * p.coeff 3 ^ 3 * p.coeff 2 * p.coeff 1 * p.coeff 0
    - 4 * p.coeff 3 ^ 3 * p.coeff 1 ^ 3
    - 4 * p.coeff 3 ^ 2 * p.coeff 2 ^ 3 * p.coeff 0
    + p.coeff 3 ^ 2 * p.coeff 2 ^ 2 * p.coeff 1 ^ 2

/-- The quartic discriminant of a quartic with constant term one. -/
private theorem quarticDiscr_one_add (a b c d : ℝ) :
    quarticDiscr (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4) =
      256 * d ^ 3 - 192 * d ^ 2 * c * a - 128 * d ^ 2 * b ^ 2 + 144 * d ^ 2 * b * a ^ 2
        - 27 * d ^ 2 * a ^ 4 + 144 * d * c ^ 2 * b - 6 * d * c ^ 2 * a ^ 2
        - 80 * d * c * b ^ 2 * a + 18 * d * c * b * a ^ 3 + 16 * d * b ^ 4
        - 4 * d * b ^ 3 * a ^ 2 - 27 * c ^ 4 + 18 * c ^ 3 * b * a - 4 * c ^ 3 * a ^ 3
        - 4 * c ^ 2 * b ^ 3 + c ^ 2 * b ^ 2 * a ^ 2 := by
  simp only [quarticDiscr, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

/-- Writing `rho = v + 1/12` and `e = 1 - δ` with `v, δ ≥ 0`. -/
private theorem exists_twelfth_shift {rho e : ℝ} (hrho : 1 / 12 ≤ rho) (he : e ≤ 1) :
    ∃ v d : ℝ, 0 ≤ v ∧ 0 ≤ d ∧ rho = v + 1 / 12 ∧ e = 1 - d :=
  ⟨rho - 1 / 12, 1 - e, by linarith, by linarith, by ring, by ring⟩

/-- The discriminant certificate for `Q_6` in issue #2094: after `rho = v + 1/12`, its cubic
discriminant has positive coefficients in `(δ, v)`. -/
theorem cubicDiscr_weightedStripRow_six_pos {rho e : ℝ} (hrho : 1 / 12 ≤ rho) (he : e ≤ 1) :
    0 < cubicDiscr (weightedStripRow rho e 6) := by
  obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
  rw [weightedStripRow_six, cubicDiscr_one_add_cubic]
  ring_nf
  positivity

/-- The discriminant certificate for `Q_7` in issue #2094. -/
theorem cubicDiscr_weightedStripRow_seven_pos {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) : 0 < cubicDiscr (weightedStripRow rho e 7) := by
  obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
  rw [weightedStripRow_seven, cubicDiscr_one_add_cubic]
  ring_nf
  positivity

/-- The quartic discriminant certificate for `Q_8` in issue #2094. -/
theorem quarticDiscr_weightedStripRow_eight_pos {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) : 0 < quarticDiscr (weightedStripRow rho e 8) := by
  obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
  rw [weightedStripRow_eight, quarticDiscr_one_add]
  ring_nf
  positivity

/-- The quartic discriminant certificate for `Q_9` in issue #2094. -/
theorem quarticDiscr_weightedStripRow_nine_pos {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) : 0 < quarticDiscr (weightedStripRow rho e 9) := by
  obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
  rw [weightedStripRow_nine, quarticDiscr_one_add]
  ring_nf
  positivity

/-- The rows `Q_0, ..., Q_7` have degree at most three, and split for `rho ≥ 1/12`, `e ≤ 1`
by the cubic coefficient discriminant. -/
private theorem weightedStripRow_splits_of_le_seven {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) {n : ℕ} (hn : n ≤ 7) : (weightedStripRow rho e n).Splits := by
  have hdeg : (weightedStripRow rho e n).natDegree ≤ 3 :=
    (weightedStripRow_natDegree_le rho e n).trans (by lia)
  rw [← cubicDiscr_nonneg_iff_splits_of_natDegree_le_three hdeg]
  rcases le_or_gt n 3 with h3 | h3
  · rw [cubicDiscr, weightedStripRow_coeff_eq_zero_of_lt rho e (k := 2) (by lia),
      weightedStripRow_coeff_eq_zero_of_lt rho e (k := 3) (by lia)]
    simp
  · obtain ⟨v, d, hv, hd, hrv, hed⟩ := exists_twelfth_shift hrho he
    interval_cases n
    · rw [weightedStripRow_four, cubicDiscr_one_add_quadratic, hrv, hed]
      ring_nf
      positivity
    · rw [weightedStripRow_five, cubicDiscr_one_add_quadratic, hrv, hed]
      refine mul_nonneg (sq_nonneg _) ?_
      nlinarith [sq_nonneg (d - 11 / 600), mul_nonneg hd hv, sq_nonneg v]
    · exact (cubicDiscr_weightedStripRow_six_pos hrho he).le
    · exact (cubicDiscr_weightedStripRow_seven_pos hrho he).le

/-- Removing a root `r` multiplies the quartic discriminant by the squared value at `r` of
the cubic cofactor. -/
private theorem quarticDiscr_X_sub_C_mul (r c0 c1 c2 c3 : ℝ) :
    quarticDiscr ((X - C r) * (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0)) =
      (c3 * r ^ 3 + c2 * r ^ 2 + c1 * r + c0) ^ 2 *
        cubicDiscr (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) := by
  rw [cubicDiscr_of_coeffs]
  have h : (X - C r) * (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0) =
      C c3 * X ^ 4 + C (c2 - r * c3) * X ^ 3 + C (c1 - r * c2) * X ^ 2 +
        C (c0 - r * c1) * X + C (-(r * c0)) := by
    simp only [map_sub, map_mul, map_neg]
    ring
  rw [h]
  simp only [quarticDiscr, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
  ring

/-- A real polynomial of degree at most four with a real root and positive quartic
discriminant splits: the cubic cofactor then has positive cubic discriminant. -/
theorem splits_of_quarticDiscr_pos_of_isRoot {p : ℝ[X]} (hdeg : p.natDegree ≤ 4) {r : ℝ}
    (hr : p.IsRoot r) (hdisc : 0 < quarticDiscr p) : p.Splits := by
  have hpq : (X - C r) * (p /ₘ (X - C r)) = p := mul_divByMonic_eq_iff_isRoot.mpr hr
  generalize hqdef : p /ₘ (X - C r) = q at hpq
  have hq : q.natDegree ≤ 3 := by
    rw [← hqdef, natDegree_divByMonic p (monic_X_sub_C r), natDegree_X_sub_C]
    lia
  have hqf : q = C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X +
      C (q.coeff 0) := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' q (n := 4) (by lia)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
      zero_add]
    ring
  have hid := quarticDiscr_X_sub_C_mul r (q.coeff 0) (q.coeff 1) (q.coeff 2) (q.coeff 3)
  rw [← hqf, hpq] at hid
  have hcd : 0 < cubicDiscr q := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg (q.coeff 3 * r ^ 3 + q.coeff 2 * r ^ 2 + q.coeff 1 * r + q.coeff 0)) h]
  rw [← hpq]
  exact (Splits.X_sub_C r).mul (splits_of_natDegree_le_three_cubicDiscr_nonneg hq hcd.le)

/-- A quartic `1 + a x + b x ^ 2 + c x ^ 3 + d x ^ 4` with `a > 0` is negative at `-2 / a`
when `a ^ 4 - 4 b a ^ 2 + 8 c a - 16 d > 0`, so it has a real root in `(-2 / a, 0)`. -/
private theorem exists_isRoot_quartic_of_cert {a b c d : ℝ} (ha : 0 < a)
    (hcert : 0 < a ^ 4 - 4 * b * a ^ 2 + 8 * c * a - 16 * d) :
    ∃ r, (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 : ℝ[X]).IsRoot r := by
  have hneg : (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 : ℝ[X]).eval (-2 / a) <
      0 := by
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow]
    have key : a ^ 4 * (1 + a * (-2 / a) + b * (-2 / a) ^ 2 + c * (-2 / a) ^ 3 +
        d * (-2 / a) ^ 4) = -(a ^ 4 - 4 * b * a ^ 2 + 8 * c * a - 16 * d) := by
      field_simp
      ring
    nlinarith [pow_pos ha 4]
  have h0 : (1 + C a * X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 : ℝ[X]).eval 0 = 1 := by
    simp
  obtain ⟨r, -, hr⟩ := exists_isRoot_Ioo_of_eval_mul_neg
    (div_neg_of_neg_of_pos (by norm_num) ha : -2 / a < 0) (by rw [h0, mul_one]; exact hneg)
  exact ⟨r, hr⟩

/-- For `rho ≥ 1/12` and `e ≤ 1` the row `Q_8` splits: it has a real root in
`(-2 / a_1, 0)`, and its quartic discriminant is positive. -/
theorem weightedStripRow_eight_splits_of_twelfth_le {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) : (weightedStripRow rho e 8).Splits := by
  obtain ⟨r, hr⟩ : ∃ r, (weightedStripRow rho e 8).IsRoot r := by
    obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
    rw [weightedStripRow_eight]
    refine exists_isRoot_quartic_of_cert (by linarith) ?_
    ring_nf
    positivity
  exact splits_of_quarticDiscr_pos_of_isRoot
    ((weightedStripRow_natDegree_le rho e 8).trans (by norm_num)) hr
    (quarticDiscr_weightedStripRow_eight_pos hrho he)

/-- For `rho ≥ 1/12` and `e ≤ 1` the row `Q_9` splits. -/
theorem weightedStripRow_nine_splits_of_twelfth_le {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) : (weightedStripRow rho e 9).Splits := by
  obtain ⟨r, hr⟩ : ∃ r, (weightedStripRow rho e 9).IsRoot r := by
    obtain ⟨v, d, hv, hd, rfl, rfl⟩ := exists_twelfth_shift hrho he
    rw [weightedStripRow_nine]
    refine exists_isRoot_quartic_of_cert (by linarith) ?_
    ring_nf
    positivity
  exact splits_of_quarticDiscr_pos_of_isRoot
    ((weightedStripRow_natDegree_le rho e 9).trans (by norm_num)) hr
    (quarticDiscr_weightedStripRow_nine_pos hrho he)

/-- The finite prefix of Theorem B in issue #2094: for `rho ≥ 1/12` and `e ≤ 1`, the rows
`Q_0, ..., Q_9` split over `ℝ`.  Their coefficients are nonnegative with constant term one
(`weightedStripRow_hasNonnegCoeffs_of_le_one`), so all these roots are negative. -/
theorem weightedStripRow_splits_of_twelfth_le {rho e : ℝ} (hrho : 1 / 12 ≤ rho)
    (he : e ≤ 1) {n : ℕ} (hn : n ≤ 9) : (weightedStripRow rho e n).Splits := by
  rcases le_or_gt n 7 with h7 | h7
  · exact weightedStripRow_splits_of_le_seven hrho he h7
  · interval_cases n
    · exact weightedStripRow_eight_splits_of_twelfth_le hrho he
    · exact weightedStripRow_nine_splits_of_twelfth_le hrho he

/-! ### The failure set at `(rho, e) = (1/16, 1)` -/

/-- Exact rational evaluation of three consecutive rows `(Q_n, Q_(n+1), Q_(n+2))` at `t`,
by the scalar recurrence. -/
private def stripEvalTriple (rho e t : ℚ) : ℕ → ℚ × ℚ × ℚ
  | 0 => (1, 1, 1 + (1 - e) * t)
  | n + 1 =>
    match stripEvalTriple rho e t n with
    | (a, b, c) => (b, c, 3 * c + (t - 3) * b + (1 + (rho - 1) * t) * a)

/-- The rational evaluation agrees with the real rows. -/
private theorem stripEvalTriple_spec (rho e t : ℚ) (n : ℕ) :
    (weightedStripRow rho e n).eval (t : ℝ) = (stripEvalTriple rho e t n).1 ∧
      (weightedStripRow rho e (n + 1)).eval (t : ℝ) = (stripEvalTriple rho e t n).2.1 ∧
      (weightedStripRow rho e (n + 2)).eval (t : ℝ) = (stripEvalTriple rho e t n).2.2 := by
  induction n with
  | zero =>
      obtain ⟨h0, h1, h2⟩ := weightedStripRow_initial (rho : ℝ) (e : ℝ)
      simp [stripEvalTriple, h0, h1, h2]
  | succ n ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      refine ⟨ih1, ih2, ?_⟩
      rw [weightedStripRow_add_three]
      simp only [stripEvalTriple, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one,
        eval_ofNat, ih0, ih1, ih2]
      push_cast
      ring

/-- A rational sign-change grid with `(n - 1) / 2` gaps proves that an `e = 1` row splits. -/
private theorem weightedStripRow_one_splits_of_grid {rho : ℚ} {r : ℝ} (hr : (rho : ℝ) = r)
    {n m : ℕ} (hm : (n - 1) / 2 ≤ m) (g : Fin (m + 1) → ℚ)
    (hg : ∀ i : Fin m, g i.castSucc < g i.succ ∧
      (stripEvalTriple rho 1 (g i.castSucc) n).1 * (stripEvalTriple rho 1 (g i.succ) n).1 < 0) :
    (weightedStripRow r 1 n).Splits := by
  subst hr
  have hp : weightedStripRow (rho : ℝ) 1 n ≠ 0 := fun h => by
    simpa [h] using weightedStripRow_coeff_zero (rho : ℝ) 1 n
  have hev (t : ℚ) :
      (weightedStripRow (rho : ℝ) 1 n).eval (t : ℝ) = (stripEvalTriple rho 1 t n).1 := by
    simpa using (stripEvalTriple_spec rho 1 t n).1
  refine (splits_nodup_roots_of_strict_sign_changes hp
    ((weightedStripRow_one_natDegree_le _ n).trans hm) (fun i => (g i : ℝ)) ?_ ?_).2.1
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by exact_mod_cast (hg i).1
  · intro i
    rw [hev, hev]
    exact_mod_cast (hg i).2

/-- At `(rho, e) = (1/16, 1)`, every row `n < 16` outside `{7, 8, 9, 10}` splits. -/
theorem weightedStripRow_sixteenth_one_splits {n : ℕ} (hn : n < 16) (h : n < 7 ∨ 10 < n) :
    (weightedStripRow (1 / 16) 1 n).Splits := by
  have hr : ((1 / 16 : ℚ) : ℝ) = 1 / 16 := by norm_num
  interval_cases n
  · exact weightedStripRow_one_splits_of_grid hr (m := 0) le_rfl ![0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 0) le_rfl ![0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 0) le_rfl ![0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 1) le_rfl ![-17, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 1) le_rfl ![-5, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 2) le_rfl ![-9, -7, 0]
      (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 2) le_rfl ![-3, -3 / 2, 0]
      (by decide +kernel)
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · exact weightedStripRow_one_splits_of_grid hr (m := 5) le_rfl
      ![-52, -50, -4, -1, -7 / 32, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 5) le_rfl
      ![-16, -14, -3, -1, -3 / 16, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 6) le_rfl
      ![-72, -70, -7, -2, -1 / 2, -1 / 8, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 6) le_rfl
      ![-22, -20, -4, -1, -1 / 2, -1 / 8, 0] (by decide +kernel)
  · exact weightedStripRow_one_splits_of_grid hr (m := 7) le_rfl
      ![-96, -94, -9, -3, -1, -1 / 2, -1 / 8, 0] (by decide +kernel)

/-- At `(rho, e) = (1/16, 1)`, the rows `n = 7, 8, 9, 10` do not split: each violates the
polar Laguerre inequality at an explicit rational point. -/
theorem weightedStripRow_sixteenth_one_not_splits {n : ℕ} (h7 : 7 ≤ n) (h10 : n ≤ 10) :
    ¬ (weightedStripRow (1 / 16) 1 n).Splits := by
  intro hs
  interval_cases n
  · have h := polar_laguerreForm_nonneg hs (weightedStripRow_one_natDegree_le _ 7) (-7 / 8)
    rw [weightedStripRow_seven] at h
    norm_num at h
  · have h := polar_laguerreForm_nonneg hs (weightedStripRow_one_natDegree_le _ 8) (-1 / 2)
    rw [weightedStripRow_eight] at h
    norm_num at h
  · have h := polar_laguerreForm_nonneg hs (weightedStripRow_one_natDegree_le _ 9) (-3 / 8)
    rw [weightedStripRow_nine] at h
    norm_num at h
  · have h := polar_laguerreForm_nonneg hs (weightedStripRow_one_natDegree_le _ 10) (-1 / 4)
    rw [weightedStripRow_ten] at h
    norm_num at h

/-- The finite part of the failure set in issue #2094: at `(rho, e) = (1/16, 1)`, a row with
`n < 16` splits exactly when `n ∉ {7, 8, 9, 10}`. -/
theorem weightedStripRow_sixteenth_one_splits_iff {n : ℕ} (hn : n < 16) :
    (weightedStripRow (1 / 16) 1 n).Splits ↔ n < 7 ∨ 10 < n := by
  refine ⟨fun hs => ?_, weightedStripRow_sixteenth_one_splits hn⟩
  by_contra! h
  exact weightedStripRow_sixteenth_one_not_splits h.1 h.2 hs

end RealRooted
