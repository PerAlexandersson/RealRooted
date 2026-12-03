module

public import RealRooted.Applications.OEIS.A099759.EulerRows

/-!
# Uniform low-coefficient bounds for the A099759 interior rows

The unpublished A099759 short proof uses bounds on the constant and linear
coefficients from rank eight. We prove them by the stronger invariant
`bₙ + n aₙ ≤ 4 aₙ² / 25`, together with `50 n ≤ aₙ`.
This avoids an infinite-series estimate while giving all bounds required by
the manuscript's moving-interval induction.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The constant coefficient update of the interior recurrence. -/
theorem interiorRow_coeff_zero_succ {n : ℕ} (hn : 2 ≤ n) :
    (interiorRow (n + 1)).coeff 0 = 2 * (interiorRow n).coeff 0 + 2 * (n : ℝ) := by
  have hn1 : n - 1 ≠ 0 := by lia
  simp only [coeff_zero_eq_eval_zero]
  rw [interiorRow_succ (by lia)]
  simp [hn1]

/-- The interior coefficient update, retaining the forcing contribution. -/
theorem interiorRow_coeff_succ {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (interiorRow (n + 1)).coeff (k + 1) =
      2 * ((k : ℝ) + 2) * (interiorRow n).coeff (k + 1) +
        2 * ((n : ℝ) - k - 1) * (interiorRow n).coeff k +
          if k + 1 = n - 1 then 2 * (n : ℝ) else 0 := by
  have hform : interiorRow (n + 1) =
      ((C 2 * X + C (-2) * X ^ 2) * (interiorRow n).derivative +
        (C 2 + C (2 * ((n : ℝ) - 1)) * X) * interiorRow n) +
          C (2 * (n : ℝ)) * (1 + X ^ (n - 1)) := by
    rw [interiorRow_succ hn]
    simp only [map_neg, map_ofNat]
    ring
  rw [hform, coeff_add, coeff_quadratic_derivative_add_linear_mul_succ]
  simp only [coeff_C_mul, coeff_add, coeff_one, Nat.succ_ne_zero, ite_false,
    zero_add, coeff_X_pow]
  split_ifs <;> ring

/-- The linear coefficient update beyond its exceptional first transition. -/
theorem interiorRow_coeff_one_succ {n : ℕ} (hn : 3 ≤ n) :
    (interiorRow (n + 1)).coeff 1 =
      4 * (interiorRow n).coeff 1 + 2 * ((n : ℝ) - 1) * (interiorRow n).coeff 0 := by
  have h := interiorRow_coeff_succ (n := n) (by lia) 0
  simpa only [Nat.cast_zero, zero_add, sub_zero, ite_eq_right (by lia : 0 + 1 ≠ n - 1),
    add_zero, mul_one, show (2 : ℝ) * 2 = 4 from by norm_num] using h

/-- The first linear coefficient after the constant interior seed. -/
private theorem interiorRow_three_coeff_one : (interiorRow 3).coeff 1 = 12 := by
  have h := interiorRow_coeff_succ (n := 2) (by decide) 0
  norm_num [interiorRow_two, coeff_C] at h
  exact h

/-- The two low coefficients needed to initialize the uniform invariant. -/
private theorem interiorRow_eight_coefficients :
    (interiorRow 8).coeff 0 = 622 ∧ (interiorRow 8).coeff 1 = 54288 := by
  have ha2 : (interiorRow 2).coeff 0 = 4 := by rw [interiorRow_two, coeff_C_zero]
  have ha3 := interiorRow_coeff_zero_succ (n := 2) (by decide)
  have ha4 := interiorRow_coeff_zero_succ (n := 3) (by decide)
  have ha5 := interiorRow_coeff_zero_succ (n := 4) (by decide)
  have ha6 := interiorRow_coeff_zero_succ (n := 5) (by decide)
  have ha7 := interiorRow_coeff_zero_succ (n := 6) (by decide)
  have ha8 := interiorRow_coeff_zero_succ (n := 7) (by decide)
  have hb3 := interiorRow_three_coeff_one
  have hb4 := interiorRow_coeff_one_succ (n := 3) (by decide)
  have hb5 := interiorRow_coeff_one_succ (n := 4) (by decide)
  have hb6 := interiorRow_coeff_one_succ (n := 5) (by decide)
  have hb7 := interiorRow_coeff_one_succ (n := 6) (by decide)
  have hb8 := interiorRow_coeff_one_succ (n := 7) (by decide)
  norm_num at ha3 ha4 ha5 ha6 ha7 ha8 hb4 hb5 hb6 hb7 hb8
  constructor <;> linarith

/-- A stronger joint invariant implies the required coefficient and growth bounds. -/
theorem interiorRow_low_coefficient_invariant {n : ℕ} (hn : 8 ≤ n) :
    50 * (n : ℝ) ≤ (interiorRow n).coeff 0 ∧
      (interiorRow n).coeff 1 + (n : ℝ) * (interiorRow n).coeff 0 ≤
        (4 / 25 : ℝ) * (interiorRow n).coeff 0 ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨ha, hb⟩ := interiorRow_eight_coefficients
    rw [ha, hb]
    norm_num
  | succ n hn ih =>
    have ha := interiorRow_coeff_zero_succ (n := n) (by lia)
    have hb := interiorRow_coeff_one_succ (n := n) (by lia)
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hna := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
      (sub_nonneg.mpr ih.1)
    rw [ha, hb]
    push_cast
    constructor <;> nlinarith [ih.1, ih.2]

/-- Positive constant term, the squared coefficient bound, and the two-sided
constant-term ratio used in the moving-interval induction. -/
theorem interiorRow_coefficient_bounds {n : ℕ} (hn : 8 ≤ n) :
    0 < (interiorRow n).coeff 0 ∧
      (interiorRow n).coeff 1 ≤ (4 / 25 : ℝ) * (interiorRow n).coeff 0 ^ 2 ∧
      2 * (interiorRow n).coeff 0 ≤ (interiorRow (n + 1)).coeff 0 ∧
      (interiorRow (n + 1)).coeff 0 ≤ (21 / 10 : ℝ) * (interiorRow n).coeff 0 := by
  obtain ⟨ha, hb⟩ := interiorRow_low_coefficient_invariant hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 < (interiorRow n).coeff 0 := by linarith
  have hprod := mul_nonneg (show (0 : ℝ) ≤ n by positivity) ha0.le
  rw [interiorRow_coeff_zero_succ (by lia)]
  exact ⟨ha0, by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩

/-- The non-endpoint coefficients retain reflection symmetry after deflation. -/
theorem interiorRow_coeff_symm {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 2) :
    (interiorRow n).coeff k = (interiorRow n).coeff (n - 2 - k) := by
  rw [interiorRow_coeff, interiorRow_coeff,
    ite_eq_right (by lia : k + 1 ≠ n),
    ite_eq_right (by lia : n - 2 - k + 1 ≠ n), sub_zero, sub_zero]
  have he := row_coeff_symm n (k + 1) (by lia)
  simpa only [show n - (k + 1) = n - 2 - k + 1 by lia] using he

/-- The interior row has its full degree and positive leading coefficient. -/
theorem interiorRow_degree_pos {n : ℕ} (hn : 8 ≤ n) :
    (interiorRow n).natDegree = n - 2 ∧ HasPosLeadingCoeff (interiorRow n) := by
  have hle : (interiorRow n).natDegree ≤ n - 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [interiorRow_coeff]
    by_cases hkn : k + 1 = n
    · rw [hkn, row_coeff_top, ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hkn, sub_zero]
      exact coeff_eq_zero_of_natDegree_lt (by rw [(row_degree_monic n).1]; lia)
  have htop : (interiorRow n).coeff (n - 2) = (interiorRow n).coeff 0 := by
    simpa only [Nat.sub_self] using interiorRow_coeff_symm (n := n) (by lia) (n - 2) le_rfl
  have hpos := (interiorRow_coefficient_bounds hn).1
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact hpos.ne')
  exact ⟨hd, by simpa only [HasPosLeadingCoeff, leadingCoeff, hd, htop] using hpos⟩

/-- Every interior row in the induction range is reciprocal. -/
theorem interiorRow_reverse {n : ℕ} (hn : 8 ≤ n) : (interiorRow n).reverse = interiorRow n := by
  ext k
  rw [coeff_reverse, (interiorRow_degree_pos hn).1]
  by_cases hk : k ≤ n - 2
  · rw [revAt_le hk]
    exact (interiorRow_coeff_symm (by lia) k hk).symm
  · rw [revAt_eq_self_of_lt (by lia)]

end RealRooted.Applications.OEIS.A099759
