module

public import RealRooted.CenteredEulerian.Basis
import RealRooted.CombinatorialExamples.ZigzagEulerian.EulerRatios
import RealRooted.CenteredEulerian.FormalArcsin
import RealRooted.CenteredEulerian.ChangeBasis
import Mathlib.Tactic

/-!
# Finite column estimates for the dual basis

We bound the first two rows separately. Multiplying by the square of the
formal sine series then advances two rows and preserves parity.
-/

public section

open Finset PowerSeries RealRooted.CenteredEulerian

namespace RealRooted.ZigzagEulerian

local notation "D" => (PowerSeries.derivative (R := ℝ))

private theorem sine_cosine (n : ℕ) :
    |coeff (n + 3) (sinS * cosS)| * (n + 3 : ℝ) = 2 * |coeff (n + 2) (sinS ^ 2)| := by
  have he : D (sinS * cosS) = 1 - (sinS ^ 2 + sinS ^ 2) := by
    rw [Derivation.leibniz, derivative_sinS, derivative_cosS, smul_eq_mul, smul_eq_mul]
    linear_combination sinS_sq_add_cosS_sq
  have h := congrArg (coeff (n + 2)) he
  rw [coeff_derivative, map_sub, map_add, coeff_one, ite_eq_right (by lia),
    zero_sub, ← two_mul] at h
  push_cast at h
  rw [add_assoc (n : ℝ), show (2 + 1 : ℝ) = 3 by norm_num] at h
  rw [← abs_of_pos (by positivity : 0 < (n : ℝ) + 3), ← abs_mul, h, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem sine_sq (n : ℕ) :
    |coeff (n + 1) (sinS ^ 2)| * (n + 1 : ℝ) = 2 * |coeff n (sinS * cosS)| := by
  have he : D (sinS ^ 2) = sinS * cosS + sinS * cosS := by
    rw [sq_deriv, derivative_sinS]; ring
  have h := congrArg (coeff n) he
  rw [coeff_derivative, map_add, ← two_mul] at h
  rw [← abs_of_pos (by positivity : 0 < (n : ℝ) + 1), ← abs_mul, h, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem square_bound (k : ℕ) :
    |coeff (2 * k + 2) (sinS ^ 2)| ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [coeff_sinS_pow_self]
  | succ k ih =>
    have h := sine_cosine (2 * k)
    have g := sine_sq (2 * k + 3)
    push_cast at h g
    rw [show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by lia, pow_succ _ k]
    have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (abs_nonneg (coeff (2 * k + 3) (sinS * cosS)))
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
      (abs_nonneg (coeff (2 * k + 3 + 1) (sinS ^ 2)))
    linarith [abs_nonneg (coeff (2 * k + 3) (sinS * cosS))]

private theorem euler_bound (k l : ℕ) (hl : l = 2 ∨ l = 3) :
    eulerCoeff (2 * k + l) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have step (i : ℕ) (hi : 2 ≤ i) : eulerCoeff (i + 1) ≤ 2 / 3 * eulerCoeff i := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm 2 j]
    have hh := (le_div_iff₀ (eulerCoeff_pos_of_recurrence _)).mp (ratio_ge j)
    linarith
  induction k with
  | zero => rcases hl with rfl | rfl <;> norm_num [eulerCoeff_two, eulerCoeff_three]
  | succ k ih =>
    rw [show 2 * (k + 1) + l = 2 * k + l + 1 + 1 by lia, pow_succ _ (k + 1)]
    linarith [step (2 * k + l) (by lia), step (2 * k + l + 1) (by lia),
      eulerCoeff_pos_of_recurrence (2 * k + l)]

private theorem cosine_bound (k : ℕ) :
    |coeff (2 * k + 2) cosS| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  apply (abs_coeff_cosS_le _).trans
  rw [one_div, one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by lia, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    push_cast
    rw [mul_comm _ (2 : ℝ)]
    apply mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k]) _ (by positivity) (by positivity)
    exact ih.trans (le_mul_of_one_le_left (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private theorem first_rows (k : ℕ) :
    |beta 2 (2 * k + 2)| ≤ (1 / 2 : ℝ) ^ k ∧ |beta 3 (2 * k + 3)| ≤ (1 / 2 : ℝ) ^ k := by
  have he : secS * sinS ^ 2 = secS - cosS := by
    have h : secS * cosS = 1 := by rw [mul_comm]; exact cosS_mul_secS
    linear_combination secS * sinS_sq_add_cosS_sq - cosS * h
  have bound (l : ℕ) (hl : l = 2 ∨ l = 3) (x : ℝ) (hx : |x| ≤ (1 / 2) ^ (k + 1)) :
      |eulerCoeff (2 * k + l) - x| ≤ (1 / 2 : ℝ) ^ k := by
    have h := euler_bound k l hl
    rw [pow_succ] at h hx
    rw [abs_le] at hx ⊢
    constructor <;> linarith [eulerCoeff_pos_of_recurrence (2 * k + l)]
  constructor
  · have hb : eulerCoeff (2 * k + 2) = coeff (2 * k + 2) secS := by
      rw [eulerCoeff_eq_beta, beta_parity (j := 1) (by simp [parity_simps]), add_zero,
        beta, pow_zero, mul_one]
    rw [beta, he, map_sub, ← hb]
    exact bound 2 (.inl rfl) _ (cosine_bound k)
  · by_cases hk : k = 0
    · subst k; norm_num [beta_self]
    have hb : eulerCoeff (2 * k + 3) = coeff (2 * k + 3) (secS * sinS) := by
      rw [eulerCoeff_eq_beta, beta_parity (j := 0) (by simp [parity_simps]), zero_add,
        beta, pow_one]
    rw [beta, pow_succ, ← mul_assoc, he, sub_mul, map_sub, ← hb, mul_comm cosS]
    apply bound 3 (.inr rfl)
    have h := sine_cosine (2 * k)
    push_cast at h
    rw [pow_succ]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    nlinarith [square_bound k, abs_nonneg (coeff (2 * k + 3) (sinS * cosS))]


private theorem advance (j k l : ℕ) (hl : l = 2 ∨ l = 3) :
    |beta (j + 2 + 2) (2 * k + l)| ≤ ∑ i ∈ range k, (1 / 2 : ℝ) ^ i *
      |beta (j + 2) (2 * (k - 1 - i) + l)| := by
  rw [beta, pow_add, ← mul_assoc, mul_comm _ (sinS ^ 2), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have drop (r : ℕ) (hr : r ∈ range (2 * k + l + 1))
      (hm : r ∉ (range k).image (fun i => 2 * i + 2)) :
      coeff r (sinS ^ 2) * coeff (2 * k + l - r) (secS * sinS ^ (j + 2)) = 0 := by
    rcases Nat.even_or_odd r with ⟨i, hi⟩ | ho
    · rcases i with _ | i
      · subst r; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_sinS]
      · have ht : k ≤ i := le_of_not_gt fun h =>
          hm (mem_image.mpr ⟨i, mem_range.mpr h, by lia⟩)
        rw [← beta, beta_eq_zero_of_lt (by lia), mul_zero]
    · rw [((pow_parity_odd isOddPS_sinS 2).1 (by decide)).coeff_odd ho, zero_mul]
  rw [← sum_subset (s₁ := (range k).image (fun i => 2 * i + 2))
    (fun r hr => by simp at hr ⊢; lia) drop, sum_image (by intro a _ b _ hab; lia)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mem_range] at hi
  rw [abs_mul, show 2 * k + l - (2 * i + 2) = 2 * (k - 1 - i) + l by lia]
  exact mul_le_mul_of_nonneg_right (square_bound i) (abs_nonneg _)

private theorem add_columns (k : ℕ) :
    (1 / 2 : ℝ) ^ k + ∑ i ∈ range k, (1 / 2 : ℝ) ^ i * (3 / 2 : ℝ) ^ (k - 1 - i) =
      (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ', pow_succ, pow_succ (3 / 2 : ℝ)]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    have he (i : ℕ) : (1 / 2 : ℝ) ^ (i + 1) * (3 / 2) ^ (k - (i + 1)) =
        1 / 2 * ((1 / 2 : ℝ) ^ i * (3 / 2) ^ (k - 1 - i)) := by
      rw [show k - (i + 1) = k - 1 - i by lia, pow_succ', mul_assoc]
    simp_rw [he, ← mul_sum]
    linarith

/-- Column sums for the dual basis with the first two rows omitted. -/
theorem column_bound (k l : ℕ) (hl : l = 2 ∨ l = 3) (n : ℕ) :
    ∑ j ∈ range n, |beta (j + 2) (2 * k + l)| ≤ (3 / 2 : ℝ) ^ k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (show n ≤ n + 2 by lia)) (fun _ _ _ => abs_nonneg _))
    rw [sum_range_succ' _ (n + 1), sum_range_succ' _ n, add_assoc,
      add_comm, ← add_columns]
    apply add_le_add
    · rcases hl with rfl | rfl
      · rw [beta_parity (j := 1 + 2) (by simp [parity_simps]), abs_zero, zero_add]
        exact (first_rows k).1
      · rw [beta_parity (j := 0 + 2) (by simp [parity_simps]), abs_zero, add_zero]
        exact (first_rows k).2
    · refine (sum_le_sum (s := range n) fun j _ => advance j k l hl).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ih _ (by rw [mem_range] at hi; lia) n) (by positivity)

end RealRooted.ZigzagEulerian
