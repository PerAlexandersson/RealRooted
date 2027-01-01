module

public import RealRooted.CombinatorialExamples.ZigzagEulerian.Multiplication
import RealRooted.CombinatorialExamples.ZigzagEulerian.WordMoments
import Mathlib.Tactic

/-!
# Nested intervals for ratios of Euler coefficients

The compound matrix controls both the order of the ratios and the rate
at which their intervals shrink. We compare directly to any later ratio.
-/

public section

open RealRooted.CenteredEulerian

namespace RealRooted.ZigzagEulerian

private theorem fourth : eulerCoeff 4 = 5 / 24 := by
  have h := coeff_eulerS_mul_cosS 4
  simp [Finset.Nat.sum_antidiagonal_succ, coeff_cosS, coeff_sinS, eulerCoeff_zero,
    eulerCoeff_two] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem fifth : eulerCoeff 5 = 2 / 15 := by
  have h := coeff_eulerS_mul_cosS 5
  simp [Finset.Nat.sum_antidiagonal_succ, coeff_cosS, coeff_sinS, eulerCoeff_one,
    eulerCoeff_three] at h
  norm_num [Nat.factorial] at h
  linarith

theorem ratio_one : ratio 1 = 2 := by norm_num [ratio, eulerCoeff_one, eulerCoeff_two]

theorem ratio_two : ratio 2 = 3 / 2 := by norm_num [ratio, eulerCoeff_two, eulerCoeff_three]

private theorem ratio_three : ratio 3 = 8 / 5 := by norm_num [ratio, eulerCoeff_three, fourth]

private theorem signed_difference (i k : ℕ) (h : i + 1 ≤ k) :
    0 ≤ (-1 : ℝ) ^ i * (ratio (i + 1) - ratio k) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_right_comm i 1 l, ratio, ratio,
    div_sub_div _ _ (eulerCoeff_pos_of_recurrence _).ne' (eulerCoeff_pos_of_recurrence _).ne',
    ← mul_div_assoc, mul_comm (eulerCoeff (i + 2))]
  exact div_nonneg (WordPairs.euler_determinant_sign i l)
    (mul_pos (eulerCoeff_pos_of_recurrence _) (eulerCoeff_pos_of_recurrence _)).le

theorem ratio_le (n : ℕ) : ratio (n + 2) ≤ 8 / 5 := by
  cases n with
  | zero => rw [show 0 + 2 = 2 by rfl, ratio_two]; norm_num
  | succ n =>
    have h := signed_difference 2 (n + 1 + 2) (by lia)
    norm_num [ratio_three] at h
    linarith

theorem ratio_ge (n : ℕ) : 3 / 2 ≤ ratio (n + 2) := by
  have h := signed_difference 1 (n + 2) (by lia)
  norm_num [ratio_two] at h
  linarith

private theorem nested (i k : ℕ) (h : i + 2 ≤ k) :
    |ratio (i + 1) - ratio k| ≤ |ratio (i + 1) - ratio (i + 2)| := by
  have a := signed_difference i k (by lia)
  have b := signed_difference (i + 1) k h
  rw [pow_succ] at b
  have ht := neg_one_pow_eq_or ℝ i
  rcases ht with ht | ht
  · rw [ht] at a b
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [ht] at a b
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private theorem product_le (i : ℕ) :
    eulerCoeff 4 * eulerCoeff 5 ≤ ((8 / 5 : ℝ) ^ 2) ^ i *
      (eulerCoeff (i + 4) * eulerCoeff (i + 5)) := by
  have step (k : ℕ) : eulerCoeff (k + 2) ≤ 8 / 5 * eulerCoeff (k + 3) :=
    (div_le_iff₀ (eulerCoeff_pos_of_recurrence _)).mp (ratio_le k)
  induction i with
  | zero => norm_num
  | succ i ih =>
    refine ih.trans ?_
    rw [pow_succ _ i, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [sq, mul_mul_mul_comm]
    exact mul_le_mul (step (i + 2)) (step (i + 3)) (eulerCoeff_pos_of_recurrence _).le
      (mul_pos (by norm_num) (eulerCoeff_pos_of_recurrence _)).le

theorem ratio_gap (i k : ℕ) (h : i + 3 ≤ k) :
    |ratio (i + 3) - ratio k| ≤ 3 / 80 * (3 / 8 : ℝ) ^ i := by
  rcases h.eq_or_lt with h | h
  · rw [h, sub_self, abs_zero]; positivity
  apply (nested (i + 2) k h).trans
  have hp := eulerCoeff_pos_of_recurrence
  rw [ratio, ratio, div_sub_div _ _ (hp _).ne' (hp _).ne', abs_div,
    abs_of_pos (mul_pos (hp _) (hp _)), div_le_iff₀ (mul_pos (hp _) (hp _))]
  have hb : eulerCoeff 3 * eulerCoeff 5 - eulerCoeff 4 ^ 2 =
      3 / 80 * (eulerCoeff 4 * eulerCoeff 5) := by
    norm_num [eulerCoeff_three, fourth, fifth]
  have hd := WordPairs.euler_determinant_le i
  rw [hb] at hd
  rw [← sq]
  refine hd.trans ?_
  calc
    _ ≤ (1 / 7 : ℝ) ^ i * (3 / 80 * (((8 / 5 : ℝ) ^ 2) ^ i *
        (eulerCoeff (i + 4) * eulerCoeff (i + 5)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (product_le i)
        (by norm_num)) (by positivity)
    _ = 3 / 80 * ((1 / 7 : ℝ) * (8 / 5) ^ 2) ^ i *
        (eulerCoeff (i + 4) * eulerCoeff (i + 5)) := by rw [mul_pow]; ring
    _ ≤ _ := by
      have := hp (i + 4)
      have := hp (i + 5)
      gcongr
      norm_num

end RealRooted.ZigzagEulerian
