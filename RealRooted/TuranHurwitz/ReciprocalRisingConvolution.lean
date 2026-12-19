module

public import RealRooted.TuranHurwitz.RisingConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Alternating convolution of reciprocal rising factorials

Reversing the finite rising products reduces the reciprocal identity to
the formal-binomial convolution already used in part (i).
-/

public section

open Polynomial

namespace RealRooted.TuranHurwitz

/-- Reversing a finite rising product changes its starting value and contributes a sign. -/
theorem rising_reverse_mul (b : ℝ) {k j : ℕ} (hj : j ≤ k) :
    rising (1 - b - k) j * rising b (k - j) = (-1 : ℝ) ^ j * rising b k := by
  have hr : rising (1 - b - k) j =
      (-1 : ℝ) ^ j * rising (b + ((k - j : ℕ) : ℝ)) j := by
    calc
      _ = (ascPochhammer ℝ j).eval (-(b + k - 1)) := by
        congr 1
        ring
      _ = (-1 : ℝ) ^ j * (descPochhammer ℝ j).eval (b + k - 1) :=
        ascPochhammer_eval_neg_eq_descPochhammer ℝ _ _
      _ = _ := by
        rw [descPochhammer_eval_eq_ascPochhammer, Nat.cast_sub hj]
        congr 2
        ring
  rw [hr, mul_assoc, mul_comm _ (rising b (k - j)), ← rising_add, Nat.sub_add_cancel hj]

/-- The exact reciprocal rising-factorial convolution, valid at every even index. -/
theorem alternating_inverse_rising_convolution {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℝ) ^ j /
        ((j.factorial : ℝ) * ((2 * n - j).factorial : ℝ) *
          rising b j * rising b (2 * n - j))) =
      (-1 : ℝ) ^ n / ((n.factorial : ℝ) * rising b n * rising b (2 * n)) := by
  have hB := (rising_pos hb (2 * n)).ne'
  have hterms (j : ℕ) (hj : j ∈ Finset.range (2 * n + 1)) :
      (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((2 * n - j).factorial : ℝ) *
          rising b j * rising b (2 * n - j)) =
        (rising b (2 * n) ^ 2)⁻¹ * ((-1 : ℝ) ^ j *
          (rising (1 - b - (2 * n : ℕ)) j / (j.factorial : ℝ)) *
          (rising (1 - b - (2 * n : ℕ)) (2 * n - j) / ((2 * n - j).factorial : ℝ))) := by
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h₁ := rising_reverse_mul b hj
    have h₂ := rising_reverse_mul b (Nat.sub_le (2 * n) j)
    rw [Nat.sub_sub_self hj] at h₂
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (2 * n - j) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hj, pow_mul]
      simp
    have hprod : rising (1 - b - (2 * n : ℕ)) j * rising (1 - b - (2 * n : ℕ)) (2 * n - j) *
        (rising b j * rising b (2 * n - j)) = rising b (2 * n) ^ 2 := by
      linear_combination (rising (1 - b - (2 * n : ℕ)) (2 * n - j) * rising b j) * h₁ +
        ((-1 : ℝ) ^ j * rising b (2 * n)) * h₂ + rising b (2 * n) ^ 2 * hsign
    have := (rising_pos hb j).ne'
    have := (rising_pos hb (2 * n - j)).ne'
    have := Nat.factorial_ne_zero j
    have := Nat.factorial_ne_zero (2 * n - j)
    field_simp
    linear_combination -hprod
  have hn := rising_reverse_mul b (Nat.le_mul_of_pos_left n two_pos)
  rw [show 2 * n - n = n by lia] at hn
  rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum, alternating_rising_convolution]
  have := (rising_pos hb n).ne'
  have := Nat.factorial_ne_zero n
  field_simp
  linear_combination hn

end RealRooted.TuranHurwitz
