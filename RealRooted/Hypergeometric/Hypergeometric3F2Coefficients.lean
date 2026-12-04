module

public import RealRooted.Hypergeometric.ThreeFTwo
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Double-step Pochhammer rows

The coefficients `choose n k * (n + a + b - 1)_(2k) / ((a)_k (b)_k)`
identify the terminating three-over-two family after the substitution `-4X`.
This is the coefficient model in Theorem 1 of the unpublished short proof of
A087727, with the boundary cases checked in its referee report.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.Hypergeometric

/-- Coefficients of the double-step Pochhammer rows, zero beyond degree `n`. -/
def doublePochhammerCoeff (a b : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (ascPochhammer ℝ (2 * k)).eval (n + a + b - 1) /
    ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval b)

/-- The constant-term-one double-step Pochhammer polynomial. -/
def doublePochhammer (a b : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), monomial k (doublePochhammerCoeff a b n k)

/-- Coefficients beyond the terminating degree vanish. -/
theorem doublePochhammerCoeff_eq_zero_of_lt {n k : ℕ} (h : n < k) (a b : ℝ) :
    doublePochhammerCoeff a b n k = 0 := by
  simp [doublePochhammerCoeff, Nat.choose_eq_zero_of_lt h]

/-- The finite sum has the advertised coefficient at every index. -/
@[simp] theorem coeff_doublePochhammer (a b : ℝ) (n k : ℕ) :
    (doublePochhammer a b n).coeff k = doublePochhammerCoeff a b n k := by
  classical
  by_cases hk : k < n + 1
  · simp [doublePochhammer, coeff_monomial, Finsupp.single_apply, hk]
  · simp [doublePochhammer, coeff_monomial, Finsupp.single_apply, hk,
      doublePochhammerCoeff_eq_zero_of_lt (by lia : n < k)]

/-- Every row has constant coefficient one. -/
@[simp] theorem doublePochhammerCoeff_zero (a b : ℝ) (n : ℕ) :
    doublePochhammerCoeff a b n 0 = 1 := by
  simp [doublePochhammerCoeff]

/-- The degree-zero row is one. -/
@[simp] theorem doublePochhammer_zero (a b : ℝ) : doublePochhammer a b 0 = 1 := by
  simp [doublePochhammer, doublePochhammerCoeff]

/-- The degree-one seed in the differential recurrence. -/
theorem doublePochhammer_one (a b : ℝ) :
    doublePochhammer a b 1 = 1 + C ((a + b) * (a + b + 1) / (a * b)) * X := by
  simp only [doublePochhammer, sum_range_succ, sum_range_zero, zero_add,
    doublePochhammerCoeff_zero, monomial_zero_one]
  simp only [doublePochhammerCoeff, Nat.choose_self, Nat.cast_one, one_mul,
    ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, Nat.cast_zero,
    Nat.cast_one, add_zero]
  rw [← C_mul_X_pow_eq_monomial, pow_one]
  congr 2; ring

/-- A column step, with denominators cleared, including the terminating boundary. -/
theorem doublePochhammerCoeff_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    doublePochhammerCoeff a b n (k + 1) * ((k : ℝ) + 1) * (a + k) * (b + k) =
      doublePochhammerCoeff a b n k * ((n : ℝ) - k) *
        (n + a + b - 1 + 2 * k) * (n + a + b + 2 * k) := by
  have hchoose : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - k) := by
    by_cases hk : k ≤ n
    · exact_mod_cast Nat.choose_succ_right_eq n k
    · simp [Nat.choose_eq_zero_of_lt (by lia : n < k),
        Nat.choose_eq_zero_of_lt (by lia : n < k + 1)]
  have hden (x : ℝ) (hx : 0 < x) : (ascPochhammer ℝ k).eval x ≠ 0 :=
    (ascPochhammer_pos k x hx).ne'
  simp only [doublePochhammerCoeff, show 2 * (k + 1) = (2 * k + 1) + 1 by lia,
    ascPochhammer_succ_eval, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hden a ha, hden b hb, ne_of_gt (show 0 < a + k by positivity),
    ne_of_gt (show 0 < b + k by positivity)]
  linear_combination
    ((ascPochhammer ℝ (2 * k)).eval (n + a + b - 1) *
      (n + a + b - 1 + 2 * k) * (n + a + b + 2 * k)) * hchoose

/-- One step in the row index, with denominators cleared. -/
theorem doublePochhammerCoeff_row_succ (a b : ℝ) (n k : ℕ) :
    ((n : ℝ) + 1) * (n + a + b - 1 + 2 * k) * doublePochhammerCoeff a b n k =
      (n + a + b - 1) * (n + 1 - k) * doublePochhammerCoeff a b (n + 1) k := by
  have hc : (n.choose k : ℝ) * ((n : ℝ) + 1) =
      ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k) := by
    by_cases hk : k ≤ n + 1
    · exact_mod_cast Nat.choose_mul_succ_eq n k
    · simp [Nat.choose_eq_zero_of_lt (by lia : n < k),
        Nat.choose_eq_zero_of_lt (by lia : n + 1 < k)]
  have hp := ascPochhammer_eval_succ (2 * k) ((n : ℝ) + a + b - 1)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hp
  simp only [doublePochhammerCoeff, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + a + b - 1 = (n + a + b - 1) + 1 by ring]
  simp only [← mul_div_assoc]
  congr 1
  linear_combination ((ascPochhammer ℝ (2 * k)).eval (n + a + b - 1) *
    (n + a + b - 1 + 2 * k)) * hc -
    (((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - k)) * hp

private lemma upper_product (a b : ℝ) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    4 * (upperOne ((a + b) / 2) n + k) * (upperTwo ((a + b + 1) / 2) n + k) =
      ((n : ℝ) + a + b - 1 + 2 * k) * (n + a + b + 2 * k) := by
  obtain ⟨m, he | ho⟩ := Nat.even_or_odd' n
  · rw [he, upperOne_even, upperTwo_even (b := (a + b + 1) / 2) (m := m) (by lia)]
    push_cast
    ring
  · rw [ho, upperOne_odd, upperTwo_odd]
    push_cast
    ring

/-- Splitting the even and odd factors identifies the coefficient model with `₃F₂`. -/
theorem doublePochhammerCoeff_eq_threeFTwoCoeff {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    doublePochhammerCoeff a b n k =
      threeFTwoCoeff a b ((a + b) / 2) ((a + b + 1) / 2) n k * (-4) ^ k := by
  by_cases hn : n = 0
  · subst n
    cases k <;> simp [doublePochhammerCoeff, threeFTwoCoeff]
  induction k with
  | zero => simp
  | succ k ih =>
    have h := threeFTwoCoeff_succ ha hb ((a + b) / 2) ((a + b + 1) / 2) n k
    have hg := doublePochhammerCoeff_succ ha hb n k
    apply mul_right_cancel₀
      (show ((k : ℝ) + 1) * (a + k) * (b + k) ≠ 0 by positivity)
    rw [pow_succ]
    have hu := upper_product a b hn k
    rw [ih] at hg
    linear_combination hg +
      (4 * (-4 : ℝ) ^ k) * h -
      (threeFTwoCoeff a b ((a + b) / 2) ((a + b + 1) / 2) n k *
        (-4) ^ k * ((n : ℝ) - k)) * hu

/-- Double-step Pochhammer rows are the scaled terminating hypergeometric rows. -/
theorem doublePochhammer_eq_threeFTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    doublePochhammer a b n =
      (threeFTwo a b ((a + b) / 2) ((a + b + 1) / 2) n).comp (C (-4) * X) := by
  ext k
  rw [coeff_doublePochhammer, comp_C_mul_X_coeff, coeff_threeFTwo,
    doublePochhammerCoeff_eq_threeFTwoCoeff ha hb]

end RealRooted.Hypergeometric
