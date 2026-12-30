module

public import RealRooted.BinaryRunTransformation.Coefficients
public import RealRooted.PFPolynomial
public import RealRooted.BinaryRunTransformation.MultiplierMotzkin
import RealRooted.BinaryRunTransformation.Continuation
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Weighted factorial inputs and their binary-run images

For real weights `b` and `w` we consider the input polynomial

```text
G_n^{b,w}(t) = sum_{2k ≤ n} n! b^(n-2k) w^k / (k! (k+1)! (n-2k)!) t^k
```

and its binary-run image `R_n^{b,w} = J_n(G_n^{b,w})`.  The weight `b` marks unmatched
positions and `w` marks matched pairs.  For `b ≠ 0` the input is a scalar multiple of a
variable rescaling of the inverse-factorial Motzkin input `motzkinWeightedInput` with
`γ_m = 1 / (m+1)!`, so nonnegative weights give PF rows, and an arbitrary real `b` (with
`w ≥ 0`) gives real-rooted rows.  The coefficient formulas hold for all weights, including
zero.  The case `b = w = 1` is the A114580 pointing model
(`RealRooted.A114580.pointingModel`).

## Main results

* `WeightedBinaryRun.coeff_input`, `WeightedBinaryRun.coeff_row`: complete coefficient
  formulas.
* `WeightedBinaryRun.input_isPFPolynomial`, `WeightedBinaryRun.row_isPFPolynomial`: PF for
  `b, w ≥ 0`.
* `WeightedBinaryRun.row_splits_of_nonneg_pair`: real-rootedness for every real `b` and
  `w ≥ 0`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowWeightedBinaryRun.lean`).
-/

@[expose] public section

noncomputable section

open Polynomial RealRooted

namespace RealRooted.WeightedBinaryRun

/-- Supported weighted factorial coefficient. -/
def coefficient (b w : ℝ) (n k : ℕ) : ℝ :=
  if 2 * k ≤ n then
    (n.factorial : ℝ) * b ^ (n - 2 * k) * w ^ k /
      ((k.factorial : ℝ) * (k + 1).factorial * (n - 2 * k).factorial)
  else 0

/-- The finite weighted input polynomial. -/
def input (b w : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n / 2 + 1), monomial k (coefficient b w n k)

/-- The binary-run image of a weighted factorial input. -/
def row (b w : ℝ) (n : ℕ) : ℝ[X] :=
  binaryRunTransform n (input b w n)

/-- Coefficients outside the matching support vanish. -/
theorem coefficient_eq_zero_of_lt (b w : ℝ) {n k : ℕ} (h : n < 2 * k) :
    coefficient b w n k = 0 := by
  simp [coefficient, Nat.not_le.mpr h]

/-- The defining coefficient formula holds at every natural index. -/
theorem coeff_input (b w : ℝ) (n k : ℕ) :
    (input b w n).coeff k = coefficient b w n k := by
  rw [input, coeff_sum_range_monomial]
  split_ifs with hk
  · rfl
  · exact (coefficient_eq_zero_of_lt b w (by lia)).symm

/-- The input degree is bounded independently of either weight. -/
theorem input_degree_bound (b w : ℝ) (n : ℕ) :
    (input b w n).natDegree ≤ n / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_input, coefficient_eq_zero_of_lt b w (by lia)]

/-- Binomial presentation of the weighted input coefficient. -/
theorem coefficient_eq_binomial (b w : ℝ) (n k : ℕ) :
    coefficient b w n k = b ^ (n - 2 * k) * w ^ k *
      (n.choose k : ℝ) * ((n - k).choose k : ℝ) / ((k : ℝ) + 1) := by
  by_cases hk : 2 * k ≤ n
  · rw [coefficient, ite_eq_left hk,
      Nat.cast_choose ℝ (by lia : k ≤ n),
      Nat.cast_choose ℝ (by lia : k ≤ n - k),
      show n - k - k = n - 2 * k by lia, Nat.factorial_succ]
    push_cast
    have hfac (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, hk1]
  · rw [coefficient_eq_zero_of_lt b w (by lia),
      Nat.choose_eq_zero_of_lt (by lia : n - k < k), Nat.cast_zero]
    ring

/-- The constant coefficient records the unmatched-position weight. -/
theorem coefficient_zero (b w : ℝ) (n : ℕ) :
    coefficient b w n 0 = b ^ n := by
  rw [coefficient_eq_binomial]
  simp

/-- Negating the unmatched-position weight changes only the row sign. -/
theorem coefficient_neg_left (b w : ℝ) (n k : ℕ) :
    coefficient (-b) w n k = (-1 : ℝ) ^ n * coefficient b w n k := by
  by_cases hk : 2 * k ≤ n
  · have hsign : (-1 : ℝ) ^ (n - 2 * k) = (-1 : ℝ) ^ n := by
      calc
        _ = (-1 : ℝ) ^ (n - 2 * k) * ((-1 : ℝ) ^ 2) ^ k := by norm_num
        _ = (-1 : ℝ) ^ n := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk]
    simp only [coefficient, ite_eq_left hk]
    rw [neg_pow, hsign]
    ring
  · simp only [coefficient, ite_eq_right hk, mul_zero]

/-- The sign identity holds for the entire input, including zero weights. -/
theorem input_neg_left (b w : ℝ) (n : ℕ) :
    input (-b) w n = C ((-1 : ℝ) ^ n) * input b w n := by
  ext k
  rw [coeff_input, coeff_C_mul, coeff_input, coefficient_neg_left]

/-- Linearity transfers the input sign to the transformed row. -/
theorem row_neg_left (b w : ℝ) (n : ℕ) :
    row (-b) w n = C ((-1 : ℝ) ^ n) * row b w n := by
  change binaryRunTransform n (input (-b) w n) =
    C ((-1 : ℝ) ^ n) * binaryRunTransform n (input b w n)
  rw [input_neg_left]
  simpa only [smul_eq_C_mul] using
    binaryRunTransform_smul n ((-1 : ℝ) ^ n) (input b w n)

/-- Both parameter weights may vanish in the coefficient nonnegativity theorem. -/
theorem coefficient_nonneg {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (n k : ℕ) :
    0 ≤ coefficient b w n k := by
  unfold coefficient
  split_ifs <;> positivity

/-- A zero pair weight leaves only the constant term. -/
theorem input_zero_right (b : ℝ) (n : ℕ) :
    input b 0 n = C (b ^ n) := by
  ext k
  rw [coeff_input, coeff_C]
  by_cases hk : k = 0
  · subst k
    simp [coefficient_zero]
  · rw [coefficient_eq_binomial]
    simp [hk, zero_pow hk]

/-- A zero unmatched-position weight leaves at most the middle monomial.
For odd lengths its coefficient is zero. -/
theorem input_zero_left (w : ℝ) (n : ℕ) :
    input 0 w n = monomial (n / 2) (coefficient 0 w n (n / 2)) := by
  ext k
  rw [coeff_input]
  by_cases hk : k = n / 2
  · subst k
    simp
  · have hc : coefficient 0 w n k = 0 := by
      by_cases hkn : 2 * k ≤ n
      · have hpow : n - 2 * k ≠ 0 := by lia
        simp [coefficient, hkn, zero_pow hpow]
      · exact coefficient_eq_zero_of_lt 0 w (by lia)
    simp [hc, coeff_monomial, hk]

/-- At `b = w = 1` the weighted input is the inverse-factorial Motzkin input of A114580. -/
theorem input_one_one_eq_motzkin (n : ℕ) :
    input 1 1 n = motzkinWeightedInput (fun k ↦ ((k + 1).factorial : ℝ)⁻¹) n := by
  ext k
  rw [coeff_input, coeff_motzkinWeightedInput]
  by_cases hk : 2 * k ≤ n
  · rw [coefficient, ite_eq_left hk, completeMatchingCount_of_le hk]
    simp only [one_pow, mul_one]
    have hfac (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by positivity
    have htwo : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hfac, htwo]
  · rw [coefficient_eq_zero_of_lt 1 1 (by lia),
      completeMatchingCount_eq_zero (by lia)]
    ring

private theorem input_one_one_isPFPolynomial (n : ℕ) :
    IsPFPolynomial (input 1 1 n) := by
  rw [input_one_one_eq_motzkin]
  apply motzkinWeightedInput_isPFPolynomial
  simpa only [ascPochhammer_eval_two] using
    (isPFMultiplierSequence_inv_ascPochhammer (α := 2) (by norm_num))

/-- Nonzero unmatched-position weights identify the input with a scalar
multiple and variable rescaling of the inverse-factorial multiplier input. -/
theorem input_eq_rescaled (b w : ℝ) (hb : b ≠ 0) (n : ℕ) :
    input b w n = C (b ^ n) * (input 1 1 n).comp (C (w / b ^ 2) * X) := by
  ext k
  rw [coeff_input, coeff_C_mul, Polynomial.comp_C_mul_X_coeff, coeff_input]
  by_cases hk : 2 * k ≤ n
  · have hscale : b ^ n * (w / b ^ 2) ^ k = b ^ (n - 2 * k) * w ^ k := by
      have hn : n = 2 * k + (n - 2 * k) := by lia
      conv_lhs => rw [hn, pow_add]
      rw [div_pow, pow_mul]
      field_simp [hb]
    simp only [coefficient, ite_eq_left hk, one_pow, mul_one]
    linear_combination
      -((n.factorial : ℝ) /
        ((k.factorial : ℝ) * (k + 1).factorial * (n - 2 * k).factorial)) * hscale
  · rw [coefficient_eq_zero_of_lt b w (by lia),
      coefficient_eq_zero_of_lt 1 1 (by lia)]
    ring

/-- Nonnegative weights give a PF input, including both parameter boundaries. -/
theorem input_isPFPolynomial {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (n : ℕ) :
    IsPFPolynomial (input b w n) := by
  by_cases hb0 : b = 0
  · subst b
    rw [input_zero_left]
    simpa only [C_mul_X_pow_eq_monomial] using
      (IsPFPolynomial.of_C_nonneg
        (coefficient_nonneg (b := 0) (w := w) (by norm_num) hw n (n / 2))).mul
        (isPFPolynomial_X_pow (n / 2))
  by_cases hw0 : w = 0
  · subst w
    rw [input_zero_right]
    exact IsPFPolynomial.of_C_nonneg (pow_nonneg hb n)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  rw [input_eq_rescaled b w hb0]
  have hcomp : IsPFPolynomial ((input 1 1 n).comp (C (w / b ^ 2) * X)) := by
    simpa only [C_0, add_zero] using
      (IsPFPolynomial.comp_C_mul_X_add_C (a := w / b ^ 2) (d := 0)
        (by positivity) le_rfl (input_one_one_isPFPolynomial n))
  exact hcomp.const_mul (pow_pos hbpos n)

/-- The binary-run rows are PF at every nonnegative pair of weights. -/
theorem row_isPFPolynomial {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (n : ℕ) :
    IsPFPolynomial (row b w n) := by
  change IsPFPolynomial (binaryRunTransform n (input b w n))
  apply (input_isPFPolynomial hb hw n).binaryRunTransform
  exact (input_degree_bound b w n).trans (by lia)

/-- Every weighted binary-run row splits over the reals. -/
theorem row_splits {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (n : ℕ) :
    (row b w n).Splits :=
  (row_isPFPolynomial hb hw n).splits

/-- The unmatched-position weight may have either sign when the pair weight
is nonnegative. -/
theorem row_splits_of_nonneg_pair (b w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    (row b w n).Splits := by
  by_cases hb : 0 ≤ b
  · exact row_splits hb hw n
  · have he : row b w n = C ((-1 : ℝ) ^ n) * row (-b) w n := by
      simpa only [neg_neg] using row_neg_left (-b) w n
    rw [he]
    exact (row_splits (b := -b) (w := w) (by linarith) hw n).C_mul _

/-- One weighted binary-run coefficient contribution. -/
def term (b w : ℝ) (n m k : ℕ) : ℝ :=
  b ^ (n - 2 * m) * w ^ m *
    (if m = 0 then
      if k = 0 then 1 else 0
    else if k = 0 then 0
    else
      ((n - m).choose m : ℝ) * ((m - 1).choose (k - 1) : ℝ) *
        ((n + 1 - m).choose k : ℝ) / ((m : ℝ) + 1))

/-- Complete finite row coefficient formula, without parameter sign assumptions. -/
theorem coeff_row (b w : ℝ) (n k : ℕ) :
    (row b w n).coeff k = ∑ m ∈ Finset.range (n + 1), term b w n m k := by
  rw [row, coeff_binaryRunTransform_eq_sum_range
    ((input_degree_bound b w n).trans (by lia))]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_input, coefficient_eq_binomial]
  by_cases hm0 : m = 0
  · subst m
    rw [binaryRunPolynomial_zero, coeff_one]
    simp [term]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  by_cases hk0 : k = 0
  · subst k
    rw [coeff_zero_binaryRunPolynomial_of_pos n m hmpos]
    simp [term, hm0]
  rw [coeff_binaryRunPolynomial_of_pos_formula n m k hmpos (Nat.pos_of_ne_zero hk0)]
  simp only [term, ite_eq_right hm0, ite_eq_right hk0]
  have hmn : m ≤ n := by simpa using (Finset.mem_range.mp hm)
  have hchoose : (n.choose m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero hmn
  field_simp [hchoose]

/-- The constant term of the transformed row is unchanged. -/
theorem coeff_zero_row (b w : ℝ) (n : ℕ) :
    (row b w n).coeff 0 = b ^ n := by
  rw [coeff_row, Finset.sum_eq_single 0]
  · simp [term]
  · intro m hm hm0
    simp [term, hm0]
  · simp

/-- The transformed row has degree at most half its length, even at zero weights. -/
theorem row_degree_bound (b w : ℝ) (n : ℕ) :
    (row b w n).natDegree ≤ n / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_row]
  apply Finset.sum_eq_zero
  intro m hm
  have hk0 : k ≠ 0 := by lia
  by_cases hm0 : m = 0
  · simp [term, hm0, hk0]
  rw [term, ite_eq_right hm0, ite_eq_right hk0]
  by_cases hkm : k ≤ m
  · rw [Nat.choose_eq_zero_of_lt (by lia : n - m < m), Nat.cast_zero]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by lia : m - 1 < k - 1), Nat.cast_zero]
    ring

end RealRooted.WeightedBinaryRun
