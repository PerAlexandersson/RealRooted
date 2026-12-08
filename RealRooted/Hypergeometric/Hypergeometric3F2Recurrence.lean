module

public import RealRooted.Hypergeometric.Hypergeometric3F2Coefficients
import RealRooted.Mathlib.Algebra.Polynomial.Derivative

/-!
# A differential recurrence for double-step Pochhammer rows

We prove equation (1) of Theorem 1 in the unpublished short proof of A087727.
The output degree is `n + 2`; the parameters `N, M, B, D, E` in that proof
are consequently evaluated at `n + 2`. The cleared coefficient identities
include all support boundaries and allow the vanishing lag coefficient.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Hypergeometric

/-- The coefficient of the Euler derivative at output degree `n + 2`. -/
def doublePochhammerB (a b : ℝ) (n : ℕ) : ℝ := 3 * (3 * (n + 2) + a + b - 3)

/-- The positive normalization at output degree `n + 2`. -/
def doublePochhammerD (a b : ℝ) (n : ℕ) : ℝ :=
  6 * (n + a + b) * (n + a + 1) * (n + b + 1) / (3 * (n + 2) + a + b - 2)

/-- The lag-two coefficient at output degree `n + 2`, including zero on the boundary. -/
def doublePochhammerE (a b : ℝ) (n : ℕ) : ℝ :=
  3 * (n + 1) * ((n + 1) ^ 2 - (b - a) ^ 2) / (3 * (n + 2) + a + b - 5)

/-- The numerator of the differential update, in expanded Euler-operator form. -/
def doublePochhammerStep (a b : ℝ) (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  C (doublePochhammerD a b n - doublePochhammerE a b n) * f +
    C (doublePochhammerB a b n) * (X * f.derivative) +
    C (2 * doublePochhammerB a b n) *
      (X * (C ((n : ℝ) + a + b) * f + C 2 * (X * f.derivative))) +
    C (doublePochhammerE a b n) * g

/-- The normalization in the recurrence never vanishes for positive parameters. -/
theorem doublePochhammerD_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < doublePochhammerD a b n := by
  unfold doublePochhammerD
  apply div_pos
  · positivity
  · have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

private lemma coefficient_identity {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (n : ℕ)
    (k : ℝ) :
    (n + 1) * (n + 2) * doublePochhammerD a b n * (n + a + b + 2 * k) *
        (n + a + b + 2 * k - 1) =
      (n + a + b) * ((n + 1) * ((n + 2 - k) * (n + a + b + 2 * k - 1) *
          (doublePochhammerD a b n - doublePochhammerE a b n +
            doublePochhammerB a b n * k) +
        2 * doublePochhammerB a b n * k * (k + a - 1) * (k + b - 1)) +
        doublePochhammerE a b n * (n + a + b - 1) *
          (n + 2 - k) * (n + 1 - k)) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h₁ : 3 * ((n : ℝ) + 2) + a + b - 2 ≠ 0 := by linarith
  have h₂ : 3 * ((n : ℝ) + 2) + a + b - 5 ≠ 0 := by linarith
  have hd : doublePochhammerD a b n * (3 * ((n : ℝ) + 2) + a + b - 2) =
      6 * (n + a + b) * (n + a + 1) * (n + b + 1) :=
    div_mul_cancel₀ _ h₁
  have he : doublePochhammerE a b n * (3 * ((n : ℝ) + 2) + a + b - 5) =
      3 * (n + 1) * ((n + 1) ^ 2 - (b - a) ^ 2) := div_mul_cancel₀ _ h₂
  unfold doublePochhammerB
  linear_combination
    ((n + 1) * k * (n + a + b + 2 * k - 1)) * hd +
    ((n + a + b) * (n + 2 - k) * k) * he

private lemma row_two (a b : ℝ) (n k : ℕ) :
    ((n : ℝ) + 2) * (n + 1) * (n + a + b + 2 * k) *
        (n + a + b + 2 * k - 1) * doublePochhammerCoeff a b n k =
      (n + a + b) * (n + a + b - 1) * (n + 2 - k) * (n + 1 - k) *
        doublePochhammerCoeff a b (n + 2) k := by
  have h₁ := doublePochhammerCoeff_row_succ a b n k
  have h₂ := doublePochhammerCoeff_row_succ a b (n + 1) k
  push_cast at h₂
  linear_combination
    (((n : ℝ) + 2) * (n + a + b + 2 * k)) * h₁ +
    ((n + a + b - 1) * (n + 1 - k)) * h₂

private lemma row_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    ((n : ℝ) + 2) * (n + a + b + 2 * (k + 1)) *
        (n + a + b + 2 * (k + 1) - 1) * (n + a + b + 2 * k) *
          doublePochhammerCoeff a b (n + 1) k =
      (n + a + b) * (k + 1) * (k + a) * (k + b) *
        doublePochhammerCoeff a b (n + 2) (k + 1) := by
  have h₁ := doublePochhammerCoeff_row_succ a b (n + 1) k
  have h₂ := doublePochhammerCoeff_succ ha hb (n + 2) k
  push_cast at h₁ h₂
  linear_combination
    ((n + a + b + 2 * (k + 1)) * (n + a + b + 2 * (k + 1) - 1)) * h₁ -
    (n + a + b) * h₂

/-- The double-step Pochhammer family satisfies the differential lag-two recurrence. -/
theorem doublePochhammer_recurrence {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (n : ℕ) :
    C (doublePochhammerD a b n) * doublePochhammer a b (n + 2) =
      doublePochhammerStep a b n (doublePochhammer a b (n + 1))
        (doublePochhammer a b n) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := by linarith
  ext k
  cases k with
  | zero => simp [doublePochhammerStep]
  | succ k =>
    simp only [doublePochhammerStep, coeff_add, coeff_C_mul, coeff_X_mul,
      coeff_X_mul_derivative, coeff_derivative, coeff_doublePochhammer]
    have h₁ := doublePochhammerCoeff_row_succ a b (n + 1) (k + 1)
    have h₂ := row_two a b n (k + 1)
    have h₃ := row_shift ha₀ hb₀ n k
    have h₄ := coefficient_identity ha hb n ((k : ℝ) + 1)
    push_cast at h₁ h₂ h₃
    have hscale : ((n : ℝ) + 2) * (n + 1) * (n + a + b + 2 * (k + 1)) *
        (n + a + b + 2 * (k + 1) - 1) ≠ 0 := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      apply ne_of_gt
      refine mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by positivity)) ?_
      linarith
    apply mul_left_cancel₀ hscale
    linear_combination
      (doublePochhammerCoeff a b (n + 2) (k + 1)) * h₄ -
      ((n + 1) * (n + a + b + 2 * (k + 1) - 1) *
        (doublePochhammerD a b n - doublePochhammerE a b n +
          doublePochhammerB a b n * (k + 1))) * h₁ -
      doublePochhammerE a b n * h₂ -
      (2 * doublePochhammerB a b n * (n + 1)) * h₃

end RealRooted.Hypergeometric
