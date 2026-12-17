module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples: recurrence coefficients defined by cases on small indices

A three-term recurrence whose lag coefficient is a `match` or an `if` on the index: the side
goals of the interlacing theorems are closed case by case after the coefficient is unfolded.
Synthetic rows, two OEIS triangles, and rows that must be rejected.
-/

open Polynomial RealRooted

noncomputable section

private def matchLag : ℕ → ℝ
  | 0 => 3
  | 1 => 1 / 2
  | _ => 2

private def matchRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + 1
  | n + 2 => (X + C 1) * matchRows (n + 1) - C (matchLag n) * matchRows n

private def ifLag (n : ℕ) : ℝ := if n < 2 then 1 else 3

private def ifRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => (C 2 * X - C 1) * ifRows (n + 1) - C (ifLag (n + 1)) * ifRows n

example (n : ℕ) : (matchRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (ifRows n).Splits := by
  rr_row_splits

/-! The OEIS rows. -/

private def a102587Lag : ℕ → ℝ
  | 1 => 2
  | _ => 1

private def a102587 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C 1
  | n + 2 => (X - C 1) * a102587 (n + 1) - C (a102587Lag (n + 1)) * a102587 n

private def a181332Lag : ℕ → ℝ
  | 1 => 1
  | _ => 2

private def a181332 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C 1
  | n + 2 => (X + C 3) * a181332 (n + 1) - C (a181332Lag (n + 1)) * a181332 n

-- A102587: the lag coefficient `2` at index `1`, `1` otherwise.
example (n : ℕ) : (a102587 n).Splits := by
  rr_row_splits

-- A181332: the lag coefficient `1` at index `1`, `2` otherwise.
example (n : ℕ) : (a181332 n).Splits := by
  rr_row_splits

/-! A negative early lag makes the second row `X ^ 2 + 1`. -/

private def negativeLag : ℕ → ℝ
  | 0 => -1
  | _ => 1

private def negativeRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * negativeRows (n + 1) - C (negativeLag n) * negativeRows n

example : True := by
  fail_if_success
    have : ∀ n, (negativeRows n).Splits := by rr_row_splits
  trivial
