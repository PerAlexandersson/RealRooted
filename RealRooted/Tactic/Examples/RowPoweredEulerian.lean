module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `poweredEulerian` row route

Eulerian polynomials times powers of `1 + X`, given by their differential recurrence, followed by
recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The triangle A101842: the exponent of `1 + X` in the first row is one. -/
private def firstPowerRows : ℕ → ℝ[X]
  | 0 => 1 + X
  | n + 1 => (X - X ^ 3) * (firstPowerRows n).derivative
      + (1 + X + C (2 + 2 * (n : ℝ)) * X ^ 2) * firstPowerRows n

/-- The triangle A165891: the first row is `1`. -/
private def zerothPowerRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X - X ^ 3) * (zerothPowerRows n).derivative
      + (1 + 2 * X + C (1 + 2 * (n : ℝ)) * X ^ 2) * zerothPowerRows n

/-- The first row `(1 + X) ^ 4` with the recurrence for the exponent `e`. -/
private def fourthPowerRows (e : ℝ) : ℕ → ℝ[X]
  | 0 => (1 + X) ^ 4
  | n + 1 => X * (1 - X) * (1 + X) * (fourthPowerRows e n).derivative
      + (1 + C (2 - e) * X + C (2 * (n : ℝ) + e + 1) * X ^ 2) * fourthPowerRows e n

example (n : ℕ) : (firstPowerRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (zerothPowerRows n).Splits := by
  rr_row_splits

example : ∀ n : ℕ, (fourthPowerRows 4 n).Splits := by
  rr_row_splits (via := poweredEulerian)

/-! An exponent that does not match the first row, and a later row that breaks the recurrence. -/

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X - X ^ 3) * (lateRows n).derivative
      + (1 + 2 * X + C (1 + 2 * (n : ℝ) + if n = 20 then 1 else 0) * X ^ 2) * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (fourthPowerRows 3 n).Splits := by rr_row_splits (via := poweredEulerian)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := poweredEulerian)
  trivial
