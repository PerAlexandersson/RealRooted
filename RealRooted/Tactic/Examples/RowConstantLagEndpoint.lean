module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `constantLagEndpoint` row route

Recurrences with constant coefficients whose rows satisfy a first-order differential identity with
endpoint operator, followed by recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The triangle A049324 without its first three rows.  The rows gain roots at `0`, so the route
reflects them, after continuing them to the row `1`. -/
private def reflectedRows : ℕ → ℝ[X]
  | 0 => 15 * X + 9 * X ^ 2 + X ^ 3
  | 1 => 18 * X + 36 * X ^ 2 + 12 * X ^ 3 + X ^ 4
  | 2 => 9 * X + 81 * X ^ 2 + 66 * X ^ 3 + 15 * X ^ 4 + X ^ 5
  | n + 3 => X * reflectedRows (n + 2) + 3 * X * reflectedRows (n + 1) + 3 * X * reflectedRows n

/-- The rows of the same triangle at `-9 - X`, up to sign.  They gain roots at `-9`. -/
private def increasingRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 6 + X
  | 2 => 30 + 12 * X + X ^ 2
  | n + 3 => (9 + X) * increasingRows (n + 2) - (27 + 3 * X) * increasingRows (n + 1)
      + (27 + 3 * X) * increasingRows n

example (n : ℕ) : (reflectedRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (increasingRows n).Splits := by
  rr_row_splits (via := constantLagEndpoint)

example (n : ℕ) : (increasingRows (2 * n + 1)).Splits := by
  rr_row_splits (via := constantLagEndpoint)

/-! A changed multiplier and a changed initial row: there is no differential identity. -/

private def wrongMultiplierRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 3 + X
  | 2 => 3 + 6 * X + X ^ 2
  | n + 3 => X * wrongMultiplierRows (n + 2) + 3 * X * wrongMultiplierRows (n + 1)
      + 4 * X * wrongMultiplierRows n

private def wrongInitialRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 3 + X
  | 2 => 4 + 6 * X + X ^ 2
  | n + 3 => X * wrongInitialRows (n + 2) + 3 * X * wrongInitialRows (n + 1)
      + 3 * X * wrongInitialRows n

example : True := by
  fail_if_success
    have : ∀ n, (wrongMultiplierRows n).Splits := by
      rr_row_splits (via := constantLagEndpoint)
  fail_if_success
    have : ∀ n, (wrongInitialRows n).Splits := by
      rr_row_splits (via := constantLagEndpoint)
  trivial
