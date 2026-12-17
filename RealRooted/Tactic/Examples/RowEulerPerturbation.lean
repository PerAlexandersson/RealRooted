module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `eulerPerturbation` row route

Combinations of generalized Eulerian and binomial rows, given by their first three rows and a
recurrence of order three, followed by recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The rows `c * generalizedEulerian s n + (1 - c) * (1 + X) ^ n`, with the third seed
`1 + m * X + X ^ 2` where `m = 2 + 2 * c * s`. -/
private def blendedRows (s m : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | 2 => 1 + C m * X + X ^ 2
  | n + 3 =>
      (1 + C (((n : ℝ) + 2) / (n + 1))
          + C (s * (n + 2) + 1 + ((n : ℝ) + 2) / (n + 1)) * X) * blendedRows s m (n + 2)
        + (C s * X - C s * X ^ 2) * (blendedRows s m (n + 2)).derivative
        - C (((n : ℝ) + 2) / (n + 1)) * (1 + X) * (1 + C (s * (n + 1) + 1) * X)
          * blendedRows s m (n + 1)
        - C (((n : ℝ) + 2) / (n + 1) * s) * (X - X ^ 3) * (blendedRows s m (n + 1)).derivative

-- A141690, A141696 and A141697 (`s = 1` and `c = 2, 3, 7`), and A147565 (`s = 2`, `c = 1 / 2`).
example (n : ℕ) : (blendedRows 1 6 n).Splits := by
  rr_row_splits

example (n : ℕ) : (blendedRows 1 8 n).Splits := by
  rr_row_splits

example (n : ℕ) : (blendedRows 1 16 n).Splits := by
  rr_row_splits

example (n : ℕ) : (blendedRows 2 4 n).Splits := by
  rr_row_splits

example (n : ℕ) : (blendedRows (7 / 3) (25 / 2) (n + 4)).Splits := by
  rr_row_splits (via := eulerPerturbation)

/-! A weight below one half, a dilation below one, and a later row that breaks the recurrence. -/

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | 2 => 1 + 6 * X + X ^ 2
  | n + 3 =>
      generalizedEulerianStep 1 (n + 2) (lateRows (n + 2))
        + C (((n : ℝ) + 2) / (n + 1)) * (1 + X)
          * (lateRows (n + 2) - generalizedEulerianStep 1 (n + 1) (lateRows (n + 1)))
        + C (if n = 20 then 1 else 0) * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (blendedRows 1 (14 / 5) n).Splits := by
      rr_row_splits (via := eulerPerturbation)
  fail_if_success
    have : ∀ n, (blendedRows (1 / 2) 6 n).Splits := by rr_row_splits (via := eulerPerturbation)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := eulerPerturbation)
  trivial
