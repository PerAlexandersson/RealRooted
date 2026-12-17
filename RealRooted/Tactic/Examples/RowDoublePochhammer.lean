module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `doublePochhammer` row route

Direct and reversed double-step Pochhammer rows at the corners and in the interior of the
parameter strip `1 ≤ a ≤ b ≤ a + 1`, with their recurrences divided by the normalization.
-/

open Polynomial RealRooted RealRooted.Hypergeometric

noncomputable section

private def directRows (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + C ((a + b) * (a + b + 1) / (a * b)) * X
  | n + 2 => C ((doublePochhammerD a b n - doublePochhammerE a b n) / doublePochhammerD a b n)
        * directRows a b (n + 1)
      + C (doublePochhammerB a b n / doublePochhammerD a b n) * X
        * (directRows a b (n + 1)).derivative
      + C (2 * doublePochhammerB a b n * ((n : ℝ) + a + b) / doublePochhammerD a b n) * X
        * directRows a b (n + 1)
      + C (4 * doublePochhammerB a b n / doublePochhammerD a b n) * X ^ 2
        * (directRows a b (n + 1)).derivative
      + C (doublePochhammerE a b n / doublePochhammerD a b n) * directRows a b n

private def reversedRows (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C ((a + b) * (a + b + 1) / (a * b)) + X
  | n + 2 => C ((2 * doublePochhammerB a b n * ((n : ℝ) + a + b)
          + 4 * doublePochhammerB a b n * (n + 1)) / doublePochhammerD a b n)
        * reversedRows a b (n + 1)
      + C ((doublePochhammerD a b n - doublePochhammerE a b n
          + doublePochhammerB a b n * (n + 1)) / doublePochhammerD a b n) * X
        * reversedRows a b (n + 1)
      - C (4 * doublePochhammerB a b n / doublePochhammerD a b n) * X
        * (reversedRows a b (n + 1)).derivative
      - C (doublePochhammerB a b n / doublePochhammerD a b n) * X ^ 2
        * (reversedRows a b (n + 1)).derivative
      + C (doublePochhammerE a b n / doublePochhammerD a b n) * X ^ 2 * reversedRows a b n

example (n : ℕ) : (directRows 1 1 n).Splits := by
  rr_row_splits (via := doublePochhammer)

example (n : ℕ) : (directRows 2 (5 / 2) n).Splits := by
  rr_row_splits (via := doublePochhammer)

example (n : ℕ) : (reversedRows 1 2 n).Splits := by
  rr_row_splits (via := doublePochhammer)

example (n : ℕ) : Interlaces (reversedRows 2 2 n) (reversedRows 2 2 (n + 1)) := by
  rr_row_interlaces (via := doublePochhammer)

/-- The triangle A087727.  Its recurrence also has the derivative-lag form. -/
private def derivativeLagRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 5 * X
  | n + 2 => C (3 * (3 * (n : ℝ) + 8) / (2 * (n + 4) * (n + 5))) * (X + 4 * X ^ 2)
        * (derivativeLagRows (n + 1)).derivative
      + (C (((n : ℝ) ^ 2 + 17 * n + 40) / (2 * (n + 4) * (n + 5)))
        + C (3 * (3 * (n : ℝ) + 8) / (n + 4)) * X) * derivativeLagRows (n + 1)
      + C ((n : ℝ) * (n + 1) / (2 * (n + 4) * (n + 5))) * derivativeLagRows n

example (n : ℕ) : (derivativeLagRows n).Splits := by
  rr_row_splits

-- The parameters must lie in the strip `1 ≤ a ≤ b ≤ a + 1`.
example : True := by
  fail_if_success
    have : ∀ n : ℕ, (reversedRows 1 3 n).Splits := by rr_row_splits (via := doublePochhammer)
  trivial
