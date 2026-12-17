module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `jensenRatio` row route

Normalized Jensen rows with one and with two parameters, followed by recurrences that the route
must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The rows with the single parameter `a`; `a = 1` gives the coefficients `(n choose k) ^ 2`. -/
private def oneParameterRows (a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => C (2 / ((n : ℝ) + 2 * a)) * (X - X ^ 2) * (oneParameterRows a (n + 1)).derivative
      + (1 + C (1 + ((n : ℝ) + 1) * (2 / ((n : ℝ) + 2 * a))) * X) * oneParameterRows a (n + 1)

/-- The multiplier of the derivative for two parameters with sum `u` and product `v`. -/
local notation "jensenSlope(" u ", " v ", " n ")" =>
  (3 * (n : ℝ) + 2 * u) * (3 * n + 2 * u + 2) / ((n + u) * (n ^ 2 + 2 * n * u + 4 * v))

/-- The multiplier of the earlier row for two parameters with sum `u` and product `v`. -/
local notation "jensenLag(" u ", " v ", " n ")" =>
  2 * ((n : ℝ) + 1) * (n ^ 2 + n * u + v) * (3 * n + 2 * u + 2) /
    ((n + u) * (3 * n + 2 * u - 1) * (n ^ 2 + 2 * n * u + 4 * v))

/-- The rows with two parameters of sum `u` and product `v`.  The parameters `1, 1` give A181543,
with the coefficients `(n choose k) ^ 3`, and `3 / 2, 2` give A111910. -/
private def twoParameterRows (u v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => C (jensenSlope(u, v, n)) * (X - X ^ 2) * (twoParameterRows u v (n + 1)).derivative
      + (C (1 - jensenLag(u, v, n))
          + C (1 - jensenLag(u, v, n) + ((n : ℝ) + 1) * jensenSlope(u, v, n)) * X)
        * twoParameterRows u v (n + 1)
      + C (jensenLag(u, v, n)) * (1 + 2 * X + X ^ 2) * twoParameterRows u v n

example (n : ℕ) : (oneParameterRows (5 / 3) n).Splits := by
  rr_row_splits (via := jensenRatio)

example (n : ℕ) : (twoParameterRows 2 1 n).Splits := by
  rr_row_splits (via := jensenRatio)

example (n : ℕ) : (twoParameterRows (7 / 2) 3 n).Splits := by
  rr_row_splits (via := jensenRatio)

example (n : ℕ) : (twoParameterRows 5 6 (2 * n)).Splits := by
  rr_row_splits (via := jensenRatio)

/-! A negative parameter, parameters that are not real, and a later row that breaks the
recurrence. -/

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => C (2 / ((n : ℝ) + 2)) * (X - X ^ 2) * (lateRows (n + 1)).derivative
      + (1 + C (1 + ((n : ℝ) + 1) * (2 / ((n : ℝ) + 2))) * X) * lateRows (n + 1)
      + C (if n = 20 then 1 else 0) * X * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (oneParameterRows (-1 / 3) n).Splits := by rr_row_splits (via := jensenRatio)
  fail_if_success
    have : ∀ n, (twoParameterRows 1 1 n).Splits := by rr_row_splits (via := jensenRatio)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := jensenRatio)
  trivial
