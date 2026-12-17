module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `affineEndpoint` row route

Endpoint recurrences with an affine multiplicity schedule and first rows of degree at most two,
followed by recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The triangle A132166: the endpoint is `-36` and the schedule is `(n - 3) / 6`. -/
private def quadraticSeedRows : ℕ → ℝ[X]
  | 0 => 336 + 42 * X + X ^ 2
  | n + 1 => C (2 / ((n : ℝ) + 4)) * ((C (18 : ℝ) * X + C (1 / 2) * X ^ 2)
        * (quadraticSeedRows n).derivative
      + (C (27 + 3 * (n : ℝ)) + X) * quadraticSeedRows n)

/-- The step with endpoint `-c`, linear coefficient `a` and the schedule `(n - r) / L`, scaled by
the positive factor `(n + 1) / (n + 2)`, with the first row `p`. -/
private def scheduledRows (c a L r : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | n + 1 => C (((n : ℝ) + 1) / (n + 2)) * (X ^ 2 + C c * X)
        * (scheduledRows c a L r p n).derivative
      + C (((n : ℝ) + 1) / (n + 2)) * (C a * X + C (c * (a + ((n : ℝ) - r) / L)))
        * scheduledRows c a L r p n

private def linearSeedRows : ℕ → ℝ[X]
  | 0 => 2 + 3 * X
  | n + 1 => (X ^ 2 + C (5 / 2) * X) * (linearSeedRows n).derivative
      + (C (3 / 2) * X + C (5 / 2 * (3 / 2 + ((n : ℝ) - 1) / 4))) * linearSeedRows n

example (n : ℕ) : (quadraticSeedRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (linearSeedRows n).Splits := by
  rr_row_splits (via := affineEndpoint)

example (n : ℕ) : (scheduledRows 7 (4 / 3) 2 1 1 n).Splits := by
  rr_row_splits (via := affineEndpoint)

/-! A schedule that is not integral, and a root of the first row outside the window. -/

private def wrongScheduleRows : ℕ → ℝ[X]
  | 0 => 2 + 3 * X
  | n + 1 => (X ^ 2 + C (5 / 2) * X) * (wrongScheduleRows n).derivative
      + (C (3 / 2) * X + C (5 / 2 * (3 / 2 + 2 * ((n : ℝ) - 1) / 5))) * wrongScheduleRows n

private def wrongSeedRows : ℕ → ℝ[X]
  | 0 => 8 + 3 * X
  | n + 1 => (X ^ 2 + C (5 / 2) * X) * (wrongSeedRows n).derivative
      + (C (3 / 2) * X + C (5 / 2 * (3 / 2 + ((n : ℝ) - 1) / 4))) * wrongSeedRows n

example : True := by
  fail_if_success
    have : ∀ n, (wrongScheduleRows n).Splits := by rr_row_splits (via := affineEndpoint)
  fail_if_success
    have : ∀ n, (wrongSeedRows n).Splits := by rr_row_splits (via := affineEndpoint)
  trivial
