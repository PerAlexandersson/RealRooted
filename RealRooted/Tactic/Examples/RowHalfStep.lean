module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `halfStep` row route

Euler steps with a positive lag of two, three and four rows, followed by recurrences that the
route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The triangle A059022, with the lag weight `(n + 5) * (n + 4) / 2`. -/
private def lagThreeRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => X * (lagThreeRows (n + 2)).derivative + lagThreeRows (n + 2)
      + C (((n : ℝ) + 5) * (n + 4) / 2) * X * lagThreeRows n

/-- The triangle A059023, with the lag weight `(n + 7) * (n + 6) * (n + 5) / 6`. -/
private def lagFourRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 => X * (lagFourRows (n + 3)).derivative + lagFourRows (n + 3)
      + C (((n : ℝ) + 7) * (n + 6) * (n + 5) / 6) * X * lagFourRows n

/-- A lag of two rows with the weight `a * n ^ 2 - n + b`. -/
private def quadraticLagRows (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => (X * quadraticLagRows a b (n + 1)).derivative
      + C (a * n ^ 2 - n + b) * X * quadraticLagRows a b n

example (n : ℕ) : (lagThreeRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (lagFourRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (quadraticLagRows 3 (1 / 2) n).Splits := by
  rr_row_splits (via := halfStep)

/-! A lag weight with a negative value, and seeds that are not `1`. -/

private def wrongSeedRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => X * (wrongSeedRows (n + 2)).derivative + wrongSeedRows (n + 2)
      + C ((n : ℝ) + 1) * X * wrongSeedRows n

/-- The weight is positive for `n < 20` only. -/
private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => X * (lateRows (n + 2)).derivative + lateRows (n + 2)
      + C (20 - (n : ℝ)) * X * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (quadraticLagRows 1 0 n).Splits := by rr_row_splits (via := halfStep)
  fail_if_success
    have : ∀ n, (wrongSeedRows n).Splits := by rr_row_splits (via := halfStep)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := halfStep)
  trivial
