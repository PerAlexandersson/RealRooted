module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `ladder` and `pathSquare` row routes

Scalar recurrences of weighted ladders and of weighted squares of paths, followed by recurrences
that the routes must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The matching polynomials of a ladder with weights `u` and `v`; A046741 is `u = v = 1`. -/
private def ladderRows (u v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + C u * X
  | 2 => 1 + C (2 * (u + v)) * X + C (u ^ 2 + v ^ 2) * X ^ 2
  | n + 3 => (1 + C (u + v) * X) * ladderRows u v (n + 2)
      + (C v * X + C (v * (v - u)) * X ^ 2) * ladderRows u v (n + 1)
      - C (v ^ 3) * X ^ 3 * ladderRows u v n

/-- The matching polynomials of the square of a path with weights `u` and `v`. -/
private def pathSquareRows (u v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1 + C u * X
  | 3 => 1 + C (2 * u + v) * X
  | n + 4 => pathSquareRows u v (n + 3) + C u * X * pathSquareRows u v (n + 2)
      + C v * X * pathSquareRows u v (n + 1) + C (v ^ 2) * X ^ 2 * pathSquareRows u v n

example (n : ℕ) : (ladderRows 1 1 n).Splits := by
  rr_row_splits

example (n : ℕ) : (ladderRows (5 / 2) (2 / 3) n).Splits := by
  rr_row_splits (via := ladder)

example (n : ℕ) : (pathSquareRows (7 / 2) (4 / 5) (3 * n + 1)).Splits := by
  rr_row_splits (via := pathSquare)

/-! A negative weight, and a seed that does not fit the weights. -/

private def wrongSeedRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | 2 => 1 + 4 * X + 3 * X ^ 2
  | n + 3 => (1 + 2 * X) * wrongSeedRows (n + 2) + X * wrongSeedRows (n + 1)
      - X ^ 3 * wrongSeedRows n

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1 + X
  | 3 => 1 + 3 * X
  | n + 4 => lateRows (n + 3) + X * lateRows (n + 2) + X * lateRows (n + 1)
      + C (if n = 20 then 2 else 1) * X ^ 2 * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (ladderRows (-1) 1 n).Splits := by rr_row_splits (via := ladder)
  fail_if_success
    have : ∀ n, (wrongSeedRows n).Splits := by rr_row_splits (via := ladder)
  fail_if_success
    have : ∀ n, (pathSquareRows 1 (-1) n).Splits := by rr_row_splits (via := pathSquare)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := pathSquare)
  trivial
