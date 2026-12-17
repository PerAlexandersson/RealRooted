module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `reflected` row route

Linear recurrences whose leading multiplier has odd degree and a negative leading coefficient:
the rows `c * P n (-X)` satisfy a recurrence with the usual signs.  Synthetic rows with constant
and with index-dependent multipliers, rows whose reflection needs the sign `c = -1`, three OEIS
triangles, and recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

private def constantRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 - 3 * X
  | n + 2 => (C 2 - C 3 * X) * constantRows (n + 1) - C 4 * constantRows n

private def indexRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -X - 1
  | n + 2 => -(C ((n : ℝ) + 1) * X + 1) * indexRows (n + 1) - C ((n : ℝ) + 2) * indexRows n

private def negatedRows : ℕ → ℝ[X]
  | 0 => 0
  | 1 => -1
  | n + 2 => (C 3 - X) * negatedRows (n + 1) - C 2 * negatedRows n

example (n : ℕ) : (constantRows n).Splits := by
  rr_row_splits (via := reflected)

example (n : ℕ) : (indexRows n).Splits := by
  rr_row_splits (via := reflected)

example : ∀ n, (negatedRows n).Splits := by
  rr_row_splits (via := reflected)

/-! The OEIS rows, with plain `rr_row_splits`. -/

private def a124039Full : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -(X - C 3)
  | n + 2 => -X * a124039Full (n + 1) - a124039Full n

private def a124039 (n : ℕ) : ℝ[X] :=
  a124039Full (n + 2)

private def a179900 : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -(C 1 * X - C 5)
  | n + 2 => -(C 1 * X - C 5) * a179900 (n + 1) - C 1 * a179900 n

private def a285072 : ℕ → ℝ[X]
  | 0 => 0
  | 1 => -1
  | n + 2 => (C 2 - C 1 * X) * a285072 (n + 1) - a285072 n

-- A124039: the leading multiplier `-X`, through a shifted wrapper.
example (n : ℕ) : (a124039 n).Splits := by
  rr_row_splits

-- A179900: the leading multiplier `5 - X`.
example (n : ℕ) : (a179900 n).Splits := by
  rr_row_splits

-- A285072: the leading multiplier `2 - X`; the reflected rows need the sign `-1`.
example (n : ℕ) : (a285072 n).Splits := by
  rr_row_splits

/-! The reflection does not repair an even leading multiplier, the reflected rows of the
Fibonacci polynomials are not real-rooted, and a positive leading multiplier needs no
reflection. -/

private def evenRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -X
  | n + 2 => -X ^ 2 * evenRows (n + 1) - evenRows n

private def fibonacciRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => -X
  | n + 2 => -X * fibonacciRows (n + 1) + fibonacciRows n

private def positiveRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * positiveRows (n + 1) - positiveRows n

example : True := by
  fail_if_success
    have : ∀ n, (evenRows n).Splits := by rr_row_splits (via := reflected)
  fail_if_success
    have : ∀ n, (fibonacciRows n).Splits := by rr_row_splits (via := reflected)
  fail_if_success
    have : ∀ n, (positiveRows n).Splits := by rr_row_splits (via := reflected)
  trivial
