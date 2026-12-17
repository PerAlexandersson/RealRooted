module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `structural` row route

Rows built from other rows: index shifts, scalars, negations, products, powers, finite products,
derivatives, reversals, compositions with a linear polynomial and case distinctions on the index.
Then rows from the OEIS, and rows that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- Hermite-like rows `P (n + 2) = X * P (n + 1) - (n + 2) * P n`. -/
private def hermiteRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C 1
  | n + 2 => X * hermiteRows (n + 1) - C ((n : ℝ) + 2) * hermiteRows n

/-- Favard rows `P (n + 2) = (3 X - 1) * P (n + 1) - P n`. -/
private def favardRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C 2
  | n + 2 => (C 3 * X - C 1) * favardRows (n + 1) - favardRows n

private def matchRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X - C 3) * (X + C 5) ^ n

example (n : ℕ) : (matchRows n).Splits := by
  rr_row_splits

private def scaledShift (n : ℕ) : ℝ[X] := C 7 * hermiteRows (n + 3)

example (n : ℕ) : (scaledShift n).Splits := by
  rr_row_splits

private def derivativeShift (n : ℕ) : ℝ[X] := (favardRows (n + 1)).derivative

example (n : ℕ) : (derivativeShift n).Splits := by
  rr_row_splits

example (n : ℕ) : ((favardRows n).comp (C 2 * X + C 1)).Splits := by
  rr_row_splits

example (n : ℕ) : (-(X ^ n * hermiteRows n).reverse).Splits := by
  rr_row_splits

private def parityRows (n : ℕ) : ℝ[X] :=
  if Even n then X ^ (n / 2) * hermiteRows (n / 2) else C 2 * X * favardRows (n / 2 + 1)

example (n : ℕ) : (parityRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (∏ j ∈ Finset.range n, (X + C ((j : ℝ) + 4)) ^ 2).Splits := by
  rr_row_splits

/-! Rows from the OEIS. -/

-- A112467: A recursive family behind a nonrecursive alias.
private def a112467 : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X - C 1) * (X + C 1) ^ n

example (n : ℕ) : (a112467 n).Splits := by
  rr_row_splits

-- A122765: The derivative of a shifted row.
private def a122765Core : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C 1
  | n + 2 => X * a122765Core (n + 1) - a122765Core n

example (n : ℕ) : ((a122765Core (n + 1)).derivative).Splits := by
  rr_row_splits

-- A136523: A wrapper around a recursive core.
private def a136523Core : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C 2 * X - C 1
  | n + 2 => C 2 * X * a136523Core (n + 1) - a136523Core n

private def a136523 : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X - C (-1)) * a136523Core n

example (n : ℕ) : (a136523 n).Splits := by
  rr_row_splits

-- A199577: An index shift of a recursive family.
private def a199577Full : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - 3
  | n + 2 =>
      (X - C ((2 * n + 5 : ℕ) : ℝ)) * a199577Full (n + 1) -
        C (((n + 2 : ℕ) : ℝ) ^ 2) * a199577Full n

private def a199577 (n : ℕ) : ℝ[X] := a199577Full (n + 2)

example (n : ℕ) : (a199577 n).Splits := by
  rr_row_splits

-- A269951: A wrapper around a recursive core.
private def a269951Core : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C 2
  | n + 2 =>
      (X + C ((n + 3 : ℕ) : ℝ)) * a269951Core (n + 1) - C ((n + 1 : ℕ) : ℝ) * a269951Core n

private def a269951 : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * a269951Core n

example (n : ℕ) : (a269951 n).Splits := by
  rr_row_splits (via := structural)

/-! Rows that must be rejected: a factor without real roots, a composition with a quadratic,
and a wrapper of rows without real roots. -/

private def badMatchRows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (X ^ 2 + C 1) * X ^ n

/-- Fibonacci-like rows, whose roots are not real. -/
private def fibonacciRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * fibonacciRows (n + 1) + fibonacciRows n

private def scaledFibonacci (n : ℕ) : ℝ[X] := C 2 * fibonacciRows (n + 1)

example : True := by
  fail_if_success
    have : ∀ n, (badMatchRows n).Splits := by rr_row_splits
  fail_if_success
    have : ∀ n, ((hermiteRows n).comp (X ^ 2 + C 1)).Splits := by rr_row_splits
  fail_if_success
    have : ∀ n, (scaledFibonacci n).Splits := by rr_row_splits (via := structural)
  trivial
