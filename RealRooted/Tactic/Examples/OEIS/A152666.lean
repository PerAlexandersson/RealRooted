module

import RealRooted.Applications.OEIS.A152666
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A152666

This example retains the generated recurrence and verifies that the row-model registry transfers
the splitting theorem.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A152666: permutations by the number of runs of odd entries. -/
private def a152666Rows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (1 / 2) * a152666Rows (n + 1)
      + C (1 / 4 * (n : ℝ) + 1 / 4 * (n : ℝ) ^ 2) * a152666Rows n
      + C (3 / 2 + 9 / 4 * (n : ℝ) + 3 / 4 * (n : ℝ) ^ 2) * X * a152666Rows n
      + (C (3 / 2 + (n : ℝ)) * X - C (3 / 2 + (n : ℝ)) * X ^ 2) * (a152666Rows n).derivative

example (n : ℕ) : (a152666Rows n).Splits := by
  rr_row_splits
