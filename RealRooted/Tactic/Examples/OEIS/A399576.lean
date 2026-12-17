module

import RealRooted.Applications.OEIS.A399576
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A399576

This example retains the generated recurrence and verifies that the row-model registry transfers
the splitting theorem.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A399576: permutations without ascending runs of length one, by ascending runs. -/
private def a399576Rows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 0
  | n + 2 => C (2 + 2 * (n : ℝ)) * X * a399576Rows (n + 1)
      + (X - 4 * X ^ 2) * (a399576Rows (n + 1)).derivative + C (1 + (n : ℝ)) * X * a399576Rows n

example (n : ℕ) : (a399576Rows n).Splits := by
  rr_row_splits
