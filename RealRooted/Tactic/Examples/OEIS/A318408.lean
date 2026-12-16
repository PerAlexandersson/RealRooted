module

import RealRooted.Applications.OEIS.A318408
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A318408

This example retains the generated downstream recurrence and verifies that the row-model
registry transfers the splitting theorem, for a lag-two recurrence with second derivatives
and two zero rows at the start.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A318408: permutations with lexicographic index `1` or `5` modulo `6`, by descents. -/
private def a318408Rows : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => (1 + C (1 + (n : ℝ)) * X) * a318408Rows (n + 2)
      + (3 * X - X ^ 2) * (a318408Rows (n + 2)).derivative
      + C (4 - 4 * (n : ℝ)) * X * a318408Rows (n + 1)
      - (4 * X - C (8 - 2 * (n : ℝ)) * X ^ 2) * (a318408Rows (n + 1)).derivative
      - (2 * X ^ 2 - 2 * X ^ 3) * ((a318408Rows (n + 1)).derivative).derivative

example (n : ℕ) : (a318408Rows n).Splits := by
  rr_row_splits
