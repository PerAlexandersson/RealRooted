module

import RealRooted.Applications.OEIS.A145903
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A145903

This example retains the generated recurrence with four lags and verifies that the row-model
registry transfers the splitting theorem.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A145903: `h`-vectors of the type D associahedra. -/
private def a145903Rows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | 2 => 1 + 2 * X + X ^ 2
  | 3 => 1 + 6 * X + 6 * X ^ 2 + X ^ 3
  | n + 4 => C ((2 + 17 * (n : ℝ) + 5 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2))
      * a145903Rows (n + 3)
      + C ((2 + 17 * (n : ℝ) + 5 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X
      * a145903Rows (n + 3)
      + C ((2 + (n : ℝ) - (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * a145903Rows (n + 2)
      + C ((32 + 44 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X
      * a145903Rows (n + 2)
      + C ((2 + (n : ℝ) - (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2
      * a145903Rows (n + 2)
      - C ((5 * (n : ℝ) + (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * a145903Rows (n + 1)
      + C ((3 * (n : ℝ) - 3 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X
      * a145903Rows (n + 1)
      + C ((3 * (n : ℝ) - 3 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2
      * a145903Rows (n + 1)
      - C ((5 * (n : ℝ) + (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 3
      * a145903Rows (n + 1)
      - C ((2 - 2 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X * a145903Rows n
      + C ((4 - 4 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 2 * a145903Rows n
      - C ((2 - 2 * (n : ℝ) ^ 2) / (4 + 13 * (n : ℝ) + 3 * (n : ℝ) ^ 2)) * X ^ 3 * a145903Rows n

example (n : ℕ) : (a145903Rows n).Splits := by
  rr_row_splits
