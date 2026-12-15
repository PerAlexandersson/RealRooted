module

import RealRooted.Applications.OEIS.A091156
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression examples for Catalan--binomial rows

These examples retain the generated downstream recurrences and verify that the row-model
registry transfers the splitting theorems.

* A091156: Dyck paths by long ascents.
-/

open Polynomial
open RealRooted

noncomputable section

private def a091156Rows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1 + X
  | n + 3 => (C ((14 + 5 * (n : ℝ)) / (4 + (n : ℝ))) - X) * a091156Rows (n + 2)
      - C ((14 + 8 * (n : ℝ)) / (4 + (n : ℝ))) * a091156Rows (n + 1)
      + C ((14 + 8 * (n : ℝ)) / (4 + (n : ℝ))) * X * a091156Rows (n + 1)
      + C ((4 + 4 * (n : ℝ)) / (4 + (n : ℝ))) * a091156Rows n
      - C ((8 + 8 * (n : ℝ)) / (4 + (n : ℝ))) * X * a091156Rows n
      + C ((4 + 4 * (n : ℝ)) / (4 + (n : ℝ))) * X ^ 2 * a091156Rows n

example (n : ℕ) : (a091156Rows n).Splits := by
  rr_row_splits
