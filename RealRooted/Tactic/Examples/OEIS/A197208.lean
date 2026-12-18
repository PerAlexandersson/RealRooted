module

import RealRooted.Applications.OEIS.A197208
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A197208

This example retains the generated recurrence and verifies that the row-model registry transfers
the splitting theorem.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A197208: products of three binomial coefficients on a hexagon. -/
private def a197208Rows : ℕ → ℝ[X]
  | 0 => 3
  | 1 => 12 + 12 * X
  | n + 2 => C ((26 + 5 * (n : ℝ) - (n : ℝ) ^ 2) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2))
      * a197208Rows (n + 1) + C ((28 + 8 * (n : ℝ)) / (6 + (n : ℝ))) * X * a197208Rows (n + 1)
      + C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * X
      * (a197208Rows (n + 1)).derivative
      - C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * X ^ 2
      * (a197208Rows (n + 1)).derivative + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * a197208Rows n
      + C ((16 + 4 * (n : ℝ)) / (6 + (n : ℝ))) * X * a197208Rows n
      + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * X ^ 2 * a197208Rows n

example (n : ℕ) : (a197208Rows n).Splits := by
  rr_row_splits
