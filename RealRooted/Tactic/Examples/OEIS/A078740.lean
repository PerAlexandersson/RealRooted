module

import RealRooted.Applications.OEIS.A078740
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression example for A078740

This example retains the generated recurrence and verifies that the row-model registry transfers
the splitting theorem.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A078740: generalized Stirling numbers of type `(3,2)`. -/
private def a078740Rows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (C (6 + 5 * (n : ℝ) + (n : ℝ) ^ 2) + C (6 + 2 * (n : ℝ)) * X + X ^ 2) * a078740Rows n
      + (C (6 + 2 * (n : ℝ)) * X + 2 * X ^ 2) * (a078740Rows n).derivative
      + X ^ 2 * ((a078740Rows n).derivative).derivative

example (n : ℕ) : (a078740Rows n).Splits := by
  rr_row_splits
