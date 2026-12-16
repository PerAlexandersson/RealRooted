module

import RealRooted.Applications.OEIS.A091156
import RealRooted.Applications.OEIS.FussNarayana
import RealRooted.Tactic.Row.Frontend

set_option linter.privateModule false

/-!
# Regression examples for Catalan--binomial and Fuss--Narayana rows

These examples retain the generated downstream recurrences and verify that the row-model
registry transfers the splitting theorems, for recurrences of order three and one.
-/

open Polynomial
open RealRooted

noncomputable section

/-- A091156: Dyck paths by long ascents. -/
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

/-- A108767: Fuss--Narayana numbers with parameter two. -/
private def a108767Rows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => a108767Rows n
      + C ((40 + 62 * (n : ℝ) + 22 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * a108767Rows n
      + C (((n : ℝ) + (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2 * a108767Rows n
      + C ((14 + 8 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * (a108767Rows n).derivative
      - C ((13 + 7 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2
      * (a108767Rows n).derivative
      - C ((1 + (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 3
      * (a108767Rows n).derivative

example (n : ℕ) : (a108767Rows n).Splits := by
  rr_row_splits

/-- A120986: the reversed Fuss--Narayana rows. -/
private def a120986Rows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C ((40 + 49 * (n : ℝ) + 15 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2))
      * a120986Rows n
      + C ((20 + 32 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * a120986Rows n
      + C ((1 + (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * (a120986Rows n).derivative
      + C ((13 + 7 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * (a120986Rows n).derivative
      - C ((14 + 8 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2
      * (a120986Rows n).derivative

example (n : ℕ) : (a120986Rows n).Splits := by
  rr_row_splits

/-- A243662: the reversed Fuss--Narayana rows evaluated at `X + 1`. -/
private def a243662Rows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C ((60 + 81 * (n : ℝ) + 27 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2))
      * a243662Rows n
      + C ((20 + 32 * (n : ℝ) + 12 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * a243662Rows n
      - C ((15 + 9 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * (a243662Rows n).derivative
      - C ((14 + 8 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2
      * (a243662Rows n).derivative

example (n : ℕ) : (a243662Rows n).Splits := by
  rr_row_splits

/-- A243660: the Fuss--Narayana rows evaluated at `X + 1`. -/
private def a243660Rows : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C ((60 + 81 * (n : ℝ) + 27 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2))
      * a243660Rows n
      + C ((40 + 64 * (n : ℝ) + 24 * (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * a243660Rows n
      + C (((n : ℝ) + (n : ℝ) ^ 2) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2 * a243660Rows n
      - C ((15 + 9 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X
      * (a243660Rows n).derivative
      - C ((16 + 10 * (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 2
      * (a243660Rows n).derivative
      - C ((1 + (n : ℝ)) / (20 + 18 * (n : ℝ) + 4 * (n : ℝ) ^ 2)) * X ^ 3
      * (a243660Rows n).derivative

example (n : ℕ) : (a243660Rows n).Splits := by
  rr_row_splits
