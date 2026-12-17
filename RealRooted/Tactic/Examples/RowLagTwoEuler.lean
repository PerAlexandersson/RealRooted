module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `lagTwoEuler` row route

Positive lag-two Euler recurrences with constant and with index-dependent coefficients, followed
by recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The triangles A157147, A157149, A157150 and A157151 for `m = 1, 3, 4, 5`. -/
private def generalizedEulerianLag (m : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => (1 + C (m * (n + 1) + 1) * X) * generalizedEulerianLag m (n + 1)
      + C m * X * (1 - X) * (generalizedEulerianLag m (n + 1)).derivative
      + C m * X * (C ((n : ℝ) + 1) * generalizedEulerianLag m n
        + C ((n : ℝ) - 1) * (X * (generalizedEulerianLag m n).derivative)
        - X ^ 2 * (generalizedEulerianLag m n).derivative.derivative)

/-- Coefficients that depend on the index, with seeds other than `1` and `1 + X`. -/
private def varyingRows (s : ℝ) : ℕ → ℝ[X]
  | 0 => C (2 / 3)
  | 1 => 5 + C (7 / 2) * X
  | n + 2 => (C ((n : ℝ) + 2) + C ((n : ℝ) + 2 + (2 * n + 3) * (n + 1)) * X) * varyingRows s (n + 1)
      + C (2 * (n : ℝ) + 3) * X * (1 - X) * (varyingRows s (n + 1)).derivative
      + C (s * n ^ 2) * X * (C ((n : ℝ) + 1) * varyingRows s n
        + C ((n : ℝ) - 1) * (X * (varyingRows s n).derivative)
        - X ^ 2 * (varyingRows s n).derivative.derivative)

example (n : ℕ) : (generalizedEulerianLag 1 n).Splits := by
  rr_row_splits

example (n : ℕ) : (generalizedEulerianLag 3 n).Splits := by
  rr_row_splits

example (n : ℕ) : (generalizedEulerianLag 4 n).Splits := by
  rr_row_splits

example (n : ℕ) : (generalizedEulerianLag 5 n).Splits := by
  rr_row_splits

example (n : ℕ) : (varyingRows (1 / 4) (2 * n + 1)).Splits := by
  rr_row_splits (via := lagTwoEuler)

/-! A negative lag coefficient, and a later row that breaks the recurrence. -/

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => (1 + C ((n : ℝ) + 2) * X) * lateRows (n + 1)
      + X * (1 - X) * (lateRows (n + 1)).derivative
      + C (if n = 20 then 1 else 0) * X * lateRows n
      - X ^ 3 * (lateRows n).derivative.derivative
      + X * (C ((n : ℝ) + 1) * lateRows n + C ((n : ℝ) - 1) * (X * (lateRows n).derivative))

example : True := by
  fail_if_success
    have : ∀ n, (varyingRows (-1) n).Splits := by rr_row_splits (via := lagTwoEuler)
  fail_if_success
    have : ∀ n, (generalizedEulerianLag (1 / 2) n).Splits := by
      rr_row_splits (via := lagTwoEuler)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := lagTwoEuler)
  trivial
