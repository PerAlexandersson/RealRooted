module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `derivativeLag` and `eulerDerivativeLag` row routes

Recurrences of order two with a derivative of the earlier row, followed by recurrences that the
routes must reject.
-/

open Polynomial RealRooted

noncomputable section

/-- The derivative-lag family with parameters `β` and `a`; A307419 is `β = 1`, `a = 0`. -/
private def derivativeLagRows (β a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C a
  | n + 2 => C β * X * (derivativeLagRows β a (n + 1)).derivative
      - C (((n : ℝ) + 1) * β) * X * (derivativeLagRows β a n).derivative
      + (C (a + 2 + 2 * n) + X) * derivativeLagRows β a (n + 1)
      - C (((n : ℝ) + 1) * (a + n)) * derivativeLagRows β a n

/-- The triangle A298668. -/
private def eulerLagRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * (eulerLagRows (n + 1)).derivative + X ^ 2 * (eulerLagRows n).derivative

/-- Seeds with the common factor `(X + 2) * (2 * X + 1)`. -/
private def commonFactorRows (w u v : ℝ) : ℕ → ℝ[X]
  | 0 => C w * (2 + 5 * X + 2 * X ^ 2)
  | 1 => (C v * X + C u) * (2 + 5 * X + 2 * X ^ 2)
  | n + 2 => X * (commonFactorRows w u v (n + 1)).derivative
      + X ^ 2 * (commonFactorRows w u v n).derivative

example (n : ℕ) : (derivativeLagRows 1 0 n).Splits := by
  rr_row_splits

example (n : ℕ) : (derivativeLagRows (5 / 2) (3 / 4) n).Splits := by
  rr_row_splits (via := derivativeLag)

example (n : ℕ) : (eulerLagRows n).Splits := by
  rr_row_splits

example (n : ℕ) : (commonFactorRows (2 / 3) 3 (1 / 2) n).Splits := by
  rr_row_splits (via := eulerDerivativeLag)

/-! Negative parameters, and later rows that break the recurrences. -/

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * (lateRows (n + 1)).derivative
      + C (if n = 20 then 2 else 1) * X ^ 2 * (lateRows n).derivative

example : True := by
  fail_if_success
    have : ∀ n, (derivativeLagRows (-1) 1 n).Splits := by
      rr_row_splits (via := derivativeLag)
  fail_if_success
    have : ∀ n, (derivativeLagRows 1 (-1 / 2) n).Splits := by
      rr_row_splits (via := derivativeLag)
  fail_if_success
    have : ∀ n, (commonFactorRows 1 (-1) 1 n).Splits := by
      rr_row_splits (via := eulerDerivativeLag)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := eulerDerivativeLag)
  trivial
