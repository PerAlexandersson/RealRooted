module

import RealRooted.Tactic.RowInterlacing

set_option linter.privateModule false

/-!
# Examples for the `gammaChebyshev` row route

Affine copies of gamma transforms of reflected Chebyshev rows, with rational parameters, a zero
scale and an unrelated initial row, followed by recurrences that the route must reject.
-/

open Polynomial RealRooted

noncomputable section

private def nativeRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 3 * X + X ^ 2
  | n + 2 => (1 + 4 * X + X ^ 2) * nativeRows (n + 1) - X ^ 2 * nativeRows n

private def parameterRows (c t a b scale : ℝ) : ℕ → ℝ[X]
  | 0 => C scale
  | 1 => C scale * ((C a * X + C b + 1) ^ 2 + C ((2 + c) * t) * (C a * X + C b))
  | n + 2 => ((C a * X + C b + 1) ^ 2 + C (2 * t) * (C a * X + C b)) *
      parameterRows c t a b scale (n + 1) -
      C (t ^ 2) * (C a * X + C b) ^ 2 * parameterRows c t a b scale n

private def prefixedRows : ℕ → ℝ[X]
  | 0 => X - 7
  | 1 => 1
  | 2 => 1 + 3 * X + X ^ 2
  | n + 3 => (1 + 4 * X + X ^ 2) * prefixedRows (n + 2) - X ^ 2 * prefixedRows (n + 1)

example (n : ℕ) : (nativeRows n).Splits := by
  rr_row_splits (via := gammaChebyshev)

example (n : ℕ) : (parameterRows (5 / 2) 3 (-2) 4 (-3) n).Splits := by
  rr_row_splits (via := gammaChebyshev)

example (n : ℕ) : (parameterRows (-1 / 2) (2 / 3) (3 / 2) (-7 / 3) (5 / 2) n).Splits := by
  rr_row_splits (via := gammaChebyshev)

example (n : ℕ) : (parameterRows (-1) 1 1 0 0 n).Splits := by
  rr_row_splits (via := gammaChebyshev)

example : ∀ n : ℕ, (prefixedRows n).Splits := by
  rr_row_splits (via := gammaChebyshev)

/-! The second seed does not fit, or a later row breaks the recurrence. -/

private def wrongSeedRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 + 3 * X + X ^ 2
  | n + 2 => (1 + 4 * X + X ^ 2) * wrongSeedRows (n + 1) - X ^ 2 * wrongSeedRows n

private def lateRows : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + 3 * X + X ^ 2
  | n + 2 => (1 + 4 * X + X ^ 2) * lateRows (n + 1) - X ^ 2 * lateRows n +
      C (if n = 20 then 1 else 0) * X * lateRows n

example : True := by
  fail_if_success
    have : ∀ n, (wrongSeedRows n).Splits := by rr_row_splits (via := gammaChebyshev)
  fail_if_success
    have : ∀ n, (lateRows n).Splits := by rr_row_splits (via := gammaChebyshev)
  fail_if_success
    have : ∀ n, (parameterRows (-2) 1 1 0 1 n).Splits := by
      rr_row_splits (via := gammaChebyshev)
  trivial
