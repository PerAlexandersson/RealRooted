module

public import RealRooted.PFPolynomial
import RealRooted.Transforms.PoissonTransport
import RealRooted.Transforms.StirlingRootRegions
import RealRooted.Tactic.Row.Frontend

/-!
# Poisson replay throughout the sharp grouped-cubic region

The rows below are defined by an expanded third-order differential
recurrence with an arbitrary PF seed. At each row, the parameters may be
chosen anywhere in `w ≥ 0`, `b ≥ -1/2`, `w ≤ 3b + 9/4`, including all
boundaries. The existing sharp Touchard criterion proves PF of the factor;
finite coefficient identities then construct the Poisson certificate used
by the row tactic.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace RealRooted.Tactic.Examples.PoissonCubic

private def factor (b w : ℝ) : ℝ[X] :=
  X ^ 3 + C (3 * b + 7 / 2) * X ^ 2 +
    C (3 * b ^ 2 + 4 * b + w + 3 / 2) * X + C ((b + 1 / 2) * (b ^ 2 + w))

private theorem factor_eq_basisTransform (b w : ℝ) :
    factor b w =
      basisTransform touchard ((X + C (b + 1 / 2)) * ((X + C b) ^ 2 + C w)) := by
  rw [basisTransform_touchard_linear_mul_quadratic]
  apply Polynomial.funext
  intro x
  simp only [factor, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

private theorem factor_isPFPolynomial {b w : ℝ} (hb : -(1 / 2 : ℝ) ≤ b)
    (hw : 0 ≤ w) (hupper : w ≤ 3 * b + 9 / 4) : IsPFPolynomial (factor b w) := by
  rw [factor_eq_basisTransform]
  exact (isPFPolynomial_touchard_half_shifted_cubic_iff_of_nonneg hw).mpr ⟨hb, hupper⟩

private def coefficients (b w : ℝ) : ℕ → ℝ[X]
  | 0 => factor b w
  | 1 => C 3 * X ^ 3 + C (6 * b + 7) * X ^ 2 +
      C (3 * b ^ 2 + 4 * b + w + 3 / 2) * X
  | 2 => C 3 * X ^ 3 + C (3 * b + 7 / 2) * X ^ 2
  | 3 => X ^ 3
  | _ + 4 => 0

private theorem coefficient_identity (b w : ℝ) (j : ℕ) (hj : j ≤ 3) :
    C (j.factorial : ℝ) * coefficients b w j =
      C ((1 : ℝ) ^ j) * X ^ j * (derivative^[j]) (factor b w) := by
  interval_cases j <;> apply Polynomial.funext <;> intro x <;>
    norm_num [coefficients, factor, Function.iterate_succ_apply, derivative_add,
      derivative_mul, derivative_C, derivative_X, derivative_pow, Nat.factorial,
      eval_add, eval_mul, eval_pow, eval_C, eval_X] <;> ring

private theorem factor_natDegree_le (b w : ℝ) : (factor b w).natDegree ≤ 3 := by
  dsimp [factor]
  compute_degree

/-- Independently defined expanded third-order rows, with variable grouped
cubic parameters and an arbitrary seed. -/
def rows (b w : ℕ → ℝ) (seed : ℝ[X]) : ℕ → ℝ[X]
  | 0 => seed
  | n + 1 =>
      (X ^ 3 + C (3 * b n + 7 / 2) * X ^ 2 +
        C (3 * (b n) ^ 2 + 4 * b n + w n + 3 / 2) * X +
          C ((b n + 1 / 2) * ((b n) ^ 2 + w n))) * rows b w seed n +
      (C 3 * X ^ 3 + C (6 * b n + 7) * X ^ 2 +
        C (3 * (b n) ^ 2 + 4 * b n + w n + 3 / 2) * X) *
          (rows b w seed n).derivative +
      (C 3 * X ^ 3 + C (3 * b n + 7 / 2) * X ^ 2) *
        (rows b w seed n).derivative.derivative +
      X ^ 3 * (rows b w seed n).derivative.derivative.derivative

private def certificate (b w : ℕ → ℝ) (seed : ℝ[X])
    (hb : ∀ n, -(1 / 2 : ℝ) ≤ b n) (hw : ∀ n, 0 ≤ w n)
    (hupper : ∀ n, w n ≤ 3 * b n + 9 / 4) (hseed : IsPFPolynomial seed) :
    Poisson.RecurrenceCertificate (rows b w seed) where
  start := 0
  parameter := fun _ => 1
  factor := fun n => factor (b n) (w n)
  nonneg_parameter := fun _ => zero_le_one
  factor_isPFPolynomial := fun n => factor_isPFPolynomial (hb n) (hw n) (hupper n)
  seeds_isPFPolynomial := by
    intro i hi
    have hi0 : i = 0 := by lia
    subst i
    exact hseed
  recurrence := by
    intro n
    simp only [Nat.zero_add]
    rw [rows]
    simpa [coefficients, factor, Finset.sum_range_succ, Function.iterate_succ_apply] using
      Poisson.sum_mul_iterate_derivative_eq_starC
        (coefficient_identity (b n) (w n)) (factor_natDegree_le (b n) (w n))
        (rows b w seed n)

/-- Every row is PF for independently varying parameters throughout the
sharp grouped-cubic region, starting from any PF seed. -/
theorem isPFPolynomial_rows (b w : ℕ → ℝ) (seed : ℝ[X])
    (hb : ∀ n, -(1 / 2 : ℝ) ≤ b n) (hw : ∀ n, 0 ≤ w n)
    (hupper : ∀ n, w n ≤ 3 * b n + 9 / 4) (hseed : IsPFPolynomial seed)
    (n : ℕ) : IsPFPolynomial (rows b w seed n) :=
  (certificate b w seed hb hw hupper hseed).isPFPolynomial n

/-- The row tactic consumes an applied certificate for the full grouped
cubic region, including repeated-root boundaries and zero seeds. -/
theorem splits_rows (b w : ℕ → ℝ) (seed : ℝ[X])
    (hb : ∀ n, -(1 / 2 : ℝ) ≤ b n) (hw : ∀ n, 0 ≤ w n)
    (hupper : ∀ n, w n ≤ 3 * b n + 9 / 4) (hseed : IsPFPolynomial seed)
    (n : ℕ) : (rows b w seed n).Splits := by
  rr_row_splits (certificate := certificate b w seed hb hw hupper hseed)

end RealRooted.Tactic.Examples.PoissonCubic
