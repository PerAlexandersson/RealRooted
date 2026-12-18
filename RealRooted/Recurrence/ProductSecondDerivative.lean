module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Tactic
import RealRooted.Derivative

/-!
# Second derivatives of products of linear factors

The second derivatives of successive products of linear factors with a fixed slope satisfy an
order-three recurrence, so every sequence with that recurrence and these initial rows splits.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowProductSecondDerivative.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.ProductSecondDerivative

/-- Linear factors with a fixed slope and arbitrary rank-dependent intercepts. -/
def factor (c : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ[X] := C c * X + C (b n)

/-- A split seed multiplied successively by linear factors. -/
def productRows (c : ℝ) (b : ℕ → ℝ) (q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => q
  | n + 1 => factor c b n * productRows c b q n

/-- Second derivatives of the product rows. -/
def secondDerivativeRows (c : ℝ) (b : ℕ → ℝ) (q : ℝ[X]) (n : ℕ) : ℝ[X] :=
  (productRows c b q n).derivative.derivative

/-- No sign or monotonicity restriction on the factors is needed for splitting. -/
theorem productRows_splits (c : ℝ) (b : ℕ → ℝ) {q : ℝ[X]} (hq : q.Splits) :
    ∀ n, (productRows c b q n).Splits := by
  intro n
  induction n with
  | zero => exact hq
  | succ n ih =>
      change (factor c b n * productRows c b q n).Splits
      refine Splits.mul ?_ ih
      apply Splits.of_natDegree_le_one
      unfold factor
      compute_degree!

/-- The second derivatives of the product rows split. -/
theorem secondDerivativeRows_splits (c : ℝ) (b : ℕ → ℝ) {q : ℝ[X]}
    (hq : q.Splits) (n : ℕ) : (secondDerivativeRows c b q n).Splits :=
  (productRows_splits c b hq n).derivative.derivative

/-- Elimination of the first derivative and the undifferentiated source gives three lags. -/
theorem secondDerivativeRows_recurrence (c : ℝ) (b : ℕ → ℝ) (q : ℝ[X]) (n : ℕ) :
    secondDerivativeRows c b q (n + 3) =
      (factor c b n + factor c b (n + 1) + factor c b (n + 2)) *
        secondDerivativeRows c b q (n + 2) -
      ((factor c b n + factor c b (n + 1)) * factor c b (n + 1) +
        factor c b n ^ 2) * secondDerivativeRows c b q (n + 1) +
      factor c b n ^ 3 * secondDerivativeRows c b q n := by
  simp only [secondDerivativeRows, productRows, factor, derivative_add, derivative_mul,
    derivative_C, derivative_X, zero_mul, zero_add, add_zero, mul_one]
  ring

/-- A complete recurrence identity and all three seeds identify a second-derivative image. -/
theorem splits_of_second_derivative_product_recurrence {P : ℕ → ℝ[X]}
    (c : ℝ) (b : ℕ → ℝ) (q : ℝ[X]) (hq : q.Splits)
    (hzero : P 0 = q.derivative.derivative)
    (hone : P 1 = (factor c b 0 * q).derivative.derivative)
    (htwo : P 2 = (factor c b 1 * (factor c b 0 * q)).derivative.derivative)
    (hrec : ∀ n, P (n + 3) =
      (factor c b n + factor c b (n + 1) + factor c b (n + 2)) * P (n + 2) -
      ((factor c b n + factor c b (n + 1)) * factor c b (n + 1) +
        factor c b n ^ 2) * P (n + 1) + factor c b n ^ 3 * P n) :
    ∀ n, (P n).Splits := by
  have hlink : ∀ n, P n = secondDerivativeRows c b q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | n
        · simpa only [secondDerivativeRows, productRows] using hzero
        rcases n with _ | n
        · simpa only [secondDerivativeRows, productRows] using hone
        rcases n with _ | n
        · simpa only [secondDerivativeRows, productRows] using htwo
        change P (n + 3) = secondDerivativeRows c b q (n + 3)
        rw [hrec, secondDerivativeRows_recurrence,
          ih (n + 2) (by lia), ih (n + 1) (by lia), ih n (by lia)]
  intro n
  rw [hlink]
  exact secondDerivativeRows_splits c b hq n

end RealRooted.ProductSecondDerivative
