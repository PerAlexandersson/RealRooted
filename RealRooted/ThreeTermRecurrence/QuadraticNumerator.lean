module

public import RealRooted.Favard.Recurrence
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Order-two rows with a quadratic numerator

The family in RealRooted issue #2687 has generating function
`(1 + u z + v z²) / (1 - y z + s z²)`. Its homogeneous recurrence starts
at row three; the exceptional first lag retains the quadratic numerator.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The monic rows with numerator `1 + u z + v z²` and denominator `1 - y z + s z²`. -/
def polynomial (s u v : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C u
  | n + 2 => X * polynomial s u v (n + 1) -
      C (if n = 0 then s - v else s) * polynomial s u v n

/-- The constant row. -/
@[simp] theorem polynomial_zero (s u v : ℝ) : polynomial s u v 0 = 1 := rfl

/-- The linear row. -/
@[simp] theorem polynomial_one (s u v : ℝ) : polynomial s u v 1 = X + C u := rfl

/-- The prescribed quadratic row retains both numerator parameters. -/
theorem polynomial_two (s u v : ℝ) :
    polynomial s u v 2 = X ^ 2 + C u * X + C (v - s) := by
  simp only [polynomial, ↓reduceIte, mul_one, C_sub]
  ring

/-- The homogeneous recurrence begins at row three. -/
theorem polynomial_add_three (s u v : ℝ) (n : ℕ) :
    polynomial s u v (n + 3) =
      X * polynomial s u v (n + 2) - C s * polynomial s u v (n + 1) := by
  simp only [polynomial, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

/-- The first lag is `s - v`; all subsequent lags are `s`. -/
theorem satisfiesFavardRecurrence (s u v : ℝ) :
    SatisfiesFavardRecurrence (polynomial s u v)
      (fun n => if n = 0 then -u else 0)
      (fun n => if n = 1 then s - v else s) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp
  · intro n
    cases n with
    | zero => simp [polynomial]
    | succ n => simp [polynomial]

/-- Every row is monic of degree its index, for arbitrary real parameters. -/
theorem isMonicOfDegree (s u v : ℝ) (n : ℕ) :
    (polynomial s u v n).IsMonicOfDegree n :=
  (satisfiesFavardRecurrence s u v).isMonicOfDegree n

/-- The three initial rows and the homogeneous tail determine the family uniquely. -/
theorem eq_polynomial_of_recurrence {P : ℕ → ℝ[X]} (s u v : ℝ)
    (h0 : P 0 = 1) (h1 : P 1 = X + C u)
    (h2 : P 2 = X ^ 2 + C u * X + C (v - s))
    (hrec : ∀ n, P (n + 3) = X * P (n + 2) - C s * P (n + 1)) :
    ∀ n, P n = polynomial s u v n := by
  have htail : ∀ n, P (n + 1) = polynomial s u v (n + 1) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact h1
    | one => exact h2.trans (polynomial_two s u v).symm
    | more n hprev hnext => rw [hrec, polynomial_add_three, hprev, hnext]
  intro n
  cases n with
  | zero => exact h0
  | succ n => exact htail n

/-- The initial interlacing obstruction is exactly `v - s`. -/
@[simp] theorem polynomial_two_eval_neg (s u v : ℝ) :
    (polynomial s u v 2).eval (-u) = v - s := by
  rw [polynomial_two]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  ring

/-- At the boundary, every positive row has the common factor `y + u`. -/
theorem polynomial_boundary (s u : ℝ) (n : ℕ) :
    polynomial s u s (n + 1) = (X + C u) * polynomial s 0 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [polynomial_two]; ring
  | more n hprev hnext =>
    rw [polynomial_add_three, hprev, hnext]
    have hrec : polynomial s 0 0 (n + 2) =
        X * polynomial s 0 0 (n + 1) - C s * polynomial s 0 0 n := by
      cases n with
      | zero => simp [polynomial_two]; ring
      | succ n => exact polynomial_add_three s 0 0 n
    rw [hrec]
    ring

/-- At zero lag, later rows are powers of the variable times the numerator quadratic. -/
theorem polynomial_zero_lag (u v : ℝ) (n : ℕ) :
    polynomial 0 u v (n + 2) = X ^ n * (X ^ 2 + C u * X + C v) := by
  induction n with
  | zero => simp [polynomial_two]
  | succ n ih =>
    rw [polynomial_add_three]
    simp only [C_0, zero_mul, sub_zero, ih, pow_succ]
    ring

end RealRooted.QuadraticNumerator
