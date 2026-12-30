/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.FibonacciLaurent
import RealRooted.PowerSeries.FibonacciLaurentRecurrence
import Mathlib.Tactic

/-!
# Real-rootedness of the literal A114690 rows

We specialize the Fibonacci Laurent theorem at horizontal-step weight one.
The weighted recurrence `FibonacciLaurent.row_recurrence` at `w = 1` is the
denominator-cleared literal recurrence, so the four seeds identify every
generated OEIS row. The theorem
`splits_of_recurrence` is intended for the downstream `A114690_splits` proof.
Source: the unpublished, refereed short proof of A114690; see issue #2216.
-/

@[expose] public section

noncomputable section

namespace RealRooted.A114690

open _root_.Polynomial

/-- The weak-ascent Motzkin polynomial in OEIS row `n+1`, with one ascent removed. -/
def polynomial (n : ℕ) : ℝ[X] := FibonacciLaurent.row 1 n

/-- The first literal row. -/
theorem polynomial_zero : polynomial 0 = 1 := by
  simpa [polynomial] using FibonacciLaurent.row_zero 1

/-- The second literal row. -/
theorem polynomial_one : polynomial 1 = 2 := by
  rw [polynomial, FibonacciLaurent.row_one]
  norm_num

/-- The third literal row. -/
theorem polynomial_two : polynomial 2 = 3 + X := by
  rw [polynomial, FibonacciLaurent.row_two]
  norm_num

/-- The fourth literal row. -/
theorem polynomial_three : polynomial 3 = 5 + 4 * X := by
  rw [polynomial, FibonacciLaurent.row_three]
  norm_num

/-- The model satisfies exactly the denominator-cleared generated recurrence. -/
theorem polynomial_recurrence (n : ℕ) :
    C ((n : ℝ) + 7) * polynomial (n + 4) =
      C (2 * (n : ℝ) + 11) * polynomial (n + 3) +
        C ((n : ℝ) + 4) * (1 + 2 * X) * polynomial (n + 2) +
        C (2 * (n : ℝ) + 5) * (X - 1) * polynomial (n + 1) -
        C ((n : ℝ) + 1) * (X - 1) ^ 2 * polynomial n := by
  have h := FibonacciLaurent.row_recurrence 1 n
  simp only [map_one, one_pow, mul_one] at h
  simp only [polynomial]
  linear_combination h

/-- Every sequence with the four literal seeds and recurrence equals the Laurent model. -/
theorem eq_polynomial_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 2) (h2 : P 2 = 3 + X) (h3 : P 3 = 5 + 4 * X)
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 7) * P (n + 4) =
      C (2 * (n : ℝ) + 11) * P (n + 3) +
        C ((n : ℝ) + 4) * (1 + 2 * X) * P (n + 2) +
        C (2 * (n : ℝ) + 5) * (X - 1) * P (n + 1) -
        C ((n : ℝ) + 1) * (X - 1) ^ 2 * P n)
    (n : ℕ) : P n = polynomial n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0.trans polynomial_zero.symm
    | 1 => exact h1.trans polynomial_one.symm
    | 2 => exact h2.trans polynomial_two.symm
    | 3 => exact h3.trans polynomial_three.symm
    | n + 4 =>
      apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : (n : ℝ) + 7 ≠ 0))
      rw [hrec, polynomial_recurrence,
        ih (n + 3) (by lia), ih (n + 2) (by lia), ih (n + 1) (by lia), ih n (by lia)]

/-- Every literal A114690 row is PF. -/
theorem polynomial_isPF (n : ℕ) : IsPFPolynomial (polynomial n) :=
  FibonacciLaurent.row_isPF (by norm_num) n

/-- Every literal A114690 row is nonzero and real-rooted. -/
theorem polynomial_ne_zero_and_splits (n : ℕ) : polynomial n ≠ 0 ∧ (polynomial n).Splits :=
  FibonacciLaurent.row_ne_zero_and_splits (by norm_num) n

/-- Every zero of a literal A114690 row is strictly negative. -/
theorem roots_polynomial_neg (n : ℕ) : ∀ r ∈ (polynomial n).roots, r < 0 :=
  FibonacciLaurent.roots_row_neg (by norm_num) n

/-- A direct endpoint for the denominator-cleared recurrence in the OEIS proofs repository. -/
theorem splits_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 2) (h2 : P 2 = 3 + X) (h3 : P 3 = 5 + 4 * X)
    (hrec : ∀ n : ℕ, C ((n : ℝ) + 7) * P (n + 4) =
      C (2 * (n : ℝ) + 11) * P (n + 3) +
        C ((n : ℝ) + 4) * (1 + 2 * X) * P (n + 2) +
        C (2 * (n : ℝ) + 5) * (X - 1) * P (n + 1) -
        C ((n : ℝ) + 1) * (X - 1) ^ 2 * P n)
    (n : ℕ) : (P n).Splits := by
  rw [eq_polynomial_of_recurrence P h0 h1 h2 h3 hrec]
  exact (polynomial_ne_zero_and_splits n).2

/-- The degree of literal row `n` is `⌊n/2⌋`. -/
theorem natDegree_polynomial (n : ℕ) : (polynomial n).natDegree = n / 2 :=
  FibonacciLaurent.natDegree_row (by norm_num) n

/-- Every literal row has exactly `⌊n/2⌋` negative roots, counted with multiplicity. -/
theorem card_roots_polynomial (n : ℕ) : (polynomial n).roots.card = n / 2 :=
  FibonacciLaurent.card_roots_row (by norm_num) n

end RealRooted.A114690
