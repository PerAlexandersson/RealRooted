module

public import RealRooted.DerivativeRecurrence.GeneralizedStirling
import Mathlib.Tactic
import RealRooted.Recurrence.RowModel
import RealRooted.Recurrence.Uniqueness

/-!
# Generalized Stirling numbers of type (3,2) (OEIS A078740)

The rows are the generalized Stirling rows with `r = 3` and `s = 2`, divided by `X ^ 2`.  Each
recurrence step is a product of the two Stirling steps with parameters `n + 2` and `n + 3`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A078740

/-- The recurrence operator of A078740. -/
@[expose] def nextRow (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (C (6 + 5 * (n : ℝ) + (n : ℝ) ^ 2) + C (6 + 2 * (n : ℝ)) * X + X ^ 2) * p
    + (C (6 + 2 * (n : ℝ)) * X + 2 * X ^ 2) * p.derivative
    + X ^ 2 * p.derivative.derivative

private lemma generalizedStirlingPolynomial_step (n : ℕ) :
    generalizedStirlingPolynomial 1 2 (n + 1) =
      nextRow n (generalizedStirlingPolynomial 1 2 n) := by
  have h : ((List.range 2).map fun j : ℕ => ((1 : ℕ) : ℝ) * (n + 1) + (j + 1)) =
      [(n : ℝ) + 2, (n : ℝ) + 3] := by
    norm_num [List.range_succ]
    constructor <;> ring
  rw [generalizedStirlingPolynomial, h, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    stirlingStep_stirlingStep, nextRow]
  congr 5 <;> ring_nf

/-- A sequence with the initial row and recurrence of A078740 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hrec : ∀ n : ℕ, P (n + 1) = nextRow n (P n)) (n : ℕ) : (P n).Splits := by
  rw [sequence_eq_of_same_lag_one_recurrence (Q := generalizedStirlingPolynomial 1 2) nextRow
    hzero hrec generalizedStirlingPolynomial_step n]
  exact generalizedStirlingPolynomial_splits 1 2 n

end RealRooted.Applications.OEIS.A078740
