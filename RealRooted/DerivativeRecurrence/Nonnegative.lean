module

public import RealRooted.DerivativeRecurrence.RowDegree
import RealRooted.Derivative.Algebra

/-!
# Nonnegative coefficients for general linear recurrences

This file supplies the coefficientwise induction used by row tactics for a
finite linear recurrence with arbitrary lags and iterated derivatives.
-/

public section

open Polynomial

namespace RealRooted.LinRec

/-- Every row of a finite linear recurrence has nonnegative coefficients when
the source lags are smaller than its offset, every multiplier has nonnegative
coefficients, and the initial rows have nonnegative coefficients. -/
theorem hasNonnegCoeffs
    {P : ℕ → ℝ[X]} {offset : ℕ} (terms : List (ℕ × ℕ × (ℕ → ℝ[X])))
    (hrec : ∀ n, P (n + offset) = rhs terms P n)
    (hlag : ∀ term ∈ terms, term.1 < offset)
    (hmult : ∀ term ∈ terms, ∀ n, HasNonnegCoeffs (term.2.2 n))
    (hbase : ∀ n, n < offset → HasNonnegCoeffs (P n)) :
    ∀ n, HasNonnegCoeffs (P n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n offset with hn | hn
    · exact hbase n hn
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hrec]
      refine hasNonnegCoeffs_sum _ fun q hq => ?_
      obtain ⟨term, hterm, rfl⟩ := List.mem_map.mp hq
      exact (hmult term hterm m).mul <| .iterate_derivative _ <|
        ih _ (by have := hlag term hterm; lia)

end RealRooted.LinRec
