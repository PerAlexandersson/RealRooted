module

public import RealRooted.Applications.OEIS.A272471.Recurrence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Roots
import RealRooted.Applications.OEIS.A272471.NumeratorRoots
import RealRooted.Recurrence.Uniqueness
import Mathlib.Tactic

/-!
# Every A272471 row has distinct negative roots

We apply the uniform contraction theorem from the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
The first native row is included. The root count is the case `g = 1` of
`A272471.Numerator.polynomial_roots`, where the finite sign-grid theorem gives both
simplicity and the root interval, without a separate coefficient-positivity proof.
-/

public section

namespace RealRooted.Applications.OEIS

open Polynomial

/-- Every A272471 row has exactly `n / 2 + 1` distinct, strictly negative roots. -/
theorem a272471Polynomial_roots (n : ℕ) :
    (a272471Polynomial n).Splits ∧ (a272471Polynomial n).roots.Nodup ∧
      (a272471Polynomial n).roots.card = n / 2 + 1 ∧
      ∀ x ∈ (a272471Polynomial n).roots, x < 0 := by
  rw [← A272471.Numerator.polynomial_one]
  exact A272471.Numerator.polynomial_roots 1 (by norm_num) le_rfl n

/-- The native A272471 row has degree `n / 2 + 1`. -/
theorem a272471Polynomial_natDegree (n : ℕ) :
    (a272471Polynomial n).natDegree = n / 2 + 1 := by
  rw [(a272471Polynomial_roots n).1.natDegree_eq_card_roots]
  exact (a272471Polynomial_roots n).2.2.1

/-- Every native A272471 row splits over the reals. -/
theorem a272471Polynomial_splits (n : ℕ) : (a272471Polynomial n).Splits :=
  (a272471Polynomial_roots n).1

/-- Downstream recurrence interface: any sequence with the four native seeds
and recurrence of A272471 has real-rooted rows. This matches the generated
`A272471_splits` endpoint without requiring a generating-function identity. -/
theorem splits_of_a272471_recurrence {P : ℕ → ℝ[X]}
    (h0 : P 0 = 1 + X) (h1 : P 1 = 2 + 4 * X)
    (h2 : P 2 = 3 + 9 * X + X ^ 2) (h3 : P 3 = 4 + 18 * X + 7 * X ^ 2)
    (hrec : ∀ n, P (n + 4) = 2 * P (n + 3) + (-1 + X) * P (n + 2) +
      (1 + X) * P (n + 1) - P n) (n : ℕ) : (P n).Splits := by
  have heq : P n = a272471Polynomial n :=
    sequence_eq_of_same_lag_four_recurrence
      (fun _ a b c d ↦ 2 * a + (-1 + X) * b + (1 + X) * c - d)
      h0 h1 h2 h3 hrec (fun _ ↦ rfl) n
  rw [heq]
  exact a272471Polynomial_splits n

end RealRooted.Applications.OEIS
