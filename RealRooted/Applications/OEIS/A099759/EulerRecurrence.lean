module

public import RealRooted.Applications.OEIS.A099759.EulerRows
import RealRooted.Recurrence.Uniqueness

/-!
# The defining three-step recurrence of A099759

Eliminating the endpoint forcing from three consecutive Euler updates recovers
the exact recurrence used by the downstream proofs repository. Uniqueness
therefore identifies its rows without any bespoke differential identities.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- The first-order rows satisfy the original homogeneous three-step recurrence. -/
theorem row_three_step (n : ℕ) :
    row (n + 3) =
      (C 2 * X + C (-2) * X ^ 2) * (row (n + 2)).derivative +
      (C (-2) * X + C 2 * X ^ 3) * (row (n + 1)).derivative +
      (C 2 * X ^ 2 + C (-2) * X ^ 3) * (row n).derivative +
      (C 1 + C (5 + 2 * (n : ℝ)) * X) * row (n + 2) +
      (C (-3 + -2 * (n : ℝ)) * X + C (-2 + -2 * (n : ℝ)) * X ^ 2) *
        row (n + 1) + C (2 * (n : ℝ)) * X ^ 2 * row n := by
  have h0 : row (n + 1) = 1 + X ^ (n + 1) + C (2 * (n : ℝ)) * X * row n +
      C 2 * X * (1 - X) * (row n).derivative := rfl
  have h1 : row (n + 2) = 1 + X ^ (n + 2) + C (2 * ((n + 1 : ℕ) : ℝ)) * X *
      row (n + 1) + C 2 * X * (1 - X) * (row (n + 1)).derivative := rfl
  have h2 : row (n + 3) = 1 + X ^ (n + 3) + C (2 * ((n + 2 : ℕ) : ℝ)) * X *
      row (n + 2) + C 2 * X * (1 - X) * (row (n + 2)).derivative := rfl
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_mul,
    map_neg, map_ofNat, map_one, pow_succ] at h0 h1 h2 ⊢
  linear_combination h2 - (1 + X) * h1 + X * h0

/-- Any sequence with the downstream initial rows and recurrence equals the Euler rows. -/
theorem eq_row_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X) (h2 : P 2 = 1 + 4 * X + X ^ 2)
    (hrec : ∀ n : ℕ, P (n + 3) =
      (C 2 * X + C (-2) * X ^ 2) * (P (n + 2)).derivative +
      (C (-2) * X + C 2 * X ^ 3) * (P (n + 1)).derivative +
      (C 2 * X ^ 2 + C (-2) * X ^ 3) * (P n).derivative +
      (C 1 + C (5 + 2 * (n : ℝ)) * X) * P (n + 2) +
      (C (-3 + -2 * (n : ℝ)) * X + C (-2 + -2 * (n : ℝ)) * X ^ 2) *
        P (n + 1) + C (2 * (n : ℝ)) * X ^ 2 * P n) (n : ℕ) : P n = row n := by
  apply sequence_eq_of_same_lag_three_recurrence (P := P) (Q := row)
    (fun n p q r => (C 2 * X + C (-2) * X ^ 2) * p.derivative +
      (C (-2) * X + C 2 * X ^ 3) * q.derivative +
      (C 2 * X ^ 2 + C (-2) * X ^ 3) * r.derivative +
      (C 1 + C (5 + 2 * (n : ℝ)) * X) * p +
      (C (-3 + -2 * (n : ℝ)) * X + C (-2 + -2 * (n : ℝ)) * X ^ 2) * q +
      C (2 * (n : ℝ)) * X ^ 2 * r)
    (by simpa only [row] using h0) ?_ ?_ hrec row_three_step n
  · simpa [row] using h1
  · convert h2 using 1
    norm_num [row, map_ofNat]
    ring

end RealRooted.Applications.OEIS.A099759
