module

public import RealRooted.Applications.OEIS.A099759.EulerSeeds
import RealRooted.Applications.OEIS.A099759.EulerRecurrence
import RealRooted.Applications.OEIS.A099759.EulerRestoration
import RealRooted.Applications.OEIS.A099759.EulerLowEndpoints

/-!
# Simple negative roots of every A099759 row

The polynomial-forcing theorem proves the all-rank interior induction. Endpoint
restoration and the referee-corrected small-degree certificates give exactly
`n` distinct negative roots, even when both endpoint coefficients are changed
to any common weight in `(0,1]`. The original three-step recurrence has a direct
splitness interface for the downstream proofs repository.
-/

public section

open Polynomial

namespace RealRooted.Applications.OEIS.A099759

/-- Every equal-endpoint deformation has exactly its degree many distinct negative roots. -/
theorem endpointRow_roots (n : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (endpointRow n c).Splits ∧ (endpointRow n c).roots.card = n ∧
      (endpointRow n c).roots.Nodup ∧ ∀ r ∈ (endpointRow n c).roots, r < 0 := by
  by_cases hn : n ≤ 9
  · exact endpointRow_low_roots hn hc hc1
  · have he : n = (n - 2) + 2 := by lia
    rw [he]
    exact endpointRow_high_roots (by lia) hc hc1

/-- Every A099759 row splits over the reals. -/
theorem row_splits (n : ℕ) : (row n).Splits := by
  simpa only [endpointRow_one] using (endpointRow_roots n (c := 1) (by norm_num) le_rfl).1

/-- Every A099759 row has exactly `n` distinct negative roots. -/
theorem row_roots (n : ℕ) : (row n).roots.card = n ∧ (row n).roots.Nodup ∧
    ∀ r ∈ (row n).roots, r < 0 := by
  simpa only [endpointRow_one] using (endpointRow_roots n (c := 1) (by norm_num) le_rfl).2

/-- A direct splitness interface for the original downstream three-step recurrence. -/
theorem splits_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = 1 + X) (h2 : P 2 = 1 + 4 * X + X ^ 2)
    (hrec : ∀ n : ℕ, P (n + 3) =
      (C 2 * X + C (-2) * X ^ 2) * (P (n + 2)).derivative +
      (C (-2) * X + C 2 * X ^ 3) * (P (n + 1)).derivative +
      (C 2 * X ^ 2 + C (-2) * X ^ 3) * (P n).derivative +
      (C 1 + C (5 + 2 * (n : ℝ)) * X) * P (n + 2) +
      (C (-3 + -2 * (n : ℝ)) * X + C (-2 + -2 * (n : ℝ)) * X ^ 2) *
        P (n + 1) + C (2 * (n : ℝ)) * X ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  rw [eq_row_of_recurrence P h0 h1 h2 hrec]
  exact row_splits n

end RealRooted.Applications.OEIS.A099759
