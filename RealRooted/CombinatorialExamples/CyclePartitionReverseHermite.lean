module

public import RealRooted.CombinatorialExamples.CyclePartition
public import RealRooted.Transforms.ReverseHermite.Basic
import RealRooted.Transforms.ReverseHermiteTransport
import RealRooted.Transforms.ReverseHermite.Preservation
import RealRooted.Recurrence.RowModel

/-!
# Reverse-Hermite replay for cycle-partition rows

The three seeds and the differential recurrence independently identify the
target rows of OEIS A261318. The recurrence certificate proves that these
rows are the reverse-Hermite images of the cycle-partition rows A261139.
Their PF property follows from the source theorem, with no assumed target
root statement or all-index transform identity.

The exceptional row zero is retained: the order-two recurrence first
computes row three. Row one is zero, so the public endpoint is zero-aware
splitting, not nonzero real-rootedness.

References: <https://oeis.org/A261318> and RealRooted issue #2140.
-/

public section

open Polynomial

namespace RealRooted.CyclePartition

/-- Three seeds and the native target recurrence certify the reverse-Hermite
identity for every index, including the exceptional prefix. -/
theorem eq_reverseHermiteTransform_of_recurrence {Q : ℕ → ℝ[X]}
    (hzero : Q 0 = 1) (hone : Q 1 = 0) (htwo : Q 2 = X ^ 2 + X)
    (hrec : ∀ n : ℕ,
      Q (n + 3) =
        ((X - C 2) * Q (n + 2) + C 2 * X * (Q (n + 2)).derivative) +
          ((X - C 1) * Q (n + 1) + C 2 * X * (Q (n + 1)).derivative))
    (n : ℕ) : Q n = reverseHermiteTransform (row n) := by
  apply RealRooted.eq_reverseHermiteTransform_of_lag_two
    (P := row) (Q := Q) 1 (fun _ => 1) (fun _ => -2)
      (fun _ => 1) (fun _ => -1) ?_ ?_ ?_ n
  · intro i hi
    interval_cases i
    · simpa only [row_zero, reverseHermiteTransform_one] using hzero
    · simpa only [row_one, reverseHermiteTransform_zero] using hone
    · rw [row_two, reverseHermiteTransform_X_pow]
      rw [show (2 : ℕ) = 0 + 2 by rfl, reverseHermiteBasis_succ_succ]
      simp only [reverseHermiteBasis_one, reverseHermiteBasis_zero,
        Nat.cast_zero, zero_add, map_one, one_mul]
      rw [htwo]
      ring
  · intro m
    simpa [Nat.add_assoc, sub_eq_add_neg] using row_succ_succ_succ m
  · intro m
    simpa [Nat.add_assoc, sub_eq_add_neg] using hrec m

/-- The recurrence certificate and the independently proved source PF theorem
give PF rows for A261318. -/
theorem isPFPolynomial_of_reverseHermite_recurrence {Q : ℕ → ℝ[X]}
    (hzero : Q 0 = 1) (hone : Q 1 = 0) (htwo : Q 2 = X ^ 2 + X)
    (hrec : ∀ n : ℕ,
      Q (n + 3) =
        ((X - C 2) * Q (n + 2) + C 2 * X * (Q (n + 2)).derivative) +
          ((X - C 1) * Q (n + 1) + C 2 * X * (Q (n + 1)).derivative))
    (n : ℕ) : IsPFPolynomial (Q n) := by
  rw [eq_reverseHermiteTransform_of_recurrence hzero hone htwo hrec n]
  exact (isPFPolynomial_row n).reverseHermiteTransform

/-- Row-model entry point for the native A261318 recurrence. All three seeds
are checked before the tactic can transfer the source root theorem. -/
@[rr_row_model]
theorem splits_of_reverseHermite_recurrence {Q : ℕ → ℝ[X]}
    (hzero : Q 0 = 1) (hone : Q 1 = 0) (htwo : Q 2 = X ^ 2 + X)
    (hrec : ∀ n : ℕ,
      Q (n + 3) =
        ((X - C 2) * Q (n + 2) + C 2 * X * (Q (n + 2)).derivative) +
          ((X - C 1) * Q (n + 1) + C 2 * X * (Q (n + 1)).derivative))
    (n : ℕ) : (Q n).Splits :=
  (isPFPolynomial_of_reverseHermite_recurrence hzero hone htwo hrec n).splits

end RealRooted.CyclePartition
