module

public import RealRooted.Applications.OEIS.A099759.EulerSeeds
import RealRooted.Applications.OEIS.A099759

/-!
# Weighted endpoint-forced Euler rows

The rows `weightedRow w n` satisfy the A099759 Euler recurrence, with the interior coefficients
weighted by `w` relative to the two endpoints. For `w ≠ 0` they are scaled equal-endpoint
deformations `C w * endpointRow n (1 / w)`. So for every `w ≥ 1` they have exactly `n`
distinct negative roots, by `endpointRow_roots`.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowEndpointEulerRoots.lean`, the
`polynomial` family). The rest of its `RowEndpointEuler*` development restates this A099759
development.

## Main results

* `weightedRow_eq_C_mul_endpointRow`: the weighted rows are scaled deformations.
* `weightedRow_roots`, `weightedRow_splits`: every interior weight `w ≥ 1`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A099759

/-- The Euler recurrence with equal endpoint forcing and interior weight `w`: for `w ≠ 0`
the interior coefficients of `row n` are multiplied by `w`, while both endpoints stay one. -/
def weightedRow (w : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 1 + X ^ (n + 1) + C (2 * (n : ℝ)) * X * weightedRow w n +
      C 2 * X * (1 - X) * (weightedRow w n).derivative +
      C (2 * (n : ℝ) * (w - 1)) * (X + X ^ n)

/-- The defining first-order identity of the weighted rows. -/
theorem weightedRow_succ (w : ℝ) (n : ℕ) :
    weightedRow w (n + 1) = 1 + X ^ (n + 1) + C (2 * (n : ℝ)) * X * weightedRow w n +
      C 2 * X * (1 - X) * (weightedRow w n).derivative +
      C (2 * (n : ℝ) * (w - 1)) * (X + X ^ n) := rfl

/-- At positive rank, a weighted row is the endpoint pencil of the ordinary row. -/
theorem weightedRow_eq_endpoints (w : ℝ) (n : ℕ) :
    weightedRow w (n + 1) = C w * row (n + 1) + C (1 - w) * (1 + X ^ (n + 1)) := by
  induction n with
  | zero =>
    simp [weightedRow, row, map_sub]
    ring
  | succ n ih =>
    rw [weightedRow, ih]
    conv_rhs => rw [row]
    simp only [derivative_mul, derivative_C, derivative_one, derivative_X_pow,
      Nat.add_sub_cancel, zero_mul, zero_add, map_sub, map_add, map_mul, map_one,
      Nat.cast_add, Nat.cast_one]
    simp only [pow_succ]
    ring

/-- A weighted row with nonzero weight is a scaled equal-endpoint deformation. -/
theorem weightedRow_eq_C_mul_endpointRow {w : ℝ} (hw : w ≠ 0) (n : ℕ) :
    weightedRow w n = C w * endpointRow n (1 / w) := by
  have hprod : (C w * C (1 / w) : ℝ[X]) = 1 := by
    rw [← map_mul, mul_one_div_cancel hw, map_one]
  cases n with
  | zero => simpa only [weightedRow, endpointRow] using hprod.symm
  | succ n =>
    rw [weightedRow_eq_endpoints, endpointRow_eq (by lia)]
    simp only [map_sub, map_one]
    linear_combination -(1 + X ^ (n + 1)) * hprod

/-- Every interior weight `w ≥ 1` gives exactly `n` distinct negative roots. -/
theorem weightedRow_roots {w : ℝ} (hw : 1 ≤ w) (n : ℕ) :
    (weightedRow w n).Splits ∧ (weightedRow w n).roots.card = n ∧
      (weightedRow w n).roots.Nodup ∧ ∀ r ∈ (weightedRow w n).roots, r < 0 := by
  have hw0 : 0 < w := by linarith
  obtain ⟨hs, hcard, hnd, hneg⟩ :=
    endpointRow_roots n (c := 1 / w) (by positivity) ((div_le_one hw0).mpr hw)
  rw [weightedRow_eq_C_mul_endpointRow hw0.ne', roots_C_mul _ hw0.ne']
  exact ⟨hs.C_mul w, hcard, hnd, hneg⟩

/-- Every interior weight `w ≥ 1` gives real-rooted rows. -/
theorem weightedRow_splits {w : ℝ} (hw : 1 ≤ w) (n : ℕ) : (weightedRow w n).Splits :=
  (weightedRow_roots hw n).1

end RealRooted.Applications.OEIS.A099759
