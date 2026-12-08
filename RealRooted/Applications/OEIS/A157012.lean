module

public import RealRooted.EulerianMixedCompatibility.EulerForcingRows
public import RealRooted.EulerianMixedCompatibility.AnchoredCapacity
import RealRooted.EulerianMixedCompatibility.EulerForcingCapacity

/-!
# Real-rooted rows of OEIS A157012

The normalized rows start with `1, 1 + X` and satisfy
`Pₙ₊₁ = (2 + (n + 1) X) Pₙ + X (1 - X) Pₙ' - 1`.
They are the nontrivial rows of A157012, with its extra singleton row omitted.

The unpublished A157012 short-proof manuscript and referee report prove the
larger family of all anchored Euler rows with real parameters at least two.
The two-step recurrence interface below matches the downstream proofs-repo
polynomial definition, allowing its bespoke proof to be replaced directly.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A157012

/-- The normalized row polynomials of A157012. -/
def row (n : ℕ) : ℝ[X] := EulerForcing.row (fun _ => 2) n

/-- The normalized Euler insertion recurrence. -/
theorem row_succ (n : ℕ) :
    row (n + 1) = (C 2 + C ((n : ℝ) + 1) * X) * row n +
      (X - X ^ 2) * (row n).derivative - 1 := by
  simp only [row, EulerForcing.row, eulerInsertionStep_eq]
  norm_num
  ring

/-- The original two-step recurrence used in the OEIS proofs repository. -/
theorem row_succ_succ (n : ℕ) :
    row (n + 2) =
      (C 1 * X + C (-1) * X ^ 2) * (row (n + 1)).derivative +
      (C (-1) * X + C 1 * X ^ 2) * (row n).derivative +
      (C 3 + C (2 + (n : ℝ)) * X) * row (n + 1) +
      (C (-2) + C (-1 + (-1 * (n : ℝ))) * X) * row n := by
  have hprev := row_succ n
  have hnext := row_succ (n + 1)
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_neg, map_one,
    map_ofNat, map_mul] at hprev hnext ⊢
  linear_combination hnext - hprev

/-- Every normalized A157012 row splits over the reals. -/
theorem row_splits (n : ℕ) : (row n).Splits :=
  EulerForcing.row_splits (fun _ => le_rfl) n

/-- The stronger constant-shift interval is `[-1,1]` at every positive rank. -/
theorem row_levelCapacity (n : ℕ) : LevelCapacity (-1) 1 (row (n + 1)) := by
  have h := EulerForcing.row_levelCapacity (c := fun _ => 2) (fun _ => le_rfl) n
  norm_num at h
  exact h

/-- Rank `n` has exactly `n` distinct negative roots. -/
theorem row_roots (n : ℕ) :
    (row n).roots.card = n ∧ (row n).roots.Nodup ∧
      ∀ r ∈ (row n).roots, r < 0 :=
  EulerForcing.row_roots (fun _ => le_rfl) n

/-- Identification with any sequence given by the original two-step recurrence. -/
theorem row_eq_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) =
      (C 1 * X + C (-1) * X ^ 2) * (P (n + 1)).derivative +
      (C (-1) * X + C 1 * X ^ 2) * (P n).derivative +
      (C 3 + C (2 + (n : ℝ)) * X) * P (n + 1) +
      (C (-2) + C (-1 + (-1 * (n : ℝ))) * X) * P n) :
    ∀ n, P n = row n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1.trans (EulerForcing.row_one _).symm
  | more n ih ih' => rw [hrec, ih, ih', row_succ_succ]

/-- Drop-in splitness theorem for the OEIS proofs repository's recurrence. -/
theorem splits_of_recurrence (P : ℕ → ℝ[X]) (h0 : P 0 = 1) (h1 : P 1 = 1 + X)
    (hrec : ∀ n, P (n + 2) =
      (C 1 * X + C (-1) * X ^ 2) * (P (n + 1)).derivative +
      (C (-1) * X + C 1 * X ^ 2) * (P n).derivative +
      (C 3 + C (2 + (n : ℝ)) * X) * P (n + 1) +
      (C (-2) + C (-1 + (-1 * (n : ℝ))) * X) * P n)
    (n : ℕ) : (P n).Splits := by
  rw [row_eq_of_recurrence P h0 h1 hrec]
  exact row_splits n

end RealRooted.Applications.OEIS.A157012
