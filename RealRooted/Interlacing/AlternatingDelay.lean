module

public import RealRooted.Interlacing.VariableDelay
import Mathlib.Tactic

/-!
# Recurrences with alternating delays

Nonnegative alternating weights on a monotone predecessor map give split rows.  Eliminating the
intermediate rows gives the recurrence `P (n + 3) = P (n + 2) + a X P (n + 1) + b X P n` and the
order-three recurrences of its two parity subsequences.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowAlternatingDelay.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.AlternatingDelay

/-- A monotone predecessor map with alternating weights. -/
def prefixRows (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => prefixRows a b n + C (if n % 2 = 0 then a else b) * X *
      prefixRows a b (2 * (n / 2) - 3)
termination_by n => n
decreasing_by
  · lia
  · lia

/-- Nonnegative weights give splitting for every prefix, including zero weights. -/
theorem prefix_splits (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (prefixRows a b n).Splits := by
  apply splits_of_variableDelay_recurrence (prefixRows a b)
    (fun j => 2 * ((j - 1) / 2) - 3)
    (fun j => if (j - 1) % 2 = 0 then a else b)
    ?_ ?_ ?_ ?_ ?_ n
  · intro i j _ hij
    lia
  · intro j hj
    lia
  · intro j
    split <;> assumption
  · simp only [prefixRows]
  · intro j
    simp only [Nat.add_sub_cancel, prefixRows]

/-- The odd prefix lengths include two empty initial windows. -/
def row (a b : ℝ) (n : ℕ) : ℝ[X] := prefixRows a b (2 * n - 3)

theorem row_zero (a b : ℝ) : row a b 0 = 1 := by
  simp [row, prefixRows]

theorem row_one (a b : ℝ) : row a b 1 = 1 := by
  simp [row, prefixRows]

theorem row_two (a b : ℝ) : row a b 2 = 1 + C a * X := by
  simp [row, prefixRows]

/-- Elimination of the intermediate even prefix gives an ordinary cubic recurrence. -/
theorem row_add_three (a b : ℝ) (n : ℕ) :
    row a b (n + 3) = row a b (n + 2) +
      C a * X * row a b (n + 1) + C b * X * row a b n := by
  have heven : (2 * n + 2) % 2 = 0 := by lia
  have hodd : (2 * n + 1) % 2 = 1 := by lia
  have hdivEven : 2 * ((2 * n + 2) / 2) - 3 = 2 * (n + 1) - 3 := by lia
  have hdivOdd : 2 * ((2 * n + 1) / 2) - 3 = 2 * n - 3 := by lia
  unfold row
  rw [show 2 * (n + 3) - 3 = (2 * n + 2) + 1 by lia, prefixRows,
    heven, ite_eq_left rfl, hdivEven]
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by lia, prefixRows,
    hodd, ite_eq_right (by decide : (1 : ℕ) ≠ 0), hdivOdd]
  rw [show 2 * (n + 2) - 3 = 2 * n + 1 by lia]
  ring

/-- Both parity subsequences satisfy this recurrence for arbitrary real weights. -/
theorem row_add_six (a b : ℝ) (n : ℕ) :
    row a b (n + 6) = (1 + 2 * C a * X) * row a b (n + 4) +
      (2 * C b * X - (C a * X) ^ 2) * row a b (n + 2) +
      (C b * X) ^ 2 * row a b n := by
  have h0 := row_add_three a b n
  have h1 := row_add_three a b (n + 1)
  have h2 := row_add_three a b (n + 2)
  have h3 := row_add_three a b (n + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3
  rw [h3, h2, h1, h0]
  ring

/-- Three seeds and the complete recurrence identify an arbitrary shifted parity subsequence. -/
theorem eq_parity_rows (a b : ℝ) (start : ℕ) {P : ℕ → ℝ[X]}
    (hzero : P 0 = row a b start)
    (hone : P 1 = row a b (start + 2))
    (htwo : P 2 = row a b (start + 4))
    (hrec : ∀ n, P (n + 3) = (1 + 2 * C a * X) * P (n + 2) +
      (2 * C b * X - (C a * X) ^ 2) * P (n + 1) +
      (C b * X) ^ 2 * P n) :
    ∀ n, P n = row a b (2 * n + start) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simpa using hzero
      | 1 => simpa only [Nat.mul_one, Nat.add_comm] using hone
      | 2 => simpa only [Nat.reduceMul, Nat.add_comm] using htwo
      | k + 3 =>
          rw [hrec, ih (k + 2) (by lia), ih (k + 1) (by lia), ih k (by lia)]
          have h := row_add_six a b (2 * k + start)
          simpa only [Nat.mul_add, Nat.mul_one, Nat.reduceMul, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using h.symm

/-- Complete recurrence certificates give splitting for every shifted parity subsequence. -/
theorem splits_of_parity_recurrence (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (start : ℕ) {P : ℕ → ℝ[X]}
    (hzero : P 0 = row a b start)
    (hone : P 1 = row a b (start + 2))
    (htwo : P 2 = row a b (start + 4))
    (hrec : ∀ n, P (n + 3) = (1 + 2 * C a * X) * P (n + 2) +
      (2 * C b * X - (C a * X) ^ 2) * P (n + 1) +
      (C b * X) ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  rw [eq_parity_rows a b start hzero hone htwo hrec]
  exact prefix_splits a b ha hb _

end RealRooted.AlternatingDelay
