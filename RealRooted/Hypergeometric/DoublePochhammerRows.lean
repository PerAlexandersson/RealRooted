module

public import RealRooted.Hypergeometric.Hypergeometric3F2Reversal
import Mathlib.Tactic
import RealRooted.Mathlib.Algebra.Polynomial.Reverse

/-!
# Reflected double-step Pochhammer rows

The degree reflection of `doublePochhammer a b` satisfies an explicit recurrence.  For
`1 ≤ a ≤ b ≤ a + 1`, every sequence with the direct or the reflected recurrence has
interlacing consecutive rows.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowDoublePochhammer.lean`.
-/

public section

open Polynomial RealRooted.Hypergeometric

noncomputable section

namespace RealRooted.DoublePochhammer

/-- The degree reflection of the general double-step Pochhammer row. -/
def reversedRow (a b : ℝ) (n : ℕ) : ℝ[X] :=
  reflect n (doublePochhammer a b n)

/-- The reflected differential operator before dividing by its positive normalization. -/
@[expose] def reversedStep (a b : ℝ) (n : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  C (2 * doublePochhammerB a b n * ((n : ℝ) + a + b) +
      4 * doublePochhammerB a b n * (n + 1)) * f +
    C (doublePochhammerD a b n - doublePochhammerE a b n +
      doublePochhammerB a b n * (n + 1)) * (X * f) -
    C (4 * doublePochhammerB a b n) * (X * f.derivative) -
    C (doublePochhammerB a b n) * (X ^ 2 * f.derivative) +
    C (doublePochhammerE a b n) * (X ^ 2 * g)

/-- The initial reflected row. -/
theorem reversedRow_zero (a b : ℝ) : reversedRow a b 0 = 1 := by
  simp [reversedRow]

/-- The first reflected row. -/
theorem reversedRow_one (a b : ℝ) :
    reversedRow a b 1 = C ((a + b) * (a + b + 1) / (a * b)) + X := by
  rw [reversedRow, doublePochhammer_one]
  simp [add_comm]

/-- The general reversal identity supplies the recurrence at every rank. -/
theorem reversedRow_recurrence {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (n : ℕ) :
    C (doublePochhammerD a b n) * reversedRow a b (n + 2) =
      reversedStep a b n (reversedRow a b (n + 1)) (reversedRow a b n) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h := congrArg (reflect (n + 2)) (doublePochhammer_recurrence ha hab n)
  rw [reflect_C_mul, reflect_doublePochhammerStep a b n
    (le_of_eq (natDegree_doublePochhammer ha0 hb0 (n + 1)))
    (le_of_eq (natDegree_doublePochhammer ha0 hb0 n))] at h
  exact h

/-- The full reflected recurrence and both seeds determine the model uniquely. -/
theorem eq_reversedRow_of_recurrence {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hone : P 1 = C ((a + b) * (a + b + 1) / (a * b)) + X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      reversedStep a b n (P (n + 1)) (P n)) (n : ℕ) :
    P n = reversedRow a b n := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simpa only [reversedRow_zero] using hzero
  | one => simpa only [reversedRow_one] using hone
  | more n ih ih' =>
    apply mul_left_cancel₀ (C_ne_zero.mpr (doublePochhammerD_pos ha0 hb0 n).ne')
    rw [hrec, ih, ih', reversedRow_recurrence ha hab]

/-- Splitting transfers through reversal throughout the full parameter strip. -/
theorem reversedRow_splits {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hba : b ≤ a + 1) (n : ℕ) : (reversedRow a b n).Splits := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  simpa only [reversedRow, Polynomial.reverse, natDegree_doublePochhammer ha0 hb0] using
    (doublePochhammer_interlaces_and_isCoprime ha hab hba n).1.2.1.2.reverse

/-- The complete reflected recurrence transfers splitting. -/
theorem splits_of_reversed_recurrence {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hba : b ≤ a + 1) {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hone : P 1 = C ((a + b) * (a + b + 1) / (a * b)) + X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      reversedStep a b n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  rw [eq_reversedRow_of_recurrence ha hab hzero hone hrec]
  exact reversedRow_splits ha hab hba n

/-- The complete direct recurrence transfers consecutive interlacing. -/
theorem interlaces_of_direct_recurrence {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hba : b ≤ a + 1) {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hone : P 1 = 1 + C ((a + b) * (a + b + 1) / (a * b)) * X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      doublePochhammerStep a b n (P (n + 1)) (P n)) (n : ℕ) :
    Interlaces (P n) (P (n + 1)) := by
  rw [eq_doublePochhammer_of_recurrence ha hab hzero hone hrec n,
    eq_doublePochhammer_of_recurrence ha hab hzero hone hrec (n + 1)]
  exact (doublePochhammer_interlaces_and_isCoprime ha hab hba n).1

/-- The complete reflected recurrence transfers consecutive interlacing. -/
theorem interlaces_of_reversed_recurrence {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hba : b ≤ a + 1) {P : ℕ → ℝ[X]} (hzero : P 0 = 1)
    (hone : P 1 = C ((a + b) * (a + b + 1) / (a * b)) + X)
    (hrec : ∀ n, C (doublePochhammerD a b n) * P (n + 2) =
      reversedStep a b n (P (n + 1)) (P n)) (n : ℕ) :
    Interlaces (P n) (P (n + 1)) := by
  rw [eq_reversedRow_of_recurrence ha hab hzero hone hrec n,
    eq_reversedRow_of_recurrence ha hab hzero hone hrec (n + 1)]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  simpa only [reversedRow, Polynomial.reverse, natDegree_doublePochhammer ha0 hb0] using
    (doublePochhammer_reverse_interlaces_and_isCoprime ha hab hba n).1

end RealRooted.DoublePochhammer
