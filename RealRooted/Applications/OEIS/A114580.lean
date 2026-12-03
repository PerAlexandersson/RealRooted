/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A114580.Recurrence
public import RealRooted.Applications.OEIS.A114580.Model
import Mathlib.Tactic

/-!
# Real-rootedness of the literal A114580 rows

The literal three-lag derivative recurrence agrees with the binary-run model.
Consequently every row has exactly `n/2` negative real roots, counted with
multiplicity. The proof uses the Laurent logarithm and quadratic differential
certificate of the unpublished short proof, RealRooted issue #2231.

`eq_pointingModel_of_recurrence` and `splits_of_recurrence` let downstream
clients retain their own literal recurrence definitions.
-/

@[expose] public section

namespace RealRooted.A114580

open Polynomial

noncomputable section

/-- The literal A114580 rows, with seeds `1,1,1+X` and the OEIS derivative recurrence. -/
def row : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1 + X
  | n + 3 => pointingStep n (row (n + 2)) (row (n + 1)) (row n)

/-- Recurrence uniqueness identifies any literal implementation with the binary-run model. -/
theorem eq_pointingModel_of_recurrence (p : ℕ → ℝ[X])
    (h0 : p 0 = 1) (h1 : p 1 = 1) (h2 : p 2 = 1 + X)
    (hstep : ∀ n, p (n + 3) = pointingStep n (p (n + 2)) (p (n + 1)) (p n)) :
    ∀ n, p n = pointingModel n
  | 0 => h0.trans pointingModel_zero.symm
  | 1 => h1.trans pointingModel_one.symm
  | 2 => h2.trans pointingModel_two.symm
  | n + 3 => by
    rw [hstep, eq_pointingModel_of_recurrence p h0 h1 h2 hstep (n + 2),
      eq_pointingModel_of_recurrence p h0 h1 h2 hstep (n + 1),
      eq_pointingModel_of_recurrence p h0 h1 h2 hstep n, ← pointingModel_recurrence]

/-- Every literal implementation satisfying the three seeds and recurrence is real-rooted. -/
theorem splits_of_recurrence (p : ℕ → ℝ[X])
    (h0 : p 0 = 1) (h1 : p 1 = 1) (h2 : p 2 = 1 + X)
    (hstep : ∀ n, p (n + 3) = pointingStep n (p (n + 2)) (p (n + 1)) (p n)) (n : ℕ) :
    (p n).Splits := by
  rw [eq_pointingModel_of_recurrence p h0 h1 h2 hstep]
  exact pointingModel_splits n

/-- The library's literal rows coincide with the binary-run model at every index. -/
theorem row_eq_pointingModel (n : ℕ) : row n = pointingModel n :=
  eq_pointingModel_of_recurrence row rfl rfl rfl (fun _ ↦ rfl) n

/-- Every row of A114580 splits over the real numbers. -/
theorem row_splits (n : ℕ) : (row n).Splits := by
  rw [row_eq_pointingModel]
  exact pointingModel_splits n

/-- Every root of every row of A114580 is strictly negative. -/
theorem row_roots_neg (n : ℕ) : ∀ r ∈ (row n).roots, r < 0 := by
  rw [row_eq_pointingModel]
  exact (pointingModel_splits_and_roots_neg n).2

/-- The degree of row `n` is `n/2`. -/
theorem row_natDegree (n : ℕ) : (row n).natDegree = n / 2 := by
  rw [row_eq_pointingModel]
  exact pointingModel_natDegree n

/-- Row `n` has `n/2` negative real roots, counted with multiplicity. -/
theorem row_roots_card (n : ℕ) : (row n).roots.card = n / 2 := by
  rw [row_eq_pointingModel]
  exact pointingModel_roots_card n

end

end RealRooted.A114580
