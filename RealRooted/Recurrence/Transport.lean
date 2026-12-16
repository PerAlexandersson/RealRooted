module

public import RealRooted.Basic.ProperPosition
import Mathlib.Tactic
import RealRooted.Interlacing.Euclid
import RealRooted.Recurrence.Uniqueness

/-!
# Transport along finite recurrences

A transformation that intertwines two complete recurrences and matches the initial rows
identifies every row.  Affine substitutions and fixed factors then transfer splitting,
nonvanishing and interlacing.

Ported from `sqrt-of-2/real-rooted-oeis-proofs` at `1a8b6a7`, file
`ProofsOeis/Tactic/RowTransport.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.RecurrenceTransport

/-- A transformation intertwining complete recurrence windows identifies every row. -/
theorem eq_of_transport {P Q : ℕ → ℝ[X]} {order : ℕ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X]) (T : ℕ → ℝ[X] → ℝ[X])
    (hP : ∀ n, P (n + order) = F n (fun i => P (n + i)))
    (hQ : ∀ n, Q (n + order) = G n (fun i => Q (n + i)))
    (hcommute : ∀ n rows, T (n + order) (G n rows) =
      F n (fun i => T (n + i) (rows i)))
    (hseed : ∀ n < order, P n = T n (Q n)) :
    ∀ n, P n = T n (Q n) := by
  exact sequence_eq_of_same_finite_recurrence (k := order) (op := F)
    (Q := fun n => T n (Q n)) hseed hP fun n => (congrArg (T (n + order)) (hQ n)).trans
      (hcommute n _)

/-- Transfer splitting only after certifying the entire transformed recurrence. -/
theorem splits_of_affine_transport {P Q : ℕ → ℝ[X]} {order : ℕ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X]) (a b : ℝ)
    (hP : ∀ n, P (n + order) = F n (fun i => P (n + i)))
    (hQ : ∀ n, Q (n + order) = G n (fun i => Q (n + i)))
    (hcommute : ∀ n rows, (G n rows).comp (C a * X + C b) =
      F n (fun i => (rows i).comp (C a * X + C b)))
    (hseed : ∀ n < order, P n = (Q n).comp (C a * X + C b))
    (hsource : ∀ n, (Q n).Splits) : ∀ n, (P n).Splits := by
  intro n
  rw [eq_of_transport F G (fun _ q => q.comp (C a * X + C b)) hP hQ hcommute hseed]
  exact (hsource n).comp_of_natDegree_le_one (by compute_degree!)

/-- A fixed splitting factor can be restored after a complete recurrence transport. -/
theorem splits_of_factor_transport {P Q : ℕ → ℝ[X]} {order : ℕ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X]) (factor : ℝ[X])
    (hP : ∀ n, P (n + order) = F n (fun i => P (n + i)))
    (hQ : ∀ n, Q (n + order) = G n (fun i => Q (n + i)))
    (hcommute : ∀ n rows, factor * G n rows = F n (fun i => factor * rows i))
    (hseed : ∀ n < order, P n = factor * Q n)
    (hfactor : factor.Splits) (hsource : ∀ n, (Q n).Splits) :
    ∀ n, (P n).Splits := by
  intro n
  rw [eq_of_transport F G (fun _ q => factor * q) hP hQ hcommute hseed]
  exact hfactor.mul (hsource n)

/-- The nonzero factor and quotient certify nonzeroness independently of root properties. -/
theorem ne_zero_of_factor_transport {P Q : ℕ → ℝ[X]} {order : ℕ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X]) (factor : ℝ[X])
    (hP : ∀ n, P (n + order) = F n (fun i => P (n + i)))
    (hQ : ∀ n, Q (n + order) = G n (fun i => Q (n + i)))
    (hcommute : ∀ n rows, factor * G n rows = F n (fun i => factor * rows i))
    (hseed : ∀ n < order, P n = factor * Q n)
    (hfactor : factor ≠ 0) (hsource : ∀ n, Q n ≠ 0) :
    ∀ n, P n ≠ 0 := by
  intro n
  rw [eq_of_transport F G (fun _ q => factor * q) hP hQ hcommute hseed]
  exact mul_ne_zero hfactor (hsource n)

/-- A common nonzero splitting factor preserves consecutive interlacing. -/
theorem interlaces_of_factor_transport {P Q : ℕ → ℝ[X]} {order : ℕ}
    (F G : ℕ → (Fin order → ℝ[X]) → ℝ[X]) (factor : ℝ[X])
    (hP : ∀ n, P (n + order) = F n (fun i => P (n + i)))
    (hQ : ∀ n, Q (n + order) = G n (fun i => Q (n + i)))
    (hcommute : ∀ n rows, factor * G n rows = F n (fun i => factor * rows i))
    (hseed : ∀ n < order, P n = factor * Q n)
    (hfactor : factor.Splits) (hfactor_ne : factor ≠ 0)
    (hsource : ∀ n, Interlaces (Q n) (Q (n + 1))) :
    ∀ n, Interlaces (P n) (P (n + 1)) := by
  intro n
  rw [eq_of_transport F G (fun _ q => factor * q) hP hQ hcommute hseed,
    eq_of_transport F G (fun _ q => factor * q) hP hQ hcommute hseed]
  exact (hsource n).mul_both_of_splits hfactor hfactor_ne

end RealRooted.RecurrenceTransport
