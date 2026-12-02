module

public import RealRooted.ThreeTermRecurrence.QuadraticNumerator
public import Mathlib.RingTheory.PowerSeries.Inverse
public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
import Mathlib.RingTheory.PowerSeries.WellKnown
import RealRooted.BrandenLeite.CompositionRow

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact rational identity for quadratic-numerator rows

The denominator-cleared identity is the exact identity gate requested in
issues #2514 and #2687. It retains all three seeds and does not infer a family
from a bounded prefix. The numerator parameters are scalars, independent of
the row variable.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The order-two denominator in the generating-series variable. -/
def denominator (s : ℝ) : PowerSeries ℝ[X] :=
  1 - PowerSeries.C X * PowerSeries.X + PowerSeries.C (C s) * PowerSeries.X ^ 2

/-- The full quadratic numerator in the generating-series variable. -/
def numerator (u v : ℝ) : PowerSeries ℝ[X] :=
  1 + PowerSeries.C (C u) * PowerSeries.X + PowerSeries.C (C v) * PowerSeries.X ^ 2

/-- The recurrence gives the exact rational generating-function identity. -/
theorem denominator_mul_mk (s u v : ℝ) :
    denominator s * PowerSeries.mk (polynomial s u v) = numerator u v := by
  apply PowerSeries.ext
  intro n
  simp only [denominator, numerator, sub_mul, add_mul, one_mul, mul_assoc,
    map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  | 2 =>
    norm_num [PowerSeries.coeff_one, PowerSeries.coeff_X, polynomial_two]
    ring
  | n + 3 =>
    rw [show n + 3 = (n + 2) + 1 by lia, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk]
    simp only [show 2 ≤ n + 2 + 1 by lia, ite_true,
      show n + 2 + 1 - 2 = n + 1 by lia, PowerSeries.coeff_one,
      PowerSeries.coeff_X, show n + 2 + 1 ≠ 0 by lia,
      show n + 2 + 1 ≠ 1 by lia, PowerSeries.coeff_X_pow,
      show n + 2 + 1 ≠ 2 by lia, ite_false, mul_zero, add_zero, polynomial_add_three]
    ring

/-- The denominator has constant coefficient one and hence is nonzero. -/
theorem denominator_ne_zero (s : ℝ) : denominator s ≠ 0 := by
  intro h
  have he := congrArg (PowerSeries.coeff 0) h
  simp [denominator] at he

/-- A denominator-cleared identity identifies every row, with its numerator and seeds. -/
theorem eq_polynomial_of_identity {P : ℕ → ℝ[X]} {s u v : ℝ}
    (h : denominator s * PowerSeries.mk P = numerator u v) :
    ∀ n, P n = polynomial s u v n := by
  have hm (f : PowerSeries ℝ[X]) : PowerSeries.mk (fun n => PowerSeries.coeff n f) = f := by
    ext n
    simp
  have he : P = polynomial s u v :=
    BrandenLeite.eq_of_mk_mul_mk_eq_mk
      (D := fun n => PowerSeries.coeff n (denominator s))
      (E := fun n => PowerSeries.coeff n (numerator u v))
      (by simp [denominator])
      (by simpa only [hm] using h)
      (by simpa only [hm] using denominator_mul_mk s u v)
  exact fun n => congrFun he n

/-- The rational identity gate is equivalent to exact identification of all rows. -/
theorem identity_iff {P : ℕ → ℝ[X]} {s u v : ℝ} :
    denominator s * PowerSeries.mk P = numerator u v ↔
      ∀ n, P n = polynomial s u v n := by
  constructor
  · exact eq_polynomial_of_identity
  · intro h
    have he : P = polynomial s u v := funext h
    rw [he]
    exact denominator_mul_mk s u v

/-- The shifted family keeps both prescribed seeds in a homogeneous order-two recurrence. -/
theorem shifted_recurrence (s u v : ℝ) :
    (LinearRecurrence.quadratic X (-C s)).IsSolution
      (fun n => polynomial s u v (n + 1)) := by
  rw [LinearRecurrence.quadratic_isSolution_iff]
  intro n
  rw [polynomial_add_three]
  ring

end RealRooted.QuadraticNumerator
