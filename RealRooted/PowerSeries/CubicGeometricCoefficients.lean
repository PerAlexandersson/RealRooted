/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-! # Coefficients of powers of the positive geometric series

The series `z/(1-z)` after scalar rescaling supplies the two factors in
the Laurent coefficient proof of A114580 (RealRooted issue #2231).
-/

@[expose] public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The positive geometric series `a t/(1-a t)`. -/
noncomputable def positiveGeometric (a : R) : PowerSeries R :=
  rescale a (X * mk 1)

/-- The positive geometric series has zero constant coefficient. -/
theorem constantCoeff_positiveGeometric (a : R) : constantCoeff (positiveGeometric a) = 0 := by
  simp [positiveGeometric]

/-- The normalized rational equation for the positive geometric series. -/
theorem one_sub_mul_positiveGeometric (a : R) :
    (1 - C a * X) * positiveGeometric a = C a * X := by
  have h := congrArg (rescale a) (mk_one_mul_one_sub_eq_one R)
  rw [map_mul, map_sub, map_one, rescale_X] at h
  calc
    _ = C a * X * (rescale a (mk 1) * (1 - C a * X)) := by
      simp only [positiveGeometric, map_mul, rescale_X]
      ring
    _ = _ := by rw [h, mul_one]

/-- The coefficients of every positive power of `a t/(1-a t)`. -/
theorem coeff_positiveGeometric_pow (a : R) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    coeff n (positiveGeometric a ^ k) =
      (if k ≤ n then ((n - 1).choose (k - 1) : R) else 0) * a ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [positiveGeometric, ← map_pow, mul_pow, mk_one_pow_eq_mk_choose_add,
    coeff_rescale, coeff_X_pow_mul']
  by_cases hn : j + 1 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn, coeff_mk]
    rw [show j + (n - (j + 1)) = n - 1 by lia]
    rw [Nat.succ_sub_one]
    ring
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero, zero_mul]

end PowerSeries
