/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Regular formal power series

This Mathlib-shaped shim records a coefficientwise regularity criterion for
formal power series over a commutative ring.
-/

public section

open BigOperators

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- A formal power series is regular when its constant coefficient is
regular.  No domain hypothesis on the coefficient ring is needed. -/
theorem isRegular_of_isRegular_constantCoeff {f : PowerSeries R}
    (hf : IsRegular (constantCoeff f)) : IsRegular f := by
  have hleft : IsLeftRegular f := by
    intro g h hfg
    apply PowerSeries.ext
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          coeff p.1 f * (coeff p.2 g - coeff p.2 h) =
            constantCoeff f * (coeff n g - coeff n h) := by
        rw [Finset.sum_eq_single (0, n)]
        · simp
        · rintro ⟨i, j⟩ hp hne
          have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [ih j (by grind), sub_self, mul_zero]
        · simp
      have h1 := congrArg (coeff n) hfg
      rw [coeff_mul, coeff_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      simp only [← mul_sub] at h1
      rw [hsum] at h1
      exact sub_eq_zero.1 (hf.left (by simpa using h1))
  exact ⟨hleft, fun g h hgf => hleft (by simpa [mul_comm] using hgf)⟩

end PowerSeries
