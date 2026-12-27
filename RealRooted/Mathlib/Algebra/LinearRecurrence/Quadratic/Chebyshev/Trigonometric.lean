/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Trigonometric form of normalized quadratic recurrences

The formula is multiplied by `sin θ`, so it remains valid at the endpoint
angles without a nonvanishing assumption.
-/

public section

namespace LinearRecurrence

open Polynomial

/-- A normalized real quadratic recurrence has the usual sine-multiplied
Chebyshev trigonometric form. -/
theorem isSolution_mul_sin_eq_cos {θ : ℝ} {E : ℕ → ℝ}
    (hE : (quadratic (2 * Real.cos θ) (-1)).IsSolution E) (k : ℕ) :
    E k * Real.sin θ = E 0 * Real.cos (k * θ) * Real.sin θ +
      (E 1 - E 0 * Real.cos θ) * Real.sin (k * θ) := by
  rw [congrFun (isSolution_eq_quadraticChebyshevSolution hE) k]
  unfold quadraticChebyshevSolution
  rw [Chebyshev.T_real_cos]
  have := Chebyshev.U_real_cos θ ((k : ℤ) - 1)
  push_cast [sub_add_cancel] at this ⊢
  linear_combination (E 1 - E 0 * Real.cos θ) * this

end LinearRecurrence
