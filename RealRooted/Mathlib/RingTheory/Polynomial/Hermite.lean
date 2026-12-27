/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.Tactic.Ring

/-!
# Additional algebraic identities for Hermite polynomials

This file extends Mathlib's canonical probabilists' Hermite polynomials with
the lowering identity and the equivalent three-term recurrence.
-/

public section

open Polynomial

noncomputable section

namespace Polynomial

/-- Differentiating the next probabilists' Hermite polynomial lowers its
index. -/
theorem derivative_hermite_succ (n : ℕ) :
    (hermite (n + 1)).derivative = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : derivative (hermite n) = X * hermite n - hermite (n + 1) := by
      rw [hermite_succ]
      ring
    rw [hermite_succ, derivative_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_C_mul, h]
    push_cast [C_add, C_1]
    ring

/-- The probabilists' Hermite polynomials satisfy their monic three-term
recurrence. -/
theorem hermite_add_two (n : ℕ) :
    hermite (n + 2) =
      X * hermite (n + 1) - C (n + 1 : ℤ) * hermite n := by
  rw [hermite_succ, derivative_hermite_succ]

end Polynomial
