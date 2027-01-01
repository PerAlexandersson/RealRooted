/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Ring

/-!
# Strict inequalities for descending factorials

This file adds strict forms of monotonicity for descending factorials and the
factorial product inequality used to compare binomial-factorial weights.
-/

public section

namespace Nat

/-- A positive-length descending factorial is strictly increasing in its
upper argument as long as the length fits in the smaller argument. -/
theorem descFactorial_lt_descFactorial_of_lt_of_pos
    {a b l : ℕ} (hab : a < b) (hl : 0 < l) (hla : l ≤ a) :
    a.descFactorial l < b.descFactorial l := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by lia : l ≠ 0)
  rw [descFactorial_succ, descFactorial_succ]
  have hjle : j ≤ a := by lia
  calc
    (a - j) * a.descFactorial j < (b - j) * a.descFactorial j :=
      Nat.mul_lt_mul_of_pos_right (by lia) (descFactorial_pos.mpr hjle)
    _ ≤ (b - j) * b.descFactorial j := Nat.mul_le_mul_left _ (descFactorial_le j hab.le)

/-- Comparing descending factorials gives a strict binomial-factorial product
bound without using natural-number division. -/
theorem factorial_mul_choose_mul_factorial_sub_lt_factorial
    {n m l : ℕ} (hnm : n < m) (hl : 0 < l) (hln : l ≤ n) :
    l.factorial * n.choose l * (m - l).factorial < m.factorial := by
  have h := Nat.mul_lt_mul_of_pos_left
    (descFactorial_lt_descFactorial_of_lt_of_pos hnm hl hln) (factorial_pos (m - l))
  rw [factorial_mul_descFactorial (hln.trans hnm.le), descFactorial_eq_factorial_mul_choose] at h
  rwa [mul_comm] at h

end Nat
