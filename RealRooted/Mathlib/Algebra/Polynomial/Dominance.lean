/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Root exclusion from coefficient dominance

Upstream-shaped coefficient estimates which rule out a negative real root when
one coefficient term dominates all the others at a positive evaluation point.
-/

public section

open Finset

namespace Polynomial

/-- If one term strictly exceeds the sum of the absolute values of the others,
the polynomial does not vanish at the corresponding negative point. -/
theorem eval_neg_ne_zero_of_abs_coeff_term_dominates {p : ℝ[X]} {s : ℝ} (hs : 0 < s)
    {j N : ℕ} (hdegree : p.natDegree < N) (hindex : j < N)
    (hdominates :
      ∑ k ∈ (range N).erase j, |p.coeff k| * s ^ k < |p.coeff j| * s ^ j) :
    p.eval (-s) ≠ 0 := by
  intro hzero
  rw [Polynomial.eval_eq_sum_range' hdegree,
    ← Finset.add_sum_erase _ _ (mem_range.mpr hindex)] at hzero
  have key (k : ℕ) : |p.coeff k * (-s) ^ k| = |p.coeff k| * s ^ k := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos hs]
  have habs := Finset.abs_sum_le_sum_abs (fun k => p.coeff k * (-s) ^ k) ((range N).erase j)
  have h := congrArg abs (eq_neg_of_add_eq_zero_left hzero)
  simp only [abs_neg, key] at h habs
  linarith

/-- If a polynomial is nonzero at every negative point in an interval, no root
lies in the corresponding negative interval. -/
theorem no_root_in_neg_interval_of_eval_ne_zero {p : ℝ[X]} {s₁ s₂ : ℝ}
    (h : ∀ s, s₁ ≤ s → s ≤ s₂ → p.eval (-s) ≠ 0) :
    ∀ ξ ∈ p.roots, ¬ (-s₂ ≤ ξ ∧ ξ ≤ -s₁) := by
  intro ξ hξ ⟨hleft, hright⟩
  have hroot : p.eval ξ = 0 := Polynomial.isRoot_of_mem_roots hξ
  have hrewrite : ξ = -(-ξ) := by ring
  refine h (-ξ) (by linarith) (by linarith) ?_
  rwa [← hrewrite]

end Polynomial
