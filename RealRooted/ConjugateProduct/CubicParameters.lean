/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real parameters for a dominant cubic tie

The open inequalities in the Vieta proof of Section 6 of
https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654.
We use the sum of the tied roots, rather than a normalized angular parameter.
The exceptional zero coefficient pair is handled separately by the cubic theorem.
-/

public section

namespace Polynomial

/-- The nonexceptional Vieta parameters exist exactly outside the closed cubic
coefficient region. The strict inequalities retain both safe boundary cases. -/
theorem exists_cubic_tie_parameters_iff (α β : ℝ) :
    (∃ q u v : ℝ, -(3 / 4 : ℝ) < q ∧ q ≠ 0 ∧ v ≠ 0 ∧
      2 * q * u = α ∧ q * (u ^ 2 + v ^ 2) = -β ∧
      α ^ 2 + 2 * α * u + β < 0) ↔
    β < -α ^ 2 ∨ (α ≠ 0 ∧ α ^ 2 / 3 < β) := by
  constructor
  · rintro ⟨q, u, v, hq, hq0, hv, rfl, hb, hg⟩
    obtain rfl : β = -(q * (u ^ 2 + v ^ 2)) := by linarith
    have hv2 := sq_pos_of_ne_zero hv
    rcases hq0.lt_or_gt with h | h
    · have hu : u ≠ 0 := by rintro rfl; nlinarith [mul_pos (neg_pos.2 h) hv2]
      refine .inr ⟨mul_ne_zero (mul_ne_zero two_ne_zero hq0) hu, ?_⟩
      nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h.le) (by linarith : 0 ≤ q + 3 / 4))
        (sq_nonneg u), mul_pos (neg_pos.2 h) hv2]
    · exact .inl (by nlinarith [mul_nonneg h.le (sq_nonneg u)])
  · have key (q : ℝ) (hq : -(3 / 4 : ℝ) < q) (hq0 : q ≠ 0) (hd : α ^ 2 + 4 * β * q < 0)
        (hg : q * (q * (α ^ 2 + β) + α ^ 2) < 0) : ∃ q u v : ℝ, -(3 / 4 : ℝ) < q ∧ q ≠ 0 ∧
          v ≠ 0 ∧ 2 * q * u = α ∧ q * (u ^ 2 + v ^ 2) = -β ∧ α ^ 2 + 2 * α * u + β < 0 := by
      have hr : 0 < -β / q - (α / (2 * q)) ^ 2 := by
        have : -β / q - (α / (2 * q)) ^ 2 = -(α ^ 2 + 4 * β * q) / (4 * q ^ 2) := by
          field_simp; ring
        rw [this]; exact div_pos (by linarith) (by positivity)
      refine ⟨q, α / (2 * q), √(-β / q - (α / (2 * q)) ^ 2), hq, hq0,
        (Real.sqrt_pos.2 hr).ne', by field_simp, ?_, ?_⟩
      · rw [Real.sq_sqrt hr.le]; field_simp; ring
      · have : α ^ 2 + 2 * α * (α / (2 * q)) + β = q * (q * (α ^ 2 + β) + α ^ 2) / q ^ 2 := by
          field_simp; ring
        rw [this]; exact div_neg_of_neg_of_pos hg (by positivity)
    rintro (hβ | ⟨hα, hβ⟩)
    · obtain ⟨q, hq⟩ := exists_gt (max (α ^ 2 / -(α ^ 2 + β)) 1)
      have hq1 : 1 < q := (le_max_right _ _).trans_lt hq
      have hb : α ^ 2 < q * -(α ^ 2 + β) :=
        (div_lt_iff₀ (by linarith)).mp ((le_max_left _ _).trans_lt hq)
      exact key q (by linarith) (by positivity) (by nlinarith [sq_nonneg α]) (by nlinarith)
    · have hA := sq_pos_of_ne_zero hα
      have hD : 0 < α ^ 2 + 5 * β := by linarith
      obtain ⟨q, hq, hq0⟩ : ∃ q, q * (α ^ 2 + 5 * β) = -2 * α ^ 2 ∧ q < 0 :=
        ⟨-2 * α ^ 2 / (α ^ 2 + 5 * β), by field_simp, div_neg_of_neg_of_pos (by linarith) hD⟩
      have h3 := mul_pos hA (by linarith : 0 < 3 * β - α ^ 2)
      exact key q (by nlinarith) hq0.ne (by nlinarith)
        (mul_neg_of_neg_of_pos hq0 (by nlinarith))

end Polynomial
