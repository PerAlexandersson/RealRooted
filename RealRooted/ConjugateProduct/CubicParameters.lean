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
  · rintro ⟨q, u, v, hq, hq0, hv, hu, hb, hg⟩
    have he : α ^ 2 + 4 * β * q = -4 * q ^ 2 * v ^ 2 := by
      rw [← hu]
      nlinarith [hb]
    have he0 : α ^ 2 + 4 * β * q < 0 := by
      rw [he]
      have := mul_pos (sq_pos_of_ne_zero hq0) (sq_pos_of_ne_zero hv)
      linarith
    have hG : q * (α ^ 2 + 2 * α * u + β) = q * (α ^ 2 + β) + α ^ 2 := by
      rw [← hu]
      ring
    rcases lt_or_gt_of_ne hq0 with hneg | hpos
    · right
      have hβ : 0 < β := by
        by_contra hn
        have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hn) hneg.le
        nlinarith [sq_nonneg α]
      have hα : α ≠ 0 := by
        intro hα
        simp only [hα, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_add] at hg
        linarith
      refine ⟨hα, ?_⟩
      have := mul_lt_mul_of_pos_left hq hβ
      nlinarith
    · left
      have := mul_neg_of_pos_of_neg hpos hg
      rw [hG] at this
      by_contra hn
      have := mul_nonneg hpos.le (by linarith : 0 ≤ α ^ 2 + β)
      nlinarith [sq_nonneg α]
  · intro h
    have construct (q : ℝ) (hq : -(3 / 4 : ℝ) < q) (hq0 : q ≠ 0)
        (hdisc : α ^ 2 + 4 * β * q < 0)
        (hgap : α ^ 2 + α ^ 2 / q + β < 0) :
        ∃ q u v : ℝ, -(3 / 4 : ℝ) < q ∧ q ≠ 0 ∧ v ≠ 0 ∧
          2 * q * u = α ∧ q * (u ^ 2 + v ^ 2) = -β ∧
          α ^ 2 + 2 * α * u + β < 0 := by
      let u := α / (2 * q)
      have hu : 2 * q * u = α := by dsimp [u]; field_simp
      have hu2 : 4 * q ^ 2 * u ^ 2 = α ^ 2 := by rw [← hu]; ring
      have hrad : 0 < -β / q - u ^ 2 := by
        have hscale : 4 * q ^ 2 * (-β / q - u ^ 2) = -(α ^ 2 + 4 * β * q) := by
          field_simp
          nlinarith [hu2]
        exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4 * q ^ 2)).mp
          (by rw [hscale]; linarith)
      let v := Real.sqrt (-β / q - u ^ 2)
      have hv : v ^ 2 = -β / q - u ^ 2 := Real.sq_sqrt hrad.le
      have hqv : q * (u ^ 2 + v ^ 2) = -β := by rw [hv]; field_simp; ring
      refine ⟨q, u, v, hq, hq0, (Real.sqrt_pos.mpr hrad).ne', hu, hqv, ?_⟩
      have heu : 2 * α * u = α ^ 2 / q := by dsimp [u]; field_simp
      rwa [heu]
    rcases h with hβ | ⟨hα, hβ⟩
    · have hden : 0 < -(α ^ 2 + β) := by linarith
      obtain ⟨q, hq⟩ := exists_gt (max (α ^ 2 / -(α ^ 2 + β)) 1)
      have hq1 : 1 < q := (le_max_right _ _).trans_lt hq
      have hq0 : 0 < q := by linarith
      have hbound : α ^ 2 < q * -(α ^ 2 + β) :=
        (div_lt_iff₀ hden).mp ((le_max_left _ _).trans_lt hq)
      refine construct q (by linarith) hq0.ne' ?_ ?_
      · have := mul_lt_mul_of_neg_left hq1 (by nlinarith [sq_nonneg α] : β < 0)
        nlinarith [sq_nonneg α]
      · apply (mul_lt_mul_iff_left₀ hq0).mp
        rw [zero_mul]
        have hid : (α ^ 2 + α ^ 2 / q + β) * q = q * (α ^ 2 + β) + α ^ 2 := by
          field_simp
          ring
        rw [hid]
        linarith
    · have hA : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have hB : 0 < β := by linarith
      have hAB : 0 < α ^ 2 + β := by linarith
      have hl₁ : α ^ 2 / (4 * β) < (3 / 4 : ℝ) := by
        apply (div_lt_iff₀ (by positivity : 0 < 4 * β)).mpr
        linarith
      have hl₂ : α ^ 2 / (4 * β) < α ^ 2 / (α ^ 2 + β) := by
        apply (div_lt_div_iff₀ (by positivity : 0 < 4 * β) hAB).mpr
        nlinarith
      obtain ⟨t, hlt, htr⟩ := exists_between (lt_min hl₁ hl₂)
      have ht0 : 0 < t := (div_pos hA (by positivity)).trans hlt
      have ht₁ := (lt_min_iff.mp htr).1
      have ht₂ := (lt_min_iff.mp htr).2
      have hdisc : α ^ 2 < t * (4 * β) :=
        (div_lt_iff₀ (by positivity : 0 < 4 * β)).mp hlt
      have hgap : t * (α ^ 2 + β) < α ^ 2 := (lt_div_iff₀ hAB).mp ht₂
      apply construct (-t) (by linarith) (neg_ne_zero.mpr ht0.ne') (by linarith)
      apply (mul_lt_mul_iff_left₀ ht0).mp
      rw [zero_mul]
      have hid : (α ^ 2 + α ^ 2 / -t + β) * t = t * (α ^ 2 + β) - α ^ 2 := by
        field_simp
        ring
      rw [hid]
      linarith

end Polynomial
