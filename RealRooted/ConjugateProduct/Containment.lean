/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Linear and quadratic containment in the closed unit disk

The coefficient predicates in `dominance::compile::{linear,quadratic}_unit_disk_formulas`,
requested in https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
We retain the code normalization δ = |α|² - |γ|² and ℓ = conj(α)β - γ conj(β),
including the singular self-inversive branch.
-/

public section

open scoped ComplexConjugate

namespace Polynomial

/-- The linear closed-unit-disk predicate used by the quotient compiler. -/
theorem linear_closedDisk_iff {α γ : ℂ} (hα : α ≠ 0) :
    (∀ z : ℂ, α * z + γ = 0 → ‖z‖ ≤ 1) ↔ 0 ≤ ‖α‖ ^ 2 - ‖γ‖ ^ 2 := by
  have hr (z : ℂ) : α * z + γ = 0 ↔ z = -γ / α := by
    rw [eq_div_iff hα]
    constructor <;> intro h <;> linear_combination h
  simp only [hr, forall_eq, norm_div, norm_neg]
  rw [div_le_one₀ (norm_pos_iff.mpr hα)]
  constructor <;> intro h <;> nlinarith [norm_nonneg α, norm_nonneg γ]

/-- The linear boundary predicate is equality in the same coefficient difference. -/
theorem linear_closedDisk_boundary_iff {α γ : ℂ} (hα : α ≠ 0) :
    ((∀ z : ℂ, α * z + γ = 0 → ‖z‖ ≤ 1) ∧
      ∃ z : ℂ, α * z + γ = 0 ∧ ‖z‖ = 1) ↔ ‖α‖ ^ 2 - ‖γ‖ ^ 2 = 0 := by
  have hr (z : ℂ) : α * z + γ = 0 ↔ z = -γ / α := by
    rw [eq_div_iff hα]
    constructor <;> intro h <;> linear_combination h
  simp only [hr, forall_eq, exists_eq_left, norm_div, norm_neg]
  rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr hα)]
  constructor
  · rintro ⟨_, h⟩
    rw [h]
    ring
  · intro h
    have he : ‖γ‖ = ‖α‖ := by nlinarith [norm_nonneg α, norm_nonneg γ]
    exact ⟨by rw [he, div_self (norm_ne_zero_iff.mpr hα)], he⟩

private theorem disk_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 + d ^ 2 = a * b) :
    (a ≤ 1 ∧ b ≤ 1) ↔
      (a * b ≤ 1 ∧ 0 ≤ (1 - a) * (1 - b) * (1 + a * b - 2 * c) ∧
        (a * b < 1 ∨ a + b + 2 * c ≤ 4)) := by
  have hK : 0 ≤ 1 + a * b - 2 * c := by
    nlinarith [sq_nonneg (c - 1), sq_nonneg d]
  constructor
  · rintro ⟨ha1, hb1⟩
    have hab : a * b ≤ 1 :=
      (mul_le_mul_of_nonneg_right ha1 hb).trans (by simpa only [one_mul] using hb1)
    refine ⟨hab, mul_nonneg (mul_nonneg (by linarith) (by linarith)) hK, ?_⟩
    by_cases hab : a * b < 1
    · exact Or.inl hab
    · right
      have hc1 : c ≤ 1 := by nlinarith [sq_nonneg d, sq_nonneg (c - 1)]
      linarith
  · rintro ⟨hab, he, hg⟩
    have bound (a b : ℝ) (ha : 0 ≤ a)
        (hc : c ^ 2 + d ^ 2 = a * b) (hab : a * b ≤ 1)
        (he : 0 ≤ (1 - a) * (1 - b) * (1 + a * b - 2 * c))
        (hg : a * b < 1 ∨ a + b + 2 * c ≤ 4) : a ≤ 1 := by
      by_contra ha1
      have ha1 : 1 < a := lt_of_not_ge ha1
      have hb1 : b < 1 := by
        by_contra hb1
        have := mul_le_mul_of_nonneg_left (le_of_not_gt hb1) ha
        nlinarith
      have hneg : (1 - a) * (1 - b) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hKle : 1 + a * b - 2 * c ≤ 0 := by
        by_contra h
        have := mul_neg_of_neg_of_pos hneg (lt_of_not_ge h)
        linarith
      have hc1 : c = 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg d]
      have hab1 : a * b = 1 := by nlinarith [sq_nonneg d]
      have hs : a + b ≤ 2 := by rcases hg with h | h <;> linarith
      have := mul_le_mul_of_nonneg_left hs ha
      nlinarith [sq_nonneg (a - 1)]
    exact ⟨bound a b ha hc hab he hg,
      bound b a hb (by nlinarith) (by nlinarith) (by nlinarith [he])
        (by
          rcases hg with h | h
          · exact Or.inl (by nlinarith)
          · exact Or.inr (by linarith))⟩

/-- The closed-unit-disk test for two roots, including the self-inversive case. -/
theorem normSq_disk_pair (u v : ℂ) :
    (Complex.normSq u ≤ 1 ∧ Complex.normSq v ≤ 1) ↔
      (0 ≤ 1 - Complex.normSq (u * v) ∧
        Complex.normSq (u + v - u * v * conj (u + v)) ≤
          (1 - Complex.normSq (u * v)) ^ 2 ∧
        (0 < 1 - Complex.normSq (u * v) ∨ Complex.normSq (u + v) ≤ 4)) := by
  have hc : (u * conj v).re ^ 2 + (u * conj v).im ^ 2 =
      Complex.normSq u * Complex.normSq v := by
    calc
      _ = Complex.normSq (u * conj v) := by simp only [Complex.normSq_apply, pow_two]
      _ = _ := by rw [map_mul, Complex.normSq_conj]
  have he := disk_pair (Complex.normSq_nonneg u) (Complex.normSq_nonneg v) hc
  have hsub : Complex.normSq (1 - u * conj v) =
      1 + Complex.normSq u * Complex.normSq v - 2 * (u * conj v).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have hadd : Complex.normSq (u + v) =
      Complex.normSq u + Complex.normSq v + 2 * (u * conj v).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [he, ← hsub, ← hadd, ← map_mul]
  have hid : (1 - Complex.normSq (u * v)) ^ 2 -
      Complex.normSq (u + v - u * v * conj (u + v)) =
      (1 - Complex.normSq u) * (1 - Complex.normSq v) *
        Complex.normSq (1 - u * conj v) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  constructor <;> rintro ⟨h, hzero, hg⟩
  · exact ⟨by linarith, by linarith, hg.imp (by intro h; linarith) id⟩
  · exact ⟨by linarith, by linarith, hg.imp (by intro h; linarith) id⟩

/-- A nonzero leading coefficient gives two complex roots with their exact Vieta relations. -/
theorem exists_quadratic_factorization {α β γ : ℂ} (hα : α ≠ 0) :
    ∃ u v : ℂ, β = -α * (u + v) ∧ γ = α * (u * v) ∧
      ∀ z : ℂ, α * z ^ 2 + β * z + γ = 0 ↔ z = u ∨ z = v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (discrim α β γ)
  let u := (-β + s) / (2 * α)
  let v := (-β - s) / (2 * α)
  have hb : β = -α * (u + v) := by dsimp [u, v]; field_simp; ring
  have hg : γ = α * (u * v) := by
    calc
      γ = (β ^ 2 - s * s) / (4 * α) := by
        apply (eq_div_iff (mul_ne_zero (by norm_num) hα)).mpr
        dsimp [discrim] at hs
        linear_combination -hs
      _ = _ := by dsimp [u, v]; field_simp; ring
  exact ⟨u, v, hb, hg, fun z => by
    simpa only [pow_two] using quadratic_eq_zero_iff hα hs z⟩

/-- A quadratic has all its roots in the closed unit disk exactly when the code's
three coefficient inequalities hold. No boundary-root assumption is imposed. -/
theorem quadratic_closedDisk_iff {α β γ : ℂ} (hα : α ≠ 0) :
    (∀ z : ℂ, α * z ^ 2 + β * z + γ = 0 → ‖z‖ ≤ 1) ↔
    0 ≤ ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∧
      ‖conj α * β - γ * conj β‖ ^ 2 ≤ (‖α‖ ^ 2 - ‖γ‖ ^ 2) ^ 2 ∧
      (0 < ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∨ ‖β‖ ^ 2 ≤ 4 * ‖α‖ ^ 2) := by
  obtain ⟨u, v, rfl, rfl, hroots⟩ := exists_quadratic_factorization hα (β := β) (γ := γ)
  have hA : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα
  have hpair := normSq_disk_pair u v
  have hn (z : ℂ) : ‖z‖ ≤ 1 ↔ Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hr : (∀ z : ℂ, α * z ^ 2 + -α * (u + v) * z + α * (u * v) = 0 →
        ‖z‖ ≤ 1) ↔ Complex.normSq u ≤ 1 ∧ Complex.normSq v ≤ 1 := by
    simp only [hroots, forall_eq_or_imp, forall_eq, hn]
  rw [hr, hpair]
  simp only [Complex.sq_norm]
  have hell : conj α * (-α * (u + v)) - α * (u * v) * conj (-α * (u + v)) =
      -(Complex.normSq α : ℂ) * (u + v - u * v * conj (u + v)) := by
    rw [← Complex.mul_conj α]
    simp only [map_neg, map_mul]
    ring
  rw [hell]
  simp only [map_mul, Complex.normSq_neg, Complex.normSq_ofReal, ← pow_two]
  have hδ : Complex.normSq α - Complex.normSq α * (Complex.normSq u * Complex.normSq v) =
      Complex.normSq α * (1 - Complex.normSq u * Complex.normSq v) := by
    ring
  rw [hδ, mul_pow]
  constructor <;> rintro ⟨hd, heq, hg⟩
  · refine ⟨mul_nonneg hA.le hd, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left heq (sq_nonneg _)
    · rcases hg with hg | hg
      · exact Or.inl (mul_pos hA hg)
      · exact Or.inr (by nlinarith [mul_nonneg hA.le (by linarith :
          0 ≤ 4 - Complex.normSq (u + v))])
  · refine ⟨(mul_nonneg_iff_of_pos_left hA).mp hd, ?_, ?_⟩
    · exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hA)).mp heq
    · rcases hg with hg | hg
      · exact Or.inl ((mul_pos_iff_of_pos_left hA).mp hg)
      · exact Or.inr (by nlinarith)

end Polynomial
