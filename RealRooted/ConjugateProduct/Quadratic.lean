/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Quadratic roots on the boundary of the unit disk

The quadratic coefficient criterion in Section 5 of the implementation note
https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654,
requested in https://github.com/PerAlexandersson/RealRooted/issues/2708.
The singular branch is included, as are repeated roots and zero constant terms.
-/

public section

open scoped ComplexConjugate

namespace Polynomial

private theorem disk_boundary_pair {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ^ 2 + d ^ 2 = a * b) :
    (a ≤ 1 ∧ b ≤ 1 ∧ (a = 1 ∨ b = 1)) ↔
      (a * b ≤ 1 ∧ (1 - a) * (1 - b) * (1 + a * b - 2 * c) = 0 ∧
        (a * b < 1 ∨ a + b + 2 * c ≤ 4)) := by
  constructor
  · rintro ⟨ha1, hb1, h⟩
    refine ⟨(mul_le_mul_of_nonneg_right ha1 hb).trans (by simpa only [one_mul] using hb1), ?_, ?_⟩
    · rcases h with rfl | rfl <;> ring
    · by_cases hab : a * b < 1
      · exact Or.inl hab
      · right
        have hle : a * b ≤ 1 :=
          (mul_le_mul_of_nonneg_right ha1 hb).trans (by simpa only [one_mul] using hb1)
        have hab : a * b = 1 := le_antisymm hle (le_of_not_gt hab)
        have hc1 : c ≤ 1 := by nlinarith [sq_nonneg d]
        linarith
  · rintro ⟨hab, he, hg⟩
    rcases mul_eq_zero.mp he with he | he
    · rcases mul_eq_zero.mp he with he | he
      · have ha1 : a = 1 := by linarith
        exact ⟨ha1.le, by simpa only [ha1, one_mul] using hab, Or.inl ha1⟩
      · have hb1 : b = 1 := by linarith
        exact ⟨by simpa only [hb1, mul_one] using hab, hb1.le, Or.inr hb1⟩
    · have hc1 : c = 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg d]
      have hab1 : a * b = 1 := by linarith
      have hs : a + b ≤ 2 := by rcases hg with hg | hg <;> linarith
      have ha1 : a = 1 := by
        have := mul_le_mul_of_nonneg_left hs ha
        nlinarith [sq_nonneg (a - 1)]
      have hb1 : b = 1 := by simpa only [ha1, one_mul] using hab1
      exact ⟨ha1.le, hb1.le, Or.inl ha1⟩

private theorem normSq_schur_pair (u v : ℂ) :
    (1 - Complex.normSq (u * v)) ^ 2 -
        Complex.normSq (u + v - u * v * conj (u + v)) =
      (1 - Complex.normSq u) * (1 - Complex.normSq v) *
        Complex.normSq (1 - u * conj v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

/-- The unit-disk boundary test in terms of the two roots, including the singular case. -/
theorem normSq_disk_boundary_pair (u v : ℂ) :
    (Complex.normSq u ≤ 1 ∧ Complex.normSq v ≤ 1 ∧
      (Complex.normSq u = 1 ∨ Complex.normSq v = 1)) ↔
      (0 ≤ 1 - Complex.normSq (u * v) ∧
        (1 - Complex.normSq (u * v)) ^ 2 =
          Complex.normSq (u + v - u * v * conj (u + v)) ∧
        (0 < 1 - Complex.normSq (u * v) ∨ Complex.normSq (u + v) ≤ 4)) := by
  have hc : (u * conj v).re ^ 2 + (u * conj v).im ^ 2 =
      Complex.normSq u * Complex.normSq v := by
    calc
      _ = Complex.normSq (u * conj v) := by simp only [Complex.normSq_apply, pow_two]
      _ = _ := by rw [map_mul, Complex.normSq_conj]
  have he := disk_boundary_pair (Complex.normSq_nonneg u) (Complex.normSq_nonneg v) hc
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
  rw [he]
  rw [← hsub, ← hadd, ← map_mul]
  have hid := normSq_schur_pair u v
  constructor <;> rintro ⟨h, hzero, hg⟩
  · exact ⟨by linarith, by linarith, hg.imp (by intro h; linarith) id⟩
  · exact ⟨by linarith, by linarith, hg.imp (by intro h; linarith) id⟩

private theorem quadratic_factorization {α β γ : ℂ} (hα : α ≠ 0) :
    ∃ u v : ℂ, β = -α * (u + v) ∧ γ = α * (u * v) ∧
      ∀ z : ℂ, α * z ^ 2 + β * z + γ = 0 ↔ z = u ∨ z = v := by
  let p : ℂ[X] := C α * X ^ 2 + C β * X + C γ
  have hd : p.natDegree = 2 := natDegree_quadratic hα
  have hc : p.roots.card = 2 := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd
  obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.mp hc
  have hp := (IsAlgClosed.splits p).eq_prod_roots
  rw [huv] at hp
  have hl : p.leadingCoeff = α := leadingCoeff_quadratic hα
  rw [hl] at hp
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hp
  have hg := congrArg (fun q : ℂ[X] => q.eval 0) hp
  have hb := congrArg (fun q : ℂ[X] => q.eval 1) hp
  norm_num [p] at hb hg
  refine ⟨u, v, ?_, ?_, ?_⟩
  · linear_combination hb - hg
  · linear_combination hg
  · intro z
    have he := congrArg (fun q : ℂ[X] => q.eval z) hp
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at he
    rw [he, mul_eq_zero, or_iff_right hα, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- A complex quadratic has all its roots in the closed unit disk, with a root on
its boundary, exactly when the three coefficient conditions hold. The final
condition includes the singular case and repeated boundary roots. -/
theorem quadratic_closedDisk_boundary_iff {α β γ : ℂ} (hα : α ≠ 0) :
    ((∀ z : ℂ, α * z ^ 2 + β * z + γ = 0 → ‖z‖ ≤ 1) ∧
      ∃ z : ℂ, α * z ^ 2 + β * z + γ = 0 ∧ ‖z‖ = 1) ↔
    0 ≤ ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∧
      (‖α‖ ^ 2 - ‖γ‖ ^ 2) ^ 2 = ‖conj α * β - γ * conj β‖ ^ 2 ∧
      (0 < ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∨ ‖β‖ ^ 2 ≤ 4 * ‖α‖ ^ 2) := by
  obtain ⟨u, v, rfl, rfl, hroots⟩ := quadratic_factorization hα (β := β) (γ := γ)
  have hA : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα
  have hpair := normSq_disk_boundary_pair u v
  have hn (z : ℂ) : ‖z‖ ≤ 1 ↔ Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have he (z : ℂ) : ‖z‖ = 1 ↔ Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hr : ((∀ z : ℂ, α * z ^ 2 + -α * (u + v) * z + α * (u * v) = 0 →
        ‖z‖ ≤ 1) ∧ ∃ z : ℂ, α * z ^ 2 + -α * (u + v) * z + α * (u * v) = 0 ∧
        ‖z‖ = 1) ↔
      Complex.normSq u ≤ 1 ∧ Complex.normSq v ≤ 1 ∧
        (Complex.normSq u = 1 ∨ Complex.normSq v = 1) := by
    simp only [hroots, forall_eq_or_imp, exists_eq_or_imp, forall_eq, exists_eq_left, hn, he]
    tauto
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
    · exact congrArg (fun x : ℝ => Complex.normSq α ^ 2 * x) heq
    · rcases hg with hg | hg
      · exact Or.inl (mul_pos hA hg)
      · exact Or.inr (by nlinarith [mul_nonneg hA.le (by linarith :
          0 ≤ 4 - Complex.normSq (u + v))])
  · refine ⟨(mul_nonneg_iff_of_pos_left hA).mp hd, ?_, ?_⟩
    · exact mul_left_cancel₀ (pow_ne_zero 2 hA.ne') heq
    · rcases hg with hg | hg
      · exact Or.inl ((mul_pos_iff_of_pos_left hA).mp hg)
      · exact Or.inr (by nlinarith)

end Polynomial
