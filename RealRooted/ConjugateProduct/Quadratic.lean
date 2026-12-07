/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import RealRooted.ConjugateProduct.Containment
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
  constructor
  · rintro ⟨hu, hv, hboundary⟩
    obtain ⟨h0, _, h2⟩ := (normSq_disk_pair u v).mp ⟨hu, hv⟩
    refine ⟨h0, ?_, h2⟩
    have h := normSq_schur_pair u v
    rcases hboundary with hboundary | hboundary <;>
      rw [hboundary, sub_self] at h <;> nlinarith
  · rintro ⟨h0, he, h2⟩
    obtain ⟨hu, hv⟩ := (normSq_disk_pair u v).mpr ⟨h0, he.ge, h2⟩
    refine ⟨hu, hv, ?_⟩
    have hz : (1 - Complex.normSq u) * (1 - Complex.normSq v) *
        Complex.normSq (1 - u * conj v) = 0 := by
      rw [← normSq_schur_pair, he, sub_self]
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inl (sub_eq_zero.mp hz).symm
      · exact Or.inr (sub_eq_zero.mp hz).symm
    · have hprod := congrArg Complex.normSq (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz))
      rw [Complex.normSq_one, map_mul, Complex.normSq_conj] at hprod
      have hle := mul_le_mul_of_nonneg_right hu (Complex.normSq_nonneg v)
      exact Or.inr (le_antisymm hv (by simpa only [← hprod, one_mul] using hle))

/-- A complex quadratic has all its roots in the closed unit disk, with a root on
its boundary, exactly when the three coefficient conditions hold. The final
condition includes the singular case and repeated boundary roots. -/
theorem quadratic_closedDisk_boundary_iff {α β γ : ℂ} (hα : α ≠ 0) :
    ((∀ z : ℂ, α * z ^ 2 + β * z + γ = 0 → ‖z‖ ≤ 1) ∧
      ∃ z : ℂ, α * z ^ 2 + β * z + γ = 0 ∧ ‖z‖ = 1) ↔
    0 ≤ ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∧
      (‖α‖ ^ 2 - ‖γ‖ ^ 2) ^ 2 = ‖conj α * β - γ * conj β‖ ^ 2 ∧
      (0 < ‖α‖ ^ 2 - ‖γ‖ ^ 2 ∨ ‖β‖ ^ 2 ≤ 4 * ‖α‖ ^ 2) := by
  obtain ⟨u, v, rfl, rfl, hroots⟩ := exists_quadratic_factorization hα (β := β) (γ := γ)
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
