/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Cubic
public import RealRooted.ConjugateProduct.Multiplicity
import RealRooted.ConjugateProduct.CubicVieta
import RealRooted.ConjugateProduct.CubicGeometry
import RealRooted.ConjugateProduct.CubicParameters
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constant-term cubic coefficient classification

Section 6 of https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654,
requested in https://github.com/PerAlexandersson/RealRooted/issues/2708.
The Vieta argument includes both endpoints, the zero quadratic coefficient,
and nonreal specializations with repeated subdominant roots.
-/

public section

namespace Polynomial

private theorem cubic_tie_coefficients {α β γ : ℝ} {x : ℂ} (hx : x.im ≠ 0)
    (hf : ¬(constantTermCubic α β γ x).HasUniqueSimpleDominantRoot) :
    β < -α ^ 2 ∨ (α ≠ 0 ∧ α ^ 2 / 3 < β) ∨ (α = 0 ∧ β = 0) := by
  obtain ⟨a, b, hab, hn, hβ, he, hc⟩ :=
    (constantTermCubic_not_hasUniqueSimpleDominantRoot_iff_vieta hx).mp hf
  let s := a + b
  have hβs : (β : ℂ) = a * b - ((α : ℂ) + s) * s := by
    simpa only [s, add_assoc] using hβ
  have hes : x = (γ : ℂ) - a * b * ((α : ℂ) + s) := by
    simpa only [s, add_assoc] using he
  have hsi : s.im ≠ 0 := by
    intro hsi
    apply hx
    have hb := congrArg Complex.im hβs
    have hx' := congrArg Complex.im hes
    simp only [Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, hsi, mul_zero, add_zero,
      zero_mul] at hb hx'
    have hpim : a.re * b.im + a.im * b.re = 0 := by linarith
    rw [hpim] at hx'
    simpa only [zero_mul, zero_add, sub_self] using hx'
  have hs : s ≠ 0 := by intro hs; exact hsi (by rw [hs]; rfl)
  let k := Complex.normSq a / Complex.normSq s
  let q := k - 1
  have hk : (1 / 4 : ℝ) < k := Complex.one_div_four_lt_normSq_div hn hab hs
  have hp : a * b = (k : ℂ) * s ^ 2 := Complex.mul_eq_normSq_div_mul_sq hn hs
  have hβ' : (β : ℂ) = (q : ℂ) * s ^ 2 - (α : ℂ) * s := by
    rw [hβs, hp]
    dsimp [q]
    push_cast
    ring
  have hreal := congrArg Complex.re hβ'
  have him := congrArg Complex.im hβ'
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im,
    Complex.sub_im, Complex.mul_im, pow_two, zero_mul, sub_zero] at hreal him
  have hu : 2 * q * s.re = α := by
    have hz : s.im * (2 * q * s.re - α) = 0 := by nlinarith [him]
    have := (mul_eq_zero.mp hz).resolve_left hsi
    linarith
  have hb : q * (s.re ^ 2 + s.im ^ 2) = -β := by
    linear_combination hreal + s.re * hu
  by_cases hq : q = 0
  · right; right
    rw [hq, mul_zero, zero_mul] at hu
    rw [hq, zero_mul] at hb
    exact ⟨hu.symm, by linarith⟩
  · have hnorm : Complex.normSq a = k * Complex.normSq s := by
      dsimp [k]
      exact (div_mul_cancel₀ _ (Complex.normSq_pos.mpr hs).ne').symm
    have hgap : Complex.normSq ((α : ℂ) + s) - Complex.normSq a =
        α ^ 2 + 2 * α * s.re + β := by
      rw [hnorm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      dsimp [q] at hb
      linear_combination -hb
    have hle : α ^ 2 + 2 * α * s.re + β ≤ 0 := by
      have hc' : ‖(α : ℂ) + s‖ ≤ ‖a‖ := by simpa only [s, add_assoc] using hc
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hgap
      nlinarith [norm_nonneg ((α : ℂ) + s), norm_nonneg a]
    have hxi := congrArg Complex.im hes
    rw [hp] at hxi
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.add_re, Complex.add_im, pow_two, zero_mul,
      zero_add, sub_zero] at hxi
    have hG : α ^ 2 + 2 * α * s.re + β =
        q * (2 * α * s.re + 3 * s.re ^ 2 - s.im ^ 2) := by
      rw [← hu]
      linear_combination hb
    have hprod : q * x.im = -k * s.im * (α ^ 2 + 2 * α * s.re + β) := by
      rw [hG, hxi]
      ring
    have hg : α ^ 2 + 2 * α * s.re + β < 0 := by
      apply lt_of_le_of_ne hle
      intro hz
      rw [hz, mul_zero] at hprod
      exact hx ((mul_eq_zero.mp hprod).resolve_left hq)
    have ht := (exists_cubic_tie_parameters_iff α β).mp
      ⟨q, s.re, s.im, by dsimp [q]; linarith, hq, hsi, hu, hb, hg⟩
    exact ht.imp_right Or.inl

private theorem exists_cubic_tie_of_parameters {α β γ : ℝ}
    (h : β < -α ^ 2 ∨ (α ≠ 0 ∧ α ^ 2 / 3 < β)) :
    ∃ x : ℂ, x.im ≠ 0 ∧ ¬(constantTermCubic α β γ x).HasUniqueSimpleDominantRoot := by
  obtain ⟨q, u, v, hq, hq0, hv, hu, hb, hg⟩ :=
    (exists_cubic_tie_parameters_iff α β).mpr h
  let s : ℂ := u + v * Complex.I
  have hre : s.re = u := by simp [s]
  have him : s.im = v := by simp [s]
  have hs : s ≠ 0 := by intro hs; apply hv; rw [← him, hs]; rfl
  obtain ⟨a, b, hab, hsab, hp, hn, ha⟩ :=
    Complex.exists_equal_norm_pair (s := s) (k := q + 1) (by linarith) hs
  have hβs : (β : ℂ) = (q : ℂ) * s ^ 2 - (α : ℂ) * s := by
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_im, pow_two, hre, him]
      linear_combination hb - u * hu
    · simp only [Complex.ofReal_im, Complex.sub_im, Complex.mul_im,
        Complex.mul_re, Complex.ofReal_re, pow_two, zero_mul, hre, him]
      linear_combination -v * hu
  let x : ℂ := (γ : ℂ) - a * b * ((α : ℂ) + s)
  have hxi : x.im = -(q + 1) * v * (2 * α * u + 3 * u ^ 2 - v ^ 2) := by
    dsimp [x]
    rw [hp]
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.add_re, Complex.add_im, Complex.ofReal_add,
      Complex.ofReal_one, Complex.one_re, Complex.one_im, pow_two, zero_mul,
      zero_add, add_zero, sub_zero, hre, him]
    ring
  have hG : α ^ 2 + 2 * α * u + β = q * (2 * α * u + 3 * u ^ 2 - v ^ 2) := by
    rw [← hu]
    linear_combination hb
  have hx : x.im ≠ 0 := by
    intro hx
    have he : q * x.im = -(q + 1) * v * (α ^ 2 + 2 * α * u + β) := by
      rw [hG, hxi]
      ring
    rw [hx, mul_zero] at he
    exact (mul_ne_zero (mul_ne_zero (by linarith : -(q + 1) ≠ 0) hv) hg.ne) he.symm
  refine ⟨x, hx, (constantTermCubic_not_hasUniqueSimpleDominantRoot_iff_vieta hx).mpr
    ⟨a, b, hab, hn, ?_, ?_, ?_⟩⟩
  · simp only [add_assoc, hsab]
    rw [hp, hβs]
    push_cast
    ring
  · simp only [add_assoc, hsab]
    rfl
  · have hgap : Complex.normSq ((α : ℂ) + s) - Complex.normSq a =
        α ^ 2 + 2 * α * u + β := by
      rw [ha]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add, hre, him]
      linear_combination -hb
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hgap
    have hn0 := norm_nonneg ((α : ℂ) + s)
    have hn1 := norm_nonneg a
    have he : ‖(α : ℂ) + s‖ ≤ ‖a‖ := by nlinarith
    simpa only [add_assoc, hsab] using he

private theorem exists_cubic_tie_zero (γ : ℝ) :
    ∃ x : ℂ, x.im ≠ 0 ∧ ¬(constantTermCubic 0 0 γ x).HasUniqueSimpleDominantRoot := by
  obtain ⟨a, b, hab, hs, hp, hn, ha⟩ :=
    Complex.exists_equal_norm_pair (s := Complex.I) (k := 1) (by norm_num) Complex.I_ne_zero
  let x : ℂ := (γ : ℂ) + Complex.I
  have hx : x.im ≠ 0 := by simp [x]
  refine ⟨x, hx, (constantTermCubic_not_hasUniqueSimpleDominantRoot_iff_vieta hx).mpr
    ⟨a, b, hab, hn, ?_, ?_, ?_⟩⟩
  · simp only [Complex.ofReal_zero, zero_add, hs, hp, Complex.ofReal_one, one_mul]
    ring
  · simp only [Complex.ofReal_zero, zero_add, hs, hp, Complex.ofReal_one, one_mul,
      Complex.I_sq]
    dsimp [x]
    ring
  · have he : ‖a‖ = ‖Complex.I‖ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at ha
      nlinarith [norm_nonneg a, norm_nonneg Complex.I]
    simp only [Complex.ofReal_zero, zero_add, hs, he, le_refl]

/-- Every nonreal specialization of the constant-term cubic has a unique
simple dominant root exactly in the stated closed coefficient region. -/
theorem constantTermCubic_hasUniqueSimpleDominantRoot_iff (α β γ : ℝ) :
    (∀ x : ℂ, x.im ≠ 0 → (constantTermCubic α β γ x).HasUniqueSimpleDominantRoot) ↔
      (α ≠ 0 ∧ -α ^ 2 ≤ β ∧ β ≤ α ^ 2 / 3) ∨ (α = 0 ∧ 0 < β) := by
  constructor
  · intro h
    have h₁ : ¬(β < -α ^ 2 ∨ (α ≠ 0 ∧ α ^ 2 / 3 < β)) := by
      intro he
      obtain ⟨x, hx, hf⟩ := exists_cubic_tie_of_parameters (γ := γ) he
      exact hf (h x hx)
    have h₂ : ¬(α = 0 ∧ β = 0) := by
      rintro ⟨rfl, rfl⟩
      obtain ⟨x, hx, hf⟩ := exists_cubic_tie_zero γ
      exact hf (h x hx)
    by_cases hα : α = 0
    · right
      refine ⟨hα, ?_⟩
      simp only [hα, ne_eq, not_true_eq_false, zero_pow, OfNat.ofNat_ne_zero,
        not_false_eq_true, neg_zero, false_and, or_false] at h₁
      have hβ : β ≠ 0 := fun hb => h₂ ⟨hα, hb⟩
      exact lt_of_le_of_ne (le_of_not_gt h₁) (Ne.symm hβ)
    · left
      exact ⟨hα, le_of_not_gt (fun hβ => h₁ (Or.inl hβ)),
        le_of_not_gt (fun hβ => h₁ (Or.inr ⟨hα, hβ⟩))⟩
  · intro h x hx
    by_contra hf
    rcases cubic_tie_coefficients hx hf with hβ | ⟨hα, hβ⟩ | ⟨hα, hβ⟩
    · rcases h with ⟨_, hl, _⟩ | ⟨rfl, hl⟩ <;> nlinarith
    · rcases h with ⟨_, _, hr⟩ | ⟨he, _⟩
      · linarith
      · exact hα he
    · rcases h with ⟨hn, _, _⟩ | ⟨_, hp⟩
      · exact hn hα
      · linarith

end Polynomial
