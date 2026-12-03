/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Cubic
public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vieta description of a dominant cubic tie

Section 6 of https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654.
Two distinct roots determine the third root and both variable coefficients.
The repeated-root theorem makes this an exact description of dominance failure
at a nonreal parameter.
-/

public section

namespace Polynomial

/-- Its degree does not drop at any parameter. -/
theorem natDegree_constantTermCubic (α β γ : ℝ) (x : ℂ) :
    (constantTermCubic α β γ x).natDegree = 3 := by
  simpa only [constantTermCubic, C_1, one_mul] using
    (natDegree_cubic (R := ℂ) (a := 1) (b := (α : ℂ)) (c := (β : ℂ))
      (d := (γ : ℂ) - x) one_ne_zero)

/-- The constant-term pencil is always monic. -/
theorem monic_constantTermCubic (α β γ : ℝ) (x : ℂ) :
    (constantTermCubic α β γ x).Monic := by
  change (constantTermCubic α β γ x).leadingCoeff = 1
  rw [leadingCoeff, natDegree_constantTermCubic]
  norm_num [constantTermCubic]

/-- Two distinct roots of the pencil give its two Vieta identities. -/
theorem constantTermCubic_vieta {α β γ : ℝ} {x a b : ℂ} (hab : a ≠ b)
    (ha : (constantTermCubic α β γ x).IsRoot a)
    (hb : (constantTermCubic α β γ x).IsRoot b) :
    (β : ℂ) = a * b - ((α : ℂ) + a + b) * (a + b) ∧
      x = (γ : ℂ) - a * b * ((α : ℂ) + a + b) := by
  simp only [IsRoot, constantTermCubic, eval_add, eval_pow, eval_X, eval_mul, eval_C] at ha hb
  have he : (a - b) * (a ^ 2 + a * b + b ^ 2 + (α : ℂ) * (a + b) + β) = 0 := by
    linear_combination ha - hb
  have hs := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab)
  constructor
  · linear_combination hs
  · linear_combination -ha + a * hs

/-- Conversely the two Vieta identities give the complete factorization. -/
theorem constantTermCubic_eq_mul_of_vieta {α β γ : ℝ} {x a b : ℂ}
    (hβ : (β : ℂ) = a * b - ((α : ℂ) + a + b) * (a + b))
    (hx : x = (γ : ℂ) - a * b * ((α : ℂ) + a + b)) :
    constantTermCubic α β γ x =
      (X - C a) * (X - C b) * (X - C (-((α : ℂ) + a + b))) := by
  rw [constantTermCubic, hβ, hx]
  simp only [map_sub, map_mul, map_add, map_neg]
  ring

/-- At nonreal parameters a failure of unique simple dominance is exactly a
Vieta pair of distinct equal-modulus roots dominating the third root. -/
theorem constantTermCubic_not_hasUniqueSimpleDominantRoot_iff_vieta
    {α β γ : ℝ} {x : ℂ} (hx : x.im ≠ 0) :
    ¬(constantTermCubic α β γ x).HasUniqueSimpleDominantRoot ↔
      ∃ a b : ℂ, a ≠ b ∧ ‖a‖ = ‖b‖ ∧
        (β : ℂ) = a * b - ((α : ℂ) + a + b) * (a + b) ∧
        x = (γ : ℂ) - a * b * ((α : ℂ) + a + b) ∧
        ‖(α : ℂ) + a + b‖ ≤ ‖a‖ := by
  have hp := (monic_constantTermCubic α β γ x).ne_zero
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, hab⟩ :=
      (constantTermCubic_not_hasUniqueSimpleDominantRoot_iff hx).mp hf
    obtain ⟨ha, han⟩ := mem_dominantRoots.mp ha
    obtain ⟨hb, hbn⟩ := mem_dominantRoots.mp hb
    obtain ⟨hβ, he⟩ := constantTermCubic_vieta hab ((mem_roots hp).mp ha)
      ((mem_roots hp).mp hb)
    refine ⟨a, b, hab, han.trans hbn.symm, hβ, he, ?_⟩
    have hc : (constantTermCubic α β γ x).IsRoot (-((α : ℂ) + a + b)) := by
      rw [IsRoot, constantTermCubic_eq_mul_of_vieta hβ he]
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
    have := norm_le_rootRadius ((mem_roots hp).mpr hc)
    rwa [norm_neg, ← han] at this
  · rintro ⟨a, b, hab, hn, hβ, he, hc⟩
    have hf := constantTermCubic_eq_mul_of_vieta hβ he
    have ha : a ∈ (constantTermCubic α β γ x).roots := by
      apply (mem_roots hp).mpr
      rw [IsRoot, hf]
      simp
    have hb : b ∈ (constantTermCubic α β γ x).roots := by
      apply (mem_roots hp).mpr
      rw [IsRoot, hf]
      simp
    rintro ⟨z, hz, _, hu⟩
    have hz' := (mem_roots hp).mp hz
    rw [IsRoot, hf] at hz'
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hz'
    rcases hz' with (rfl | rfl) | rfl
    · have := hu b hb hab.symm
      linarith
    · have := hu a ha hab
      linarith
    · by_cases haz : a = -((α : ℂ) + a + b)
      · have := hu b hb (by intro h; exact hab (haz.trans h.symm))
        rw [← haz] at this
        linarith
      · have := hu a ha haz
        rw [norm_neg] at this
        linarith

end Polynomial
