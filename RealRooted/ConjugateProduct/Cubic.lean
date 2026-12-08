/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Repeated roots in constant-term cubic pencils

The repeated-root step of the Vieta argument in Section 6 of
https://github.com/PerAlexandersson/polytool/issues/121#issuecomment-7354131654.
At a nonreal parameter a repeated root is strictly subdominant. This does not
assume that the cubic or its derivative is squarefree.
-/

@[expose] public section

namespace Polynomial

/-- The constant-term cubic pencil with real fixed coefficients. -/
noncomputable def constantTermCubic (α β γ : ℝ) (x : ℂ) : ℂ[X] :=
  X ^ 3 + C (α : ℂ) * X ^ 2 + C (β : ℂ) * X + C ((γ : ℂ) - x)

private theorem constantTermCubic_eq_mul {α β γ : ℝ} {x r : ℂ}
    (hr : (constantTermCubic α β γ x).eval r = 0)
    (hdr : (constantTermCubic α β γ x).derivative.eval r = 0) :
    constantTermCubic α β γ x =
      (X - C r) ^ 2 * (X - C (-(α : ℂ) - 2 * r)) := by
  have hd : 3 * r ^ 2 + 2 * (α : ℂ) * r + (β : ℂ) = 0 := by
    have hd := hdr
    norm_num [constantTermCubic, derivative_mul, derivative_pow] at hd
    linear_combination hd
  have he : r ^ 3 + (α : ℂ) * r ^ 2 + (β : ℂ) * r + ((γ : ℂ) - x) = 0 := by
    simpa only [constantTermCubic, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hr
  have hb : (β : ℂ) = -3 * r ^ 2 - 2 * (α : ℂ) * r := by linear_combination hd
  have hc : (γ : ℂ) - x = (α : ℂ) * r ^ 2 + 2 * r ^ 3 := by
    linear_combination he - r * hd
  rw [constantTermCubic, hb, hc]
  norm_num only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- At a nonreal parameter, a repeated root of a constant-term cubic is nonreal,
has real part `-α / 3`, and the third root has strictly larger modulus. -/
theorem constantTermCubic_repeated_root {α β γ : ℝ} {x r : ℂ} (hx : x.im ≠ 0)
    (hr : (constantTermCubic α β γ x).eval r = 0)
    (hdr : (constantTermCubic α β γ x).derivative.eval r = 0) :
    r.im ≠ 0 ∧ r.re = -α / 3 ∧
      (constantTermCubic α β γ x).IsRoot (-(α : ℂ) - 2 * r) ∧
      ‖r‖ < ‖-(α : ℂ) - 2 * r‖ := by
  have he : r ^ 3 + (α : ℂ) * r ^ 2 + (β : ℂ) * r + ((γ : ℂ) - x) = 0 := by
    simpa only [constantTermCubic, eval_add, eval_pow, eval_X, eval_mul, eval_C] using hr
  have hv : r.im ≠ 0 := by
    intro hv
    have hrreal : r = (r.re : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hv
    rw [hrreal] at he
    apply hx
    have hi := congrArg Complex.im he
    norm_num [← Complex.ofReal_pow] at hi
    exact hi
  have hd : 3 * r ^ 2 + 2 * (α : ℂ) * r + (β : ℂ) = 0 := by
    have hd := hdr
    norm_num [constantTermCubic, derivative_mul, derivative_pow] at hd
    linear_combination hd
  have hu : r.re = -α / 3 := by
    have hi := congrArg Complex.im hd
    norm_num [Complex.mul_im, Complex.mul_re, pow_two] at hi
    have hf : r.im * (6 * r.re + 2 * α) = 0 := by nlinarith [hi]
    have := (mul_eq_zero.mp hf).resolve_left hv
    linarith
  refine ⟨hv, hu, ?_, ?_⟩
  · rw [IsRoot, constantTermCubic_eq_mul hr hdr]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, mul_zero]
  · have hs : Complex.normSq (-(α : ℂ) - 2 * r) - Complex.normSq r = 3 * r.im ^ 2 := by
      norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      rw [hu]
      ring
    have hn : ‖r‖ ^ 2 < ‖-(α : ℂ) - 2 * r‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      nlinarith [sq_pos_of_ne_zero hv]
    nlinarith [norm_nonneg r, norm_nonneg (-(α : ℂ) - 2 * r)]

/-- Every dominant root of a constant-term cubic at a nonreal parameter is
simple, even when a strictly subdominant root is repeated. -/
theorem constantTermCubic_dominant_rootMultiplicity {α β γ : ℝ} {x z : ℂ}
    (hx : x.im ≠ 0) (hz : z ∈ (constantTermCubic α β γ x).dominantRoots) :
    (constantTermCubic α β γ x).rootMultiplicity z = 1 := by
  have hd : (constantTermCubic α β γ x).natDegree = 3 := by
    simpa only [constantTermCubic, C_1, one_mul] using
      (natDegree_cubic (R := ℂ) (a := 1) (b := (α : ℂ)) (c := (β : ℂ))
        (d := (γ : ℂ) - x) one_ne_zero)
  have hp : constantTermCubic α β γ x ≠ 0 := by
    intro hp
    rw [hp, natDegree_zero] at hd
    norm_num at hd
  have hz' := mem_dominantRoots.mp hz
  have hm : 0 < (constantTermCubic α β γ x).rootMultiplicity z := by
    rw [← count_roots]
    exact Multiset.count_pos.mpr hz'.1
  by_contra he
  have hr := (one_lt_rootMultiplicity_iff_isRoot hp).mp (by lia :
    1 < (constantTermCubic α β γ x).rootMultiplicity z)
  obtain ⟨_, _, hw, hnorm⟩ := constantTermCubic_repeated_root hx hr.1 hr.2
  have hle := norm_le_rootRadius ((mem_roots hp).mpr hw)
  rw [← hz'.2] at hle
  exact hnorm.not_ge hle

/-- At nonreal parameters, failure of unique simple dominance for a
constant-term cubic is exactly a tie between distinct dominant values. -/
theorem constantTermCubic_not_hasUniqueSimpleDominantRoot_iff {α β γ : ℝ} {x : ℂ}
    (hx : x.im ≠ 0) :
    ¬(constantTermCubic α β γ x).HasUniqueSimpleDominantRoot ↔
      ∃ a ∈ (constantTermCubic α β γ x).dominantRoots,
        ∃ b ∈ (constantTermCubic α β γ x).dominantRoots, a ≠ b := by
  classical
  let f := constantTermCubic α β γ x
  have hd : f.natDegree ≠ 0 := by
    have he : f.natDegree = 3 := by
      simpa only [f, constantTermCubic, C_1, one_mul] using
        (natDegree_cubic (R := ℂ) (a := 1) (b := (α : ℂ)) (c := (β : ℂ))
          (d := (γ : ℂ) - x) one_ne_zero)
    lia
  have he : f.conjugateProduct.rootMultiplicity (↑(f.rootRadius ^ 2) : ℂ) =
      f.dominantRoots.card := by
    rw [rootMultiplicity_conjugateProduct]
    calc
      _ = ∑ z ∈ f.dominantRoots, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [constantTermCubic_dominant_rootMultiplicity hx hz, one_pow]
      _ = _ := by simp
  rw [not_hasUniqueSimpleDominantRoot_iff hd, he, Finset.one_lt_card]

end Polynomial
