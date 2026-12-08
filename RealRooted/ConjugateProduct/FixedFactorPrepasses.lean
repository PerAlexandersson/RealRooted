/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.ConjugateProduct.FixedFactor
public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Linarith

/-!
# Zero-radius and structural-zero prepasses

The prepasses in `dominance::analysis` from the coverage map:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
Structural zero removal is valid after the zero-radius failure branch is handled.
Parameter-independent families have the same failure status at every parameter.
-/

public section

namespace Polynomial

/-- Radius zero means that every root is zero. This also covers constants. -/
theorem rootRadius_eq_zero_iff (f : ℂ[X]) :
    f.rootRadius = 0 ↔ ∀ z ∈ f.roots, z = 0 := by
  constructor
  · intro h z hz
    exact norm_eq_zero.mp (le_antisymm (h ▸ norm_le_rootRadius hz) (norm_nonneg _))
  · intro h
    have he : f.roots.toFinset.sup (fun z : ℂ => ‖z‖₊) = 0 := by
      apply (Finset.sup_eq_bot_iff _ _).mpr
      intro z hz
      rw [h z (Multiset.mem_toFinset.mp hz)]
      exact nnNorm_zero
    exact congrArg (fun r : NNReal => (r : ℝ)) he

/-- Every degree-one polynomial has a unique simple dominant root. -/
theorem hasUniqueSimpleDominantRoot_of_natDegree_eq_one {f : ℂ[X]}
    (hf : f.natDegree = 1) : f.HasUniqueSimpleDominantRoot := by
  have hc : f.roots.card = 1 := by
    rw [← (IsAlgClosed.splits f).natDegree_eq_card_roots, hf]
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hc
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [hz]
    exact Multiset.mem_singleton_self z
  · rw [← count_roots, hz, Multiset.count_singleton_self]
  · intro w hw he
    rw [hz, Multiset.mem_singleton] at hw
    exact (he hw).elim

/-- The zero-radius prepass: simplicity at zero holds exactly in degree one. -/
theorem hasUniqueSimpleDominantRoot_iff_of_radius_zero {f : ℂ[X]}
    (hr : f.rootRadius = 0) :
    f.HasUniqueSimpleDominantRoot ↔ f.natDegree = 1 := by
  constructor
  · rintro ⟨z, hz, hm, _⟩
    have he := Multiset.count_eq_card.mpr (fun w hw =>
      (rootRadius_eq_zero_iff f |>.mp hr z hz).trans
        (rootRadius_eq_zero_iff f |>.mp hr w hw).symm)
    rw [count_roots, hm] at he
    exact ((IsAlgClosed.splits f).natDegree_eq_card_roots).trans he.symm
  · exact hasUniqueSimpleDominantRoot_of_natDegree_eq_one

/-- A pure structural zero factor has radius zero, regardless of its exponent. -/
theorem rootRadius_X_pow (k : ℕ) : (X ^ k : ℂ[X]).rootRadius = 0 := by
  apply (rootRadius_eq_zero_iff _).mpr
  intro z hz
  have hroot := (mem_roots (pow_ne_zero k X_ne_zero)).mp hz
  exact eq_zero_of_pow_eq_zero (by
    simpa only [IsRoot.def, eval_pow, eval_X] using hroot)

/-- For monic input, zero radius is exactly the pure power case detected by
vanishing lower coefficients. -/
theorem rootRadius_eq_zero_iff_eq_X_pow {f : ℂ[X]} (hf : f.Monic) :
    f.rootRadius = 0 ↔ f = X ^ f.natDegree := by
  constructor
  · intro hr
    have he : f.roots = Multiset.replicate f.natDegree 0 := by
      rw [(IsAlgClosed.splits f).natDegree_eq_card_roots]
      exact Multiset.eq_replicate_card.mpr ((rootRadius_eq_zero_iff f).mp hr)
    calc
      f = (f.roots.map fun z => X - C z).prod :=
        (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
      _ = X ^ f.natDegree := by
        rw [he]
        simp only [Multiset.map_replicate, C_0, sub_zero, Multiset.prod_replicate]
  · intro h
    rw [h, rootRadius_X_pow]

/-- The zero-radius prepass can be expressed using only the lower coefficients. -/
theorem rootRadius_eq_zero_iff_coeff_eq_zero {f : ℂ[X]} (hf : f.Monic) :
    f.rootRadius = 0 ↔ ∀ i < f.natDegree, f.coeff i = 0 := by
  rw [rootRadius_eq_zero_iff_eq_X_pow hf]
  constructor
  · intro h i hi
    rw [h, coeff_X_pow]
    exact ite_eq_right (by lia)
  · intro h
    ext i
    rw [coeff_X_pow]
    split_ifs with hi
    · subst i
      exact hf.coeff_natDegree
    · rcases lt_or_gt_of_ne hi with hi | hi
      · exact h i hi
      · exact coeff_eq_zero_of_natDegree_lt hi

/-- Removing `t^k` preserves unique simple dominance at positive radius. -/
theorem hasUniqueSimpleDominantRoot_X_pow_mul_iff {f : ℂ[X]} (k : ℕ)
    (hr : 0 < f.rootRadius) :
    (X ^ k * f).HasUniqueSimpleDominantRoot ↔ f.HasUniqueSimpleDominantRoot := by
  by_cases hk : k = 0
  · simp only [hk, pow_zero, one_mul]
  have hf : f.natDegree ≠ 0 := by
    intro h
    have he : f.roots = 0 := Multiset.card_eq_zero.mp
      ((IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans h)
    have hR : f.rootRadius = 0 := (rootRadius_eq_zero_iff f).mpr (by
      intro z hz
      rw [he] at hz
      exact (Multiset.notMem_zero z hz).elim)
    exact (ne_of_gt hr) hR
  rw [hasUniqueSimpleDominantRoot_mul_iff (by simpa only [natDegree_X_pow] using hk) hf,
    rootRadius_X_pow]
  simp only [not_lt_of_ge hr.le, and_false, hr, and_true, false_or]

/-- The zero-radius branch and structural-zero removal together preserve the
entire failure set, including specializations where every moving root vanishes. -/
theorem not_hasUniqueSimpleDominantRoot_X_pow_mul_iff {f : ℂ[X]} (hf : f ≠ 0)
    (k : ℕ) :
    ¬(X ^ k * f).HasUniqueSimpleDominantRoot ↔
      (f.rootRadius = 0 ∧ k + f.natDegree ≠ 1) ∨
      (0 < f.rootRadius ∧ ¬f.HasUniqueSimpleDominantRoot) := by
  by_cases hr : f.rootRadius = 0
  · have hprod : (X ^ k * f).rootRadius = 0 := by
      rw [rootRadius_mul (mul_ne_zero (pow_ne_zero k X_ne_zero) hf),
        rootRadius_X_pow, hr, max_self]
    rw [hasUniqueSimpleDominantRoot_iff_of_radius_zero hprod,
      natDegree_mul (pow_ne_zero k X_ne_zero) hf, natDegree_X_pow]
    simp only [hr, true_and, lt_self_iff_false, false_and, or_false]
  · have hp : 0 < f.rootRadius := lt_of_le_of_ne (rootRadius_nonneg f) (Ne.symm hr)
    rw [hasUniqueSimpleDominantRoot_X_pow_mul_iff k hp]
    simp only [hr, false_and, hp, true_and, false_or]

/-- Once the zero-radius prepass is excluded at every nonreal parameter,
removing the structural power preserves the nonreal failure set exactly. -/
theorem nonreal_failure_set_X_pow_mul (F : ℂ → ℂ[X]) (k : ℕ)
    (hF : ∀ x : ℂ, x.im ≠ 0 → 0 < (F x).rootRadius) :
    {x : ℂ | x.im ≠ 0 ∧ ¬(X ^ k * F x).HasUniqueSimpleDominantRoot} =
      {x : ℂ | x.im ≠ 0 ∧ ¬(F x).HasUniqueSimpleDominantRoot} := by
  ext x
  by_cases hx : x.im = 0
  · simp only [Set.mem_ofPred_eq, hx, ne_self_iff_false, false_and]
  · simp only [Set.mem_ofPred_eq, hasUniqueSimpleDominantRoot_X_pow_mul_iff k (hF x hx)]

/-- A parameter-free polynomial fails at a nonreal parameter exactly when the
fixed polynomial fails. `I` supplies a nonreal parameter in the reverse direction. -/
theorem exists_nonreal_failure_const (f : ℂ[X]) :
    (∃ x : ℂ, x.im ≠ 0 ∧ ¬f.HasUniqueSimpleDominantRoot) ↔
      ¬f.HasUniqueSimpleDominantRoot := by
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨Complex.I, by simpa only [Complex.I_im] using (one_ne_zero : (1 : ℝ) ≠ 0), h⟩

end Polynomial
