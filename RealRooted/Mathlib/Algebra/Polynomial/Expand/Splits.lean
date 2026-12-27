/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic

import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Splitness under squaring expansion

This file records the zero-aware real-root geometry of `Polynomial.expand` at
the squaring map.  A split polynomial whose roots are nonnegative stays split
under this expansion, and splitness of the expansion forces its source roots
to be nonnegative.
-/

public section

open Polynomial

namespace Polynomial

noncomputable section

/-- Expanding a split real polynomial along the squaring map preserves
splitness when every root is nonnegative. -/
theorem splits_expand_two_of_splits_of_forall_roots_nonneg (p : ℝ[X])
    (hp : p.Splits) (hroots : ∀ r ∈ p.roots, 0 ≤ r) :
    (expand ℝ 2 p).Splits := by
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [hp.eq_prod_roots, map_mul, expand_C, map_multiset_prod]
  refine (Splits.C _).mul (Splits.multisetProd ?_)
  rw [Multiset.map_map]
  intro f hf
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hf
  obtain ⟨s, rfl⟩ : ∃ s, r = s ^ 2 := ⟨Real.sqrt r, (Real.sq_sqrt (hroots r hr)).symm⟩
  change (expand ℝ 2 (X - C (s ^ 2))).Splits
  rw [map_sub, expand_X, expand_C, show (X ^ 2 - C (s ^ 2) : ℝ[X]) = (X - C s) * (X + C s) by
    rw [map_pow]
    ring]
  exact (Splits.X_sub_C _).mul (Splits.X_add_C _)

/-- If the squaring expansion of a real polynomial splits, then the source
polynomial splits and all of its roots are nonnegative. -/
theorem splits_and_forall_roots_nonneg_of_splits_expand_two (p : ℝ[X])
    (h : (expand ℝ 2 p).Splits) :
    p.Splits ∧ ∀ r ∈ p.roots, 0 ≤ r := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have key : ∀ z : ℂ, (p.map Complex.ofRealHom).IsRoot z → ∃ t : ℝ, z = (t : ℂ) ^ 2 := by
    intro z hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
    have hwroot : ((expand ℝ 2 p).map Complex.ofRealHom).IsRoot w := by
      rw [IsRoot.def, map_expand, expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, hw]
      exact hz
    obtain ⟨t, ht⟩ := h.mem_range_of_isRoot
      ((expand_ne_zero (by norm_num : 0 < 2)).mpr hp0) hwroot
    exact ⟨t, by rw [← hw, ← ht]; rfl⟩
  refine ⟨splits_of_all_roots_real fun z hz => ?_, fun r hr => ?_⟩
  · obtain ⟨t, rfl⟩ := key z hz
    rw [← Complex.ofReal_pow]
    exact Complex.ofReal_im _
  · obtain ⟨t, ht⟩ := key r (by
      rw [IsRoot.def, eval_map]
      change eval₂ _ (Complex.ofRealHom r) p = 0
      rw [eval₂_hom]
      exact congrArg _ ((mem_roots hp0).mp hr))
    rw [← Complex.ofReal_pow] at ht
    rw [Complex.ofReal_injective ht]
    positivity

/-- If `X` times the squaring expansion of a real polynomial splits, then the
source polynomial splits and all of its roots are nonnegative. -/
theorem splits_and_forall_roots_nonneg_of_splits_X_mul_expand_two (p : ℝ[X])
    (h : (X * expand ℝ 2 p).Splits) :
    p.Splits ∧ ∀ r ∈ p.roots, 0 ≤ r :=
  splits_and_forall_roots_nonneg_of_splits_expand_two p h.of_X_mul

end

end Polynomial
