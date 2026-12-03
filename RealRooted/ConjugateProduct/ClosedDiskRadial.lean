/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.Analysis.Complex.Polynomial.SchurCohn
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Order.LeftRight

/-!
# Closed disks as limits of strictly larger disks

This is the radial limiting step for the closed-disk criterion of
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
The radius variable is the squared radius, as in Polytool. No simplicity or
nonzero-root hypothesis is imposed, and the endpoint can be zero.
-/

public section

namespace Polynomial

open Filter Topology

/-- A fixed polynomial has all roots in a closed disk exactly when it has all
roots in the corresponding open disks just to the right in squared radius. -/
theorem forall_isRoot_norm_sq_le_iff_eventually_lt (p : ℂ[X]) (r : ℝ) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ r) ↔
      ∀ᶠ s in 𝓝[>] r, ∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 < s := by
  constructor
  · intro h
    filter_upwards [self_mem_nhdsWithin] with s hs z hz
    exact (h z hz).trans_lt hs
  · intro h z hz
    by_contra hle
    have hs : ∀ᶠ s in 𝓝[>] r, s < ‖z‖ ^ 2 :=
      (eventually_lt_nhds (not_le.1 hle)).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hp, hsz⟩ := (h.and hs).exists
    exact lt_asymm (hp z hz) hsz

/-- Dilation of the variable identifies an open radius-`r` disk with the open
unit disk. The coefficient scale of `p` is retained. -/
theorem isSchurStable_comp_C_mul_X_iff {p : ℂ[X]} (hp : p ≠ 0) {r : ℝ} (hr : 0 < r) :
    (p.comp (C (r : ℂ) * X)).IsSchurStable ↔
      ∀ z : ℂ, p.IsRoot z → ‖z‖ < r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hnorm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h z hz
    have hroot : (p.comp (C (r : ℂ) * X)).IsRoot (z / (r : ℂ)) := by
      simpa only [IsRoot.def, eval_comp, eval_mul, eval_C, eval_X,
        mul_div_cancel₀ _ hr0] using hz
    have hb := h.2 _ hroot
    rw [norm_div, hnorm, div_lt_one hr] at hb
    exact hb
  · intro h
    refine ⟨(comp_C_mul_X_eq_zero_iff (by simpa using hr0)).not.2 hp, fun z hz => ?_⟩
    have hb := h ((r : ℂ) * z) (by
      simpa only [IsRoot.def, eval_comp, eval_mul, eval_C, eval_X] using hz)
    rw [norm_mul, hnorm] at hb
    nlinarith

/-- The existing Schur-transform criterion applies to the actual dilated
polynomial, retaining its original common coefficient scale. -/
theorem forall_isRoot_norm_lt_iff_schurTransform {p : ℂ[X]} (hn : p.natDegree ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ < r) ↔
      ‖(p.comp (C (r : ℂ) * X)).coeff 0‖ <
          ‖(p.comp (C (r : ℂ) * X)).leadingCoeff‖ ∧
        (p.comp (C (r : ℂ) * X)).schurTransform.IsSchurStable := by
  have hp : p ≠ 0 := fun h => hn (h ▸ natDegree_zero)
  have hdeg : (p.comp (C (r : ℂ) * X)).natDegree ≠ 0 := by
    rw [natDegree_comp, natDegree_C_mul (Complex.ofReal_ne_zero.2 hr.ne'), natDegree_X,
      mul_one]
    exact hn
  rw [← isSchurStable_comp_C_mul_X_iff hp hr, isSchurStable_iff hdeg]

/-- Closed-disk containment is Schur stability of the dilated polynomial for
all sufficiently close larger squared radii, also at squared radius zero. -/
theorem forall_isRoot_norm_sq_le_iff_eventually_isSchurStable {p : ℂ[X]}
    (hp : p ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (∀ z : ℂ, p.IsRoot z → ‖z‖ ^ 2 ≤ r) ↔
      ∀ᶠ s in 𝓝[>] r, (p.comp (C (Real.sqrt s : ℂ) * X)).IsSchurStable := by
  rw [forall_isRoot_norm_sq_le_iff_eventually_lt]
  apply eventually_congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hspos : 0 < s := hr.trans_lt hs
  rw [isSchurStable_comp_C_mul_X_iff hp (Real.sqrt_pos.2 hspos)]
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _
  have hsq := Real.sq_sqrt hspos.le
  have hsqrt := Real.sqrt_nonneg s
  have hz := norm_nonneg z
  constructor <;> intro h <;> nlinarith

end Polynomial
