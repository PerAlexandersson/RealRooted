/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.Complex.ZeroMultiplicity
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Rouché comparison for the outer roots of a pencil

The degree-gap certificate chooses a radius `r` and a level `y` such that
`|A(z)| < |y B(z)|` on `|z| = r`. Rouché then counts exactly as many roots
inside that circle for `A - y B` as for `B`. Since `deg A > deg B`, a root
lies strictly outside. We use Tau Ceti's multiset formulation of Rouché
rather than implementing another argument-principle theorem.

The level has exactly the code's sign convention `A - y B`; no coprimality is
assumed. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

/-- Rouché's comparison for `A - y B`, counting roots with algebraic multiplicity. -/
theorem count_roots_norm_lt_sub_C_mul {A B : ℂ[X]} (hB : B ≠ 0)
    (hdeg : B.natDegree < A.natDegree) {y : ℂ} (hy : y ≠ 0) {r : ℝ}
    (hcircle : ∀ z : ℂ, ‖z‖ = r → ‖A.eval z‖ < ‖y * B.eval z‖) :
    ((A - C y * B).roots.countP fun z => ‖z‖ < r) =
      B.roots.countP fun z => ‖z‖ < r := by
  have hA : A - C y * B ≠ 0 := fun h => hdeg.not_ge (by
    rw [sub_eq_zero.1 h]
    exact natDegree_C_mul_le y B)
  have hzm (p : ℂ[X]) (hp : p ≠ 0) : TauCeti.IsZeroMultiplicity (fun z => p.eval z)
      (fun z => p.roots.count z) := by
    simpa only [count_roots] using TauCeti.isZeroMultiplicity_eval_rootMultiplicity hp
  have hf := hzm _ (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr hy)) hB)
  have he := hf.countP_dist_lt_eq_of_norm_sub_lt (c := 0) (r := r) (hzm _ hA) fun z hz => by
    simpa only [eval_sub, eval_mul, eval_neg, eval_C, neg_mul, sub_neg_eq_add, sub_add_cancel,
      norm_neg] using hcircle z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)
  rw [neg_mul, roots_neg, roots_C_mul B hy] at he
  simpa only [dist_zero_right] using he

/-- A level dominating `A/B` on the radius circle has an outer root whenever
`deg A > deg B`. Boundary roots are excluded by the strict comparison itself. -/
theorem exists_root_norm_gt_sub_C_mul {A B : ℂ[X]} (hB : B ≠ 0)
    (hdeg : B.natDegree < A.natDegree) {y : ℂ} (hy : y ≠ 0) {r : ℝ}
    (hcircle : ∀ z : ℂ, ‖z‖ = r → ‖A.eval z‖ < ‖y * B.eval z‖) :
    ∃ z ∈ (A - C y * B).roots, r < ‖z‖ := by
  classical
  by_contra! houter
  have hinner : ∀ z ∈ (A - C y * B).roots, ‖z‖ < r := by
    intro z hz
    apply lt_of_le_of_ne (houter z hz)
    intro he
    have hp := (isRoot_of_mem_roots hz).eq_zero
    simp only [eval_sub, eval_mul, eval_C, sub_eq_zero] at hp
    have hlt := hcircle z he
    rw [hp] at hlt
    exact lt_irrefl _ hlt
  have he := count_roots_norm_lt_sub_C_mul hB hdeg hy hcircle
  rw [Multiset.countP_eq_card.mpr hinner,
    ← (IsAlgClosed.splits (A - C y * B)).natDegree_eq_card_roots,
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le y B).trans_lt hdeg)] at he
  have hle := Multiset.countP_le_card (p := fun z : ℂ => ‖z‖ < r) B.roots
  rw [← (IsAlgClosed.splits B).natDegree_eq_card_roots] at hle
  lia

end Polynomial
