/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.OrderClosed
import RealRooted.Basic.Coefficients
import RealRooted.Chebyshev.Levels
import RealRooted.Derivative.Interlacing
import RealRooted.LaguerreInequalities.CriticalPoint
import RealRooted.LaguerreInequalities.Forms
import RealRooted.Mathlib.Algebra.Polynomial.Splits.Complex
import RealRooted.Mathlib.Analysis.Complex.Polynomial.ClosedRoots.Real
import RealRooted.ObreschkoffConverse.DegreeGap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-rooted level intervals and nonreal preimages

The level-interval and composition targets in the 2026-12-02 comment on
https://github.com/PerAlexandersson/RealRooted/issues/2708.
Levels include repeated roots. Their convexity reuses the constant-shift theorem
from issue #2270. Closedness follows from bounded-degree root limits, and the
composition equivalence follows from the complex-root characterization of splitting.
-/

@[expose] public noncomputable section

open Filter Topology Set

namespace Polynomial

/-- The levels for which subtracting a constant leaves a real-splitting polynomial. -/
def realRootedLevels (φ : ℝ[X]) : Set ℝ := {r | (φ - C r).Splits}

/-- The admissible levels form an interval, without a simplicity assumption. -/
theorem ordConnected_realRootedLevels {φ : ℝ[X]} (hd : φ.natDegree ≠ 0) :
    (realRootedLevels φ).OrdConnected := by
  constructor
  intro a ha b hb r hr
  exact RealRooted.splits_sub_C_of_mem_Icc hd hr ha hb

/-- A non-real-rooted derivative rules out every real-rooted level. -/
theorem realRootedLevels_eq_empty_of_not_splits_derivative {φ : ℝ[X]}
    (hφ : ¬φ.derivative.Splits) : realRootedLevels φ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact hφ (by simpa only [derivative_sub, derivative_C, sub_zero] using hr.derivative)

/-- The level interval is closed, including at repeated roots and critical levels. -/
theorem isClosed_realRootedLevels {φ : ℝ[X]} (hd : φ.natDegree ≠ 0) :
    IsClosed (realRootedLevels φ) := by
  apply IsSeqClosed.isClosed
  intro u r hu hr
  have hne : φ - C r ≠ 0 := by
    intro h
    have he := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at he
    exact hd he
  apply (eq_zero_or_splits_of_tendsto_eval_of_natDegree_le
    (p := fun n => φ - C (u n)) (p₀ := φ - C r)
    (N := φ.natDegree) (fun _ => by rw [natDegree_sub_C])
    (fun n => Or.inr (hu n)) ?_).resolve_left hne
  intro z
  simp only [Polynomial.map_sub, map_C, eval_sub, eval_C]
  exact tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)

private theorem realRootedLevels_bounded_of_pos {φ : ℝ[X]}
    (hd : 3 ≤ φ.natDegree) (hpos : RealRooted.HasPosLeadingCoeff φ) :
    BddAbove (realRootedLevels φ) ∧ BddBelow (realRootedLevels φ) := by
  by_cases hs : (realRootedLevels φ).Nonempty
  · obtain ⟨a, ha⟩ := hs
    have hne (r : ℝ) : φ - C r ≠ 0 := by
      intro h
      have he := congrArg natDegree h
      rw [natDegree_sub_C, natDegree_zero] at he
      lia
    have hlevelpos : RealRooted.HasPosLeadingCoeff (φ - C a) := by
      change 0 < (φ - C a).leadingCoeff
      rw [leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right (by lia), sub_zero]
      exact hpos
    obtain ⟨t, ht, hbad⟩ :=
      RealRooted.exists_pos_shift_not_isRealRooted_of_isRealRooted_of_natDegree_ge_two
        ha hlevelpos (by rw [natDegree_sub_C]; lia)
    obtain ⟨s, hs, hbad'⟩ :=
      RealRooted.exists_pos_shift_down_not_isRealRooted_of_isRealRooted_of_natDegree_ge_three
        ha hlevelpos (by rwa [natDegree_sub_C])
    have hl : C t + (φ - C a) = φ - C (a - t) := by rw [map_sub]; ring
    have hu : (φ - C a) - C s = φ - C (a + s) := by rw [map_add]; ring
    have hlow : a - t ∉ realRootedLevels φ := by
      intro h
      exact hbad ⟨hl.symm ▸ hne _, hl.symm ▸ h⟩
    have hupp : a + s ∉ realRootedLevels φ := by
      intro h
      exact hbad' ⟨hu.symm ▸ hne _, hu.symm ▸ h⟩
    have hi := ordConnected_realRootedLevels (by lia : φ.natDegree ≠ 0)
    constructor
    · refine ⟨a + s, fun r hr => ?_⟩
      by_contra h
      exact hupp (hi.out ha hr ⟨by linarith, by linarith⟩)
    · refine ⟨a - t, fun r hr => ?_⟩
      by_contra h
      exact hlow (hi.out hr ha ⟨by linarith, by linarith⟩)
  · have he : realRootedLevels φ = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [he]
    exact ⟨bddAbove_empty, bddBelow_empty⟩

/-- The level interval is bounded in both directions in every degree at least three. -/
theorem realRootedLevels_bounded {φ : ℝ[X]} (hd : 3 ≤ φ.natDegree) :
    BddAbove (realRootedLevels φ) ∧ BddBelow (realRootedLevels φ) := by
  have hlc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0 < φ.natDegree by lia))
  rcases hlc.lt_or_gt with hneg | hpos
  · have hpos' : RealRooted.HasPosLeadingCoeff (-φ) := by
      simpa only [RealRooted.HasPosLeadingCoeff, leadingCoeff_neg, neg_pos] using hneg
    obtain ⟨⟨U, hU⟩, ⟨L, hL⟩⟩ :=
      realRootedLevels_bounded_of_pos (by rwa [natDegree_neg]) hpos'
    have hmem {r : ℝ} (hr : r ∈ realRootedLevels φ) :
        -r ∈ realRootedLevels (-φ) := by
      change (-φ - C (-r)).Splits
      have he : -φ - C (-r) = -(φ - C r) := by rw [map_neg]; ring
      rw [he]
      exact hr.neg
    exact ⟨⟨-L, fun r hr => by linarith [hL (hmem hr)]⟩,
      ⟨-U, fun r hr => by linarith [hU (hmem hr)]⟩⟩
  · exact realRootedLevels_bounded_of_pos hd hpos

/-- A repeated critical point forces an admissible level to equal its critical value. -/
theorem eq_eval_of_mem_realRootedLevels_of_repeated_critical {φ : ℝ[X]} {r c : ℝ}
    (hd : φ.natDegree ≠ 0) (hr : r ∈ realRootedLevels φ)
    (hc : φ.derivative.eval c = 0) (hc' : φ.derivative.derivative.eval c = 0) :
    r = φ.eval c := by
  by_contra hne
  have hnonzero : (φ - C r).eval c ≠ 0 := by
    simpa only [eval_sub, eval_C, sub_ne_zero] using Ne.symm hne
  have hder : (φ - C r).derivative ≠ 0 := by
    rw [derivative_sub, derivative_C, sub_zero]
    exact derivative_ne_zero.mpr hd
  have hforms := RealRooted.laguerreForm_eval_nonneg_and_secondLaguerreForm_eval_nonneg hr
  have hneg := RealRooted.eval_mul_eval_derivative_derivative_neg_of_forms_nonneg hder
    (fun t => (hforms t).1) (fun t => (hforms t).2)
    (by simpa only [derivative_sub, derivative_C, sub_zero] using hc) hnonzero
  simp only [derivative_sub, derivative_C, sub_zero, hc', mul_zero, lt_self_iff_false] at hneg

open Classical in
/-- With a repeated real critical point, there is only one possible admissible level;
a single splitting test decides between that singleton and the empty set. -/
theorem realRootedLevels_eq_singleton_or_empty {φ : ℝ[X]} {c : ℝ}
    (hd : φ.natDegree ≠ 0) (hc : φ.derivative.eval c = 0)
    (hc' : φ.derivative.derivative.eval c = 0) :
    realRootedLevels φ =
      if (φ - C (φ.eval c)).Splits then {φ.eval c} else ∅ := by
  split_ifs with hs
  · ext r
    constructor
    · intro hr
      exact eq_eval_of_mem_realRootedLevels_of_repeated_critical hd hr hc hc'
    · intro hr
      have he : r = φ.eval c := hr
      simpa only [he, realRootedLevels, Set.mem_ofPred_eq] using hs
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have he := eq_eval_of_mem_realRootedLevels_of_repeated_critical hd hr hc hc'
    exact hs (he ▸ hr)

/-- A nonconstant real polynomial has a nonreal preimage of a complex value exactly
when the value is nonreal, or its real level is outside the real-rooted level interval. -/
theorem exists_nonreal_preimage_iff {φ : ℝ[X]} (hd : φ.natDegree ≠ 0) (y : ℂ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ (φ.map Complex.ofRealHom).eval z = y) ↔
      y.im ≠ 0 ∨ (y.im = 0 ∧ y.re ∉ realRootedLevels φ) := by
  have hne (r : ℝ) : φ - C r ≠ 0 := by
    intro h
    exact hd (by simpa only [natDegree_sub_C, natDegree_zero] using congrArg natDegree h)
  have he (z : ℂ) (hy : y.im = 0) :
      ((φ - C y.re).map Complex.ofRealHom).eval z = 0 ↔
        (φ.map Complex.ofRealHom).eval z = y := by
    have hyr : (y.re : ℂ) = y := Complex.ext (by simp) (by simp [hy])
    simp only [Polynomial.map_sub, map_C, eval_sub, eval_C,
      Complex.ofRealHom_eq_coe, hyr, sub_eq_zero]
  constructor
  · rintro ⟨z, hz, hzy⟩
    by_cases hy : y.im = 0
    · right
      refine ⟨hy, fun hs => ?_⟩
      obtain ⟨r, hr⟩ := hs.mem_range_of_isRoot (hne y.re) ((he z hy).mpr hzy)
      exact hz (hr ▸ Complex.ofReal_im r)
    · exact Or.inl hy
  · intro hy
    by_cases hy0 : y.im = 0
    · have hnot : ¬(φ - C y.re).Splits := by
        rcases hy with h | h
        · exact (h hy0).elim
        · exact h.2
      have hex : ∃ z : ℂ, ((φ - C y.re).map Complex.ofRealHom).eval z = 0 ∧ z.im ≠ 0 := by
        by_contra h
        apply hnot
        apply splits_of_all_roots_real
        intro z hz
        by_contra hzim
        exact h ⟨z, hz, hzim⟩
      obtain ⟨z, hz, hzim⟩ := hex
      exact ⟨z, hzim, (he z hy0).mp hz⟩
    · have hd' : ((φ.map Complex.ofRealHom) - C y).degree ≠ 0 := by
        intro h
        apply hd
        have hn : ((φ.map Complex.ofRealHom) - C y).natDegree = 0 :=
          natDegree_eq_of_degree_eq_some h
        simpa only [natDegree_sub_C, natDegree_map] using hn
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((φ.map Complex.ofRealHom) - C y) hd'
      have hzy : (φ.map Complex.ofRealHom).eval z = y := by
        simpa only [IsRoot.def, eval_sub, eval_C, sub_eq_zero] using hz
      refine ⟨z, ?_, hzy⟩
      intro hz0
      have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
      have hv : (φ.map Complex.ofRealHom).eval z = ((φ.eval z.re : ℝ) : ℂ) := by
        rw [← hzr]
        exact eval_map_apply (f := Complex.ofRealHom) (p := φ) z.re
      exact hy0 (by rw [← hzy, hv, Complex.ofReal_im])

end Polynomial
