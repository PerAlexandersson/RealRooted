/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
public import RealRooted.ConjugateProduct.UniversalLevels
import RealRooted.Derivative.Interlacing
import RealRooted.Basic.ProperPosition
import RealRooted.Basic.RootLists
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic.Linarith

/-!
# The explicit critical-value bound for lifting large levels

For `deg φ ≥ 3`, a real-rooted level `φ - y` has an interior root between
its first two derivative-root occurrences. Thus that root lies in any interval
containing the critical points. If `s` bounds the derivative's Cauchy radius,
`|y| ≤ Σ_j |c_j| s^j`. Every complex level of greater modulus therefore has
a nonreal preimage. This is the exact bound `Cφ` in Polytool's degree-gap
certificate, and repeated critical points are allowed.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

private theorem getD_mem_of_lt (xs : List ℝ) (i : ℕ) (hi : i < xs.length) :
    xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

/-- A real-rooted polynomial of degree at least three has a root in every
closed interval containing all of its critical points. Multiplicities are retained. -/
theorem exists_root_abs_le_of_critical_bound {p : ℝ[X]} (hp : p.Splits)
    (hd : 3 ≤ p.natDegree) {s : ℝ}
    (hcrit : ∀ t : ℝ, p.derivative.IsRoot t → |t| ≤ s) :
    ∃ t : ℝ, p.IsRoot t ∧ |t| ≤ s := by
  obtain ⟨_, hder, hdeg, rs, ss, _, _, hrs, hss, hinter⟩ :=
    RealRooted.derivative_interlaces_of_natDegree_ne_zero hp (by lia)
  have hlr : rs.length = p.natDegree := by
    rw [← Multiset.coe_card, hrs, ← hp.natDegree_eq_card_roots]
  have hls : ss.length = p.derivative.natDegree := by
    rw [← Multiset.coe_card, hss, ← hder.2.natDegree_eq_card_roots]
  have hlen : ss.length + 1 = rs.length := by lia
  have hsslen : 2 ≤ ss.length := by lia
  have hbounds := RealRooted.listInterlaces_getD_bounds ss rs hinter hlen
  have hsroot (i : ℕ) (hi : i < ss.length) : p.derivative.IsRoot (ss.getD i 0) := by
    apply isRoot_of_mem_roots
    rw [← hss, Multiset.mem_coe]
    exact getD_mem_of_lt ss i hi
  have hs₀ := hcrit _ (hsroot 0 (by lia))
  have hs₁ := hcrit _ (hsroot 1 (by lia))
  refine ⟨rs.getD 1 0, ?_, ?_⟩
  · apply isRoot_of_mem_roots
    rw [← hrs, Multiset.mem_coe]
    exact getD_mem_of_lt rs 1 (by lia)
  · have hlo := hbounds.2 0 (by lia)
    have hhi := hbounds.1 1 (by lia)
    exact abs_le.mpr ⟨(abs_le.mp hs₀).1.trans hlo, hhi.trans (abs_le.mp hs₁).2⟩

/-- The explicit coefficient bound contains the entire real-rooted level interval
in degree at least three. This justifies the code's strict test `T > Cφ`. -/
theorem abs_le_coefficientMagnitudeBound_of_mem_realRootedLevels
    {φ : ℝ[X]} (hd : 3 ≤ φ.natDegree) {s y : ℝ}
    (hs : (((φ.map Complex.ofRealHom).derivative.cauchyBound : NNReal) : ℝ) ≤ s)
    (hy : y ∈ realRootedLevels φ) :
    |y| ≤ coefficientMagnitudeBound (φ.map Complex.ofRealHom) s := by
  have hcrit (t : ℝ) (ht : (φ - C y).derivative.IsRoot t) : |t| ≤ s := by
    have ht' : (φ.map Complex.ofRealHom).derivative.IsRoot (t : ℂ) := by
      rw [derivative_sub, derivative_C, sub_zero] at ht
      rw [derivative_map]
      change (φ.derivative.map Complex.ofRealHom).eval (Complex.ofRealHom t) = 0
      rw [eval_map_apply, ht.eq_zero, map_zero]
    have hn := ht'.norm_lt_cauchyBound (derivative_ne_zero.mpr (by
      rw [natDegree_map]; lia))
    have hr : ‖(t : ℂ)‖ <
        ((φ.map Complex.ofRealHom).derivative.cauchyBound : ℝ) := hn
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr.le.trans hs
  obtain ⟨t, ht, hts⟩ := exists_root_abs_le_of_critical_bound hy
    (by rwa [natDegree_sub_C]) hcrit
  have hvalue : φ.eval t = y := by simpa only [IsRoot, eval_sub, eval_C, sub_eq_zero] using ht
  have hb := norm_eval_le_coefficientMagnitudeBound (φ.map Complex.ofRealHom)
    (z := (t : ℂ)) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hts)
  change ‖(φ.map Complex.ofRealHom).eval (Complex.ofRealHom t)‖ ≤ _ at hb
  rw [eval_map_apply, Complex.ofRealHom_eq_coe, hvalue, Complex.norm_real, Real.norm_eq_abs] at hb
  exact hb

/-- Every level beyond the code's critical-value bound has a nonreal preimage,
including real levels outside the bounded interval of real-rooted levels. -/
theorem exists_nonreal_preimage_of_coefficientMagnitudeBound {φ : ℝ[X]}
    (hd : 3 ≤ φ.natDegree) {s : ℝ}
    (hs : (((φ.map Complex.ofRealHom).derivative.cauchyBound : NNReal) : ℝ) ≤ s)
    {y : ℂ} (hy : coefficientMagnitudeBound (φ.map Complex.ofRealHom) s < ‖y‖) :
    ∃ x : ℂ, x.im ≠ 0 ∧ (φ.map Complex.ofRealHom).eval x = y := by
  apply (exists_nonreal_preimage_iff (by lia : φ.natDegree ≠ 0) y).mpr
  by_cases hi : y.im = 0
  · right
    refine ⟨hi, fun hlevel => ?_⟩
    have he : (y.re : ℂ) = y := Complex.ext (by simp) (by simp [hi])
    rw [← he, Complex.norm_real, Real.norm_eq_abs] at hy
    exact (not_lt_of_ge (abs_le_coefficientMagnitudeBound_of_mem_realRootedLevels hd hs hlevel)) hy
  · exact Or.inl hi

end Polynomial
