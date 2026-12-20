/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import RealRooted.Mathlib.Analysis.Complex.Contour.Winding.Number.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import RealRooted.Mathlib.Analysis.Complex.Contour.Curve.Distance
import RealRooted.Mathlib.Analysis.Complex.Contour.Winding.Number.Reverse

/-!
Original source: `TauCeti/Analysis/Contour/Winding/Continuity.lean`,
in TauCetiProject/TauCeti@5f291f7 (Apache-2.0).

# Continuity of the generalized winding number in the point

For a curve `γ` continuous on the interval with endpoints `a`, `b` whose index integrand
`(γ · - w₀)⁻¹ * deriv γ` at an avoided point `w₀` is interval-integrable, the generalized winding
number `fun w ↦ windingNumber γ a b w` is continuous at `w₀`
(`continuousAt_windingNumber_of_avoidance`). Combined with integer-valuedness for closed curves
(`exists_int_windingNumber_of_closed`), this yields that the winding number is locally constant on
the complement of the curve — a step toward the homology form of Cauchy's theorem.

## Main results

* `Complex.Contour.continuousAt_windingNumber_of_avoidance` — the generalized winding number is
  continuous in the point, off the curve, on an arbitrary oriented interval.

## Provenance

Adapted from `generalizedWindingNumber_continuousAt_of_avoids` in `GeneralizedWindingNumber.lean` of
the AINTLIB `LeanModularForms` development, restated for a raw `γ : ℝ → ℂ` on `[a, b]`.
-/

public section

open Complex MeasureTheory Set

open scoped Interval

namespace Complex.Contour

/-- The `a ≤ b` case of `continuousAt_windingNumber_of_avoidance`. -/
private theorem continuousAt_windingNumber_of_avoidance_of_le {γ : ℝ → ℂ} {w₀ : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hγ_cont : ContinuousOn γ (Icc a b)) (h_avoid : ∀ t ∈ Icc a b, γ t ≠ w₀)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b) :
    ContinuousAt (fun w ↦ windingNumber γ a b w) w₀ := by
  have hI := Set.uIcc_of_le hab
  have hc : ContinuousOn γ (Set.uIcc a b) := hI ▸ hγ_cont
  obtain ⟨ε, hε_pos, h_dist_lb⟩ :=
    exists_ball_dist_curve_lower_bound hc (hI ▸ h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ w₀)
  rw [hI] at h_dist_lb
  have h_ne : ∀ w ∈ Metric.ball w₀ ε, ∀ t ∈ Icc a b, γ t - w ≠ 0 := fun w hw t ht ↦
    norm_pos_iff.mp (lt_of_lt_of_le hε_pos (h_dist_lb w hw t ht))
  have hI' : Ι a b ⊆ Icc a b := (Set.uIoc_of_le hab).subset.trans Ioc_subset_Icc_self
  have h_eq_nbhd : (fun w ↦ windingNumber γ a b w) =ᶠ[nhds w₀]
      fun w ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in a..b, (γ t - w)⁻¹ * deriv γ t := by
    filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
    have hoff' : ∀ t ∈ Set.uIcc a b, γ t ≠ w := fun t ht ↦
      sub_ne_zero.mp (h_ne w hw t (hI ▸ ht))
    exact windingNumber_eq_integral_of_avoidance hc hoff'
      (intervalIntegrable_inv_sub_mul_deriv hc hoff' hderiv_int)
  refine ContinuousAt.congr (ContinuousAt.mul continuousAt_const ?_) h_eq_nbhd.symm
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun t ↦ ε⁻¹ * ‖deriv γ t‖)
    ?_ ?_ (hderiv_int.norm.const_mul ε⁻¹) ?_
  · filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
    exact ((((hγ_cont.sub continuousOn_const).inv₀ (h_ne w hw)).mono hI').aestronglyMeasurable
      measurableSet_uIoc).mul (aestronglyMeasurable_deriv γ _)
  · filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
    exact ae_of_all _ fun t htI ↦ (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right
      ((norm_inv _).le.trans (inv_anti₀ hε_pos (h_dist_lb w hw t (hI' htI)))) (norm_nonneg _))
  · exact ae_of_all _ fun t htI ↦ (((continuous_const.sub continuous_id).continuousAt).inv₀
      (h_ne w₀ (Metric.mem_ball_self hε_pos) t (hI' htI))).mul continuousAt_const

/-- **The generalized winding number is continuous in the point, off the curve.** If `γ` is
continuous on `Set.uIcc a b`, avoids `w₀` there, and the index integrand `(γ · - w₀)⁻¹ * deriv γ`
at `w₀` is interval-integrable, then `fun w ↦ windingNumber γ a b w` is continuous at `w₀`, on an
arbitrary oriented interval. The stated hypothesis matches `windingNumber_eq_integral_of_avoidance`
and `exists_int_windingNumber_of_closed`. -/
theorem continuousAt_windingNumber_of_avoidance {γ : ℝ → ℂ} {w₀ : ℂ} {a b : ℝ}
    (hγ_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ w₀)
    (h_int : IntervalIntegrable (fun t ↦ (γ t - w₀)⁻¹ * deriv γ t) volume a b) :
    ContinuousAt (fun w ↦ windingNumber γ a b w) w₀ := by
  have hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume a b := by
    have hmul : IntervalIntegrable
        (fun t ↦ (γ t - w₀)⁻¹ * deriv γ t * (γ t - w₀)) volume a b :=
      h_int.mul_continuousOn (hγ_cont.sub continuousOn_const)
    refine hmul.congr (fun t ht ↦ ?_)
    have hne : γ t - w₀ ≠ 0 := sub_ne_zero.mpr (h_avoid t (uIoc_subset_uIcc ht))
    rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul]
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hγ_cont h_avoid
    exact continuousAt_windingNumber_of_avoidance_of_le hab hγ_cont h_avoid hderiv_int
  · rw [Set.uIcc_of_ge hba] at hγ_cont h_avoid
    have hcore :=
      continuousAt_windingNumber_of_avoidance_of_le hba hγ_cont h_avoid hderiv_int.symm
    obtain ⟨ε, hε_pos, h_dist_lb⟩ := exists_ball_dist_curve_lower_bound
      (by rw [Set.uIcc_of_le hba]; exact hγ_cont) (by rw [Set.uIcc_of_le hba]; exact h_avoid)
    rw [Set.uIcc_of_le hba] at h_dist_lb
    have h_eq : (fun w ↦ windingNumber γ a b w) =ᶠ[nhds w₀] fun w ↦ -windingNumber γ b a w := by
      filter_upwards [Metric.ball_mem_nhds w₀ hε_pos] with w hw
      have h_ne : ∀ t ∈ Icc b a, γ t - w ≠ 0 := fun t ht ↦
        norm_pos_iff.mp (lt_of_lt_of_le hε_pos (h_dist_lb w hw t ht))
      have hcont_u : ContinuousOn γ (Set.uIcc b a) := by rw [Set.uIcc_of_le hba]; exact hγ_cont
      have havoid_u : ∀ t ∈ Set.uIcc b a, γ t ≠ w := by
        rw [Set.uIcc_of_le hba]; exact fun t ht ↦ sub_ne_zero.mp (h_ne t ht)
      have hintg := intervalIntegrable_inv_sub_mul_deriv hcont_u havoid_u hderiv_int.symm
      exact windingNumber_symm (cauchyPVExistsAt_of_avoidance hcont_u havoid_u hintg)
    exact hcore.neg.congr h_eq.symm

end Complex.Contour
