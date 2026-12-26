/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Complex consequences of the open mapping theorem

This file contains general-purpose compatibility lemmas intended for eventual
upstreaming to Mathlib.
-/

public section

open Filter Metric Set
open scoped Topology

noncomputable section

namespace AnalyticAt

/-- A locally nonconstant analytic map that is eventually confined to the
closed upper half-plane takes its base point into the open upper half-plane. -/
theorem im_pos_of_eventually_im_nonneg
    {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hnotconst : ¬∀ᶠ z in 𝓝 z₀, f z = f z₀)
    (hzero : 0 ≤ (f z₀).im)
    (hnonneg : ∀ᶠ z in 𝓝 z₀, 0 ≤ (f z).im) :
    0 < (f z₀).im := by
  refine hzero.lt_of_ne fun himzero ↦ ?_
  have hev : ∀ᶠ w in 𝓝 (f z₀), 0 ≤ w.im :=
    hf.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnotconst
      (Filter.eventually_map.2 hnonneg)
  have hc : Continuous fun ε : ℝ => f z₀ - ε * Complex.I := by fun_prop
  have ht := (hc.tendsto' 0 (f z₀) (by simp)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨ε, h1, h2⟩ := ((ht.eventually hev).and self_mem_nhdsWithin).exists
  simp at h1 h2
  linarith

end AnalyticAt

namespace Polynomial

private theorem neg_eval_div_eval_image_mem_nhds
    (A B : Polynomial ℂ) (hA : A ≠ 0)
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 ≠ 0)
    (U : Set ℂ) (hU : U ∈ 𝓝 0) :
    (fun t => -A.eval t / B.eval t) ''
        (U ∩ {t | B.eval t ≠ 0}) ∈ 𝓝 0 := by
  let H : ℂ → ℂ := fun t => -A.eval t / B.eval t
  have hBne : ∀ᶠ t in 𝓝 0, B.eval t ≠ 0 := B.continuousAt.eventually_ne hB0
  have hHa : AnalyticAt ℂ H 0 :=
    (AnalyticOnNhd.eval_polynomial A 0 (Set.mem_univ 0)).neg.div
      (AnalyticOnNhd.eval_polynomial B 0 (Set.mem_univ 0)) hB0
  have hH0 : H 0 = 0 := by simp [H, hA0]
  have hnotconst : ¬∀ᶠ t in 𝓝 0, H t = H 0 := by
    intro hconst
    have hAzero : ∀ᶠ t in 𝓝 0, A.eval t = 0 := by
      filter_upwards [hconst, hBne] with t ht hBt
      rw [hH0] at ht
      simpa [H, hBt] using ht
    exact hA (A.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds 0 hAzero))
  have hmap : 𝓝 0 ≤ Filter.map H (𝓝 0) := by
    simpa [hH0] using
      hHa.eventually_constant_or_nhds_le_map_nhds_aux.resolve_left hnotconst
  exact hmap (image_mem_map (inter_mem hU hBne))

/-- Small nonzero complex numbers are values of `-A / B` on any neighborhood of zero. -/
private theorem exists_eval_neg_div_eq_of_norm_lt
    (A B : Polynomial ℂ) (hA : A ≠ 0)
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 ≠ 0)
    (U : Set ℂ) (hU : U ∈ 𝓝 0) :
    ∃ ε > 0, ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε →
      ∃ t ∈ U, A.eval t ≠ 0 ∧ B.eval t ≠ 0 ∧ -A.eval t / B.eval t = w := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (neg_eval_div_eval_image_mem_nhds A B hA hA0 hB0 U hU)
  refine ⟨ε, hε, fun w hw0 hwε => ?_⟩
  obtain ⟨t, htS, htH⟩ := hball (mem_ball_zero_iff.mpr hwε)
  exact ⟨t, htS.1, fun hAt => hw0 (htH.symm.trans (by simp [hAt])), htS.2, htH⟩

/-- If `A` is nonzero and vanishes at zero while `B` does not vanish there,
then every neighborhood of zero contains a point where `-A / B` lies in the
open upper half-plane. -/
theorem exists_neg_self_div_im_pos_of_mem_nhds
    (A B : Polynomial ℂ) (hA : A ≠ 0)
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 ≠ 0)
    (U : Set ℂ) (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, A.eval t ≠ 0 ∧ B.eval t ≠ 0 ∧ 0 < (-A.eval t / B.eval t).im := by
  obtain ⟨ε, hε, h⟩ := exists_eval_neg_div_eq_of_norm_lt A B hA hA0 hB0 U hU
  obtain ⟨t, htU, hAt, hBt, htH⟩ := h ((ε / 2 : ℝ) * Complex.I) (by simp [hε.ne'])
    (by simp [abs_of_pos hε, hε])
  exact ⟨t, htU, hAt, hBt, by simp [htH, hε]⟩

/-- If `A` is nonzero and vanishes at zero while `B` does not vanish there,
then every neighborhood of zero contains a point where `-B / A` lies in the
open upper half-plane. -/
theorem exists_neg_div_im_pos_of_mem_nhds
    (A B : Polynomial ℂ) (hA : A ≠ 0)
    (hA0 : A.eval 0 = 0) (hB0 : B.eval 0 ≠ 0)
    (U : Set ℂ) (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, A.eval t ≠ 0 ∧ B.eval t ≠ 0 ∧ 0 < (-B.eval t / A.eval t).im := by
  obtain ⟨ε, hε, h⟩ := exists_eval_neg_div_eq_of_norm_lt A B hA hA0 hB0 U hU
  obtain ⟨t, htU, hAt, hBt, htH⟩ := h (-(ε / 2 : ℝ) * Complex.I) (by simp [hε.ne'])
    (by simp [abs_of_pos hε, hε])
  refine ⟨t, htU, hAt, hBt, ?_⟩
  have hroot : -B.eval t / A.eval t = (-(ε / 2 : ℝ) * Complex.I)⁻¹ := by
    rw [← htH]
    field_simp
  simp [hroot, hε]

end Polynomial
