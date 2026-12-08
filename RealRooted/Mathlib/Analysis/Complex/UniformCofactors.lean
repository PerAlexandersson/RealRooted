/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Field.Lemmas
import TauCeti.Analysis.Analytic.IsolatedZeros
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Locally uniform convergence of entire cofactors

Uniform division on a circle avoiding the zeros, followed by the maximum-modulus
principle, extends convergence across common zeros inside the circle.
-/

public section

open Complex Filter Metric Set Topology

/-- A nonzero entire function has zero-free circles of arbitrarily large radius. -/
theorem Differentiable.exists_lt_forall_mem_sphere_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ 0 < r ∧ ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0 := by
  let a := max R 0
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfin := ha.finite_setOf_mem_and_eq_zero_of_isCompact
    isPreconnected_univ (mem_univ 0) hf0
      (isCompact_closedBall (0 : ℂ) (a + 1)) (subset_univ _)
  have hinf := Ioo_infinite (show a < a + 1 by linarith)
  obtain ⟨r, hr, hnot⟩ := hinf.exists_notMem_finite (hfin.image fun z : ℂ => ‖z‖)
  refine ⟨r, (le_max_left R 0).trans_lt hr.1,
    (le_max_right R 0).trans_lt hr.1, fun z hz hzero => ?_⟩
  have hnorm : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hz
  exact hnot ⟨z, ⟨by simpa only [mem_closedBall, dist_zero_right, hnorm] using hr.2.le,
    hzero⟩, hnorm⟩

/-- Entire cofactors of a fixed nonzero entire function converge locally uniformly
when their complementary factors do. The maximum-modulus principle fills shared zeros. -/
theorem TendstoLocallyUniformly.of_mul_eq {ι : Type*} {l : Filter ι}
    {F G : ι → ℂ → ℂ} {f g q : ℂ → ℂ}
    (hG : TendstoLocallyUniformly G g l) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hF : ∀ i, Differentiable ℂ (F i)) (hg : Continuous g) (hq : Differentiable ℂ q)
    (hFG : ∀ i z, f z = G i z * F i z) (hgq : ∀ z, f z = g z * q z) :
    TendstoLocallyUniformly F q l := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨r, hRr, hr, hfr⟩ := hf.exists_lt_forall_mem_sphere_ne_zero hf0 R
  have hgr : ∀ z ∈ sphere (0 : ℂ) r, g z ≠ 0 := fun z hz =>
    left_ne_zero_of_mul (hgq z ▸ hfr z hz)
  have hconst : TendstoLocallyUniformly (fun _ : ι => f) f l := by
    intro u hu z
    exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩
  have hdiv := (hconst.tendstoLocallyUniformlyOn.mono (subset_univ (sphere (0 : ℂ) r))).div₀
    (hG.tendstoLocallyUniformlyOn.mono (subset_univ (sphere (0 : ℂ) r)))
      hf.continuous.continuousOn hg.continuousOn hgr
  have hcircle : TendstoUniformlyOn F q l (sphere (0 : ℂ) r) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere (0 : ℂ) r)).mp
    apply (hdiv.congr fun i z hz => ?_).congr_right fun z hz => ?_
    · exact ((eq_div_iff (left_ne_zero_of_mul (hFG i z ▸ hfr z hz))).mpr
        (by change F i z * G i z = f z; rw [hFG]; ring)).symm
    · exact ((eq_div_iff (hgr z hz)).mpr (by rw [hgq]; ring)).symm
  rw [Metric.tendstoUniformlyOn_iff] at hcircle ⊢
  intro ε hε
  filter_upwards [hcircle (ε / 2) (half_pos hε)] with i hi z hz
  have hb : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖F i w - q w‖ ≤ ε / 2 := by
    intro w hw
    rw [frontier_ball (0 : ℂ) hr.ne'] at hw
    simpa only [Pi.sub_apply, dist_eq_norm, norm_sub_rev] using (hi w hw).le
  have hzcl : z ∈ closure (ball (0 : ℂ) r) := by
    rw [closure_ball (0 : ℂ) hr.ne']
    exact closedBall_subset_closedBall hRr.le (hR hz)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hF i).sub hq).diffContOnCl hb hzcl
  have hdist : dist (q z) (F i z) ≤ ε / 2 := by
    simpa only [Pi.sub_apply, dist_eq_norm, norm_sub_rev] using hmax
  exact hdist.trans_lt (half_lt_self hε)
