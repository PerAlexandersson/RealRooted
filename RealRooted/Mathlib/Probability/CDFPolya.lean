/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pólya's theorem on uniform convergence of distribution functions

If monotone functions with values in `[0, 1]` converge pointwise to a continuous monotone
function `G` with limits `0` at `-∞` and `1` at `+∞`, then the convergence is uniform. The
proof compares with `G` at finitely many quantile points `x_j`, `G x_j = j / k`, which exist
by the intermediate value theorem.

For probability measures on `ℝ`, the portmanteau theorem gives pointwise convergence of the
distribution functions at continuity points of the limit. Hence weak convergence to a law with
continuous distribution function, for example a law without point masses, is uniform
convergence of the distribution functions: convergence in Kolmogorov distance.

This is the step from weak convergence to Kolmogorov convergence used for the universal root
law of product-power interval maps in
[RealRooted #2374](https://github.com/PerAlexandersson/RealRooted/issues/2374), Section 5.

## Main statements

* `tendstoUniformly_of_monotone_of_continuous`: Pólya's theorem for real functions.
* `ProbabilityTheory.continuous_cdf`: a probability law without point masses has continuous
  distribution function.
* `ProbabilityTheory.tendstoUniformly_cdf_of_tendsto`: weak convergence to a law with continuous
  distribution function implies uniform convergence of the distribution functions.
-/

public section

open Set Filter Topology MeasureTheory

/-- **Pólya's theorem.**  Monotone functions with values in `[0, 1]` converging pointwise to a
continuous monotone function with limits `0` at `-∞` and `1` at `+∞` converge uniformly. -/
theorem tendstoUniformly_of_monotone_of_continuous {ι : Type*} {l : Filter ι}
    {F : ι → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ i, Monotone (F i)) (hF0 : ∀ i x, 0 ≤ F i x)
    (hF1 : ∀ i x, F i x ≤ 1) (hG : Continuous G) (hGm : Monotone G)
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) : TendstoUniformly F G l := by
  have hG01 (x : ℝ) : 0 ≤ G x ∧ G x ≤ 1 := ⟨hGm.le_of_tendsto hG0 x, hGm.ge_of_tendsto hG1 x⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set k : ℕ := n + 1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hkδ : 1 / (k : ℝ) < ε / 3 := by rw [hk, Nat.cast_add_one]; exact hn
  have hq (j : ℕ) : ∃ y, 0 < j → j < k → G y = j / k := by
    by_cases h : 0 < j ∧ j < k
    · have hc0 : (0 : ℝ) < j / k := div_pos (by exact_mod_cast h.1) hk0
      have hc1 : (j : ℝ) / k < 1 := (div_lt_one hk0).2 (by exact_mod_cast h.2)
      obtain ⟨a, ha⟩ := (hG0.eventually (gt_mem_nhds hc0)).exists
      obtain ⟨b, hb⟩ := (hG1.eventually (lt_mem_nhds hc1)).exists
      obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hG ⟨a, ha.le⟩ ⟨b, hb.le⟩
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose x hx using hq
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range k, |F i (x j) - G (x j)| < ε / 3 := by
    rw [eventually_all_finset]
    exact fun j _ => (hlim (x j)).eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hev] with i hi t
  rw [Real.dist_eq, abs_sub_comm, abs_lt]
  set m := ⌊k * G t⌋₊ with hm
  have hm1 : (m : ℝ) ≤ k * G t := Nat.floor_le (mul_nonneg hk0.le (hG01 t).1)
  have hm2 : k * G t < m + 1 := Nat.lt_floor_add_one _
  have hkG : k * G t ≤ k := mul_le_of_le_one_right hk0.le (hG01 t).2
  have hGt1 : G t < (m + 1) / k := (lt_div_iff₀ hk0).2 (by linarith)
  have hGt2 : (m : ℝ) / k ≤ G t := (div_le_iff₀ hk0).2 (by linarith)
  have hFt0 := hF0 i t
  have hFt1 := hF1 i t
  constructor
  · by_cases h2 : 2 ≤ m
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
      have hjk : j + 1 < k := by
        have : (m : ℝ) ≤ k := hm1.trans hkG
        have : m ≤ k := by exact_mod_cast this
        lia
      have hxj := hx (j + 1) (Nat.succ_pos j) hjk
      push_cast at hxj
      have hmj : (m : ℝ) / k = (j + 1) / k + 1 / k := by
        rw [hj]
        push_cast
        ring
      have hts : x (j + 1) < t := by
        by_contra hc
        have := hGm (not_lt.1 hc)
        linarith [div_pos one_pos hk0]
      have hij := abs_lt.1 (hi (j + 1) (Finset.mem_range.2 hjk))
      have hmon := hF i hts.le
      have h21 : ((m : ℝ) + 1) / k = (j + 1) / k + 2 * (1 / k) := by
        rw [hj]
        push_cast
        ring
      linarith
    · have hm' : (m : ℝ) + 1 ≤ 2 := by
        have : m ≤ 1 := by lia
        have : (m : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
      have h2k : ((m : ℝ) + 1) / k ≤ 2 * (1 / k) := by
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right hm' hk0.le
      linarith
  · by_cases hmk : m + 1 < k
    · have hxj := hx (m + 1) (Nat.succ_pos m) hmk
      push_cast at hxj
      have hts : t < x (m + 1) := by
        by_contra hc
        have := hGm (not_lt.1 hc)
        linarith
      have hij := abs_lt.1 (hi (m + 1) (Finset.mem_range.2 hmk))
      have hmon := hF i hts.le
      have h1 : ((m : ℝ) + 1) / k = m / k + 1 / k := by ring
      linarith
    · have hkm : (k : ℝ) ≤ m + 1 := by exact_mod_cast not_lt.1 hmk
      have h1 : (1 : ℝ) ≤ (m + 1) / k := (le_div_iff₀ hk0).2 (by linarith)
      have h2 : ((m : ℝ) + 1) / k = m / k + 1 / k := by ring
      linarith

namespace ProbabilityTheory

/-- A probability law on `ℝ` without point masses has continuous distribution function. -/
theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) h

/-- A probability law on `ℝ` has no atom at a continuity point of its distribution function. -/
private theorem measure_singleton_of_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : ContinuousAt (cdf μ) s) : μ {s} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
    leftLim_eq_of_tendsto (hs.tendsto.mono_left nhdsWithin_le_nhds), sub_self,
    ENNReal.ofReal_zero]

/-- **Pólya's theorem for laws on `ℝ`.**  If probability laws converge weakly to a law with
continuous distribution function, then their distribution functions converge uniformly, that
is, in Kolmogorov distance. -/
theorem tendstoUniformly_cdf_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ))
    (hc : Continuous (cdf (μ : Measure ℝ))) :
    TendstoUniformly (fun i => cdf (μs i : Measure ℝ)) (cdf (μ : Measure ℝ)) l := by
  refine tendstoUniformly_of_monotone_of_continuous (fun i => monotone_cdf _)
    (fun i => cdf_nonneg _) (fun i => cdf_le_one _) hc (monotone_cdf _) (tendsto_cdf_atBot _)
    (tendsto_cdf_atTop _) fun x => ?_
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := Iic x)
    (by rw [frontier_Iic]; exact measure_singleton_of_continuousAt hc.continuousAt)
  simp only [cdf_eq_real, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

end ProbabilityTheory
