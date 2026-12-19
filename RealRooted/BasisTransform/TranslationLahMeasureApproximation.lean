module

public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Atomic approximation of translation--Lah measures

For issue #2185, finite simple-function approximations of the identity give
positive atoms inside the prescribed interval. Ordering their locations makes
them realizable by translation--Lah words. Every moment converges, including
the total mass and the degenerate interval at zero.
-/

public section

open MeasureTheory Set Filter Topology Finset

namespace RealRooted

noncomputable section

/-- The moments of the law of a finite-valued function are the weighted sum
over its fibers. -/
private theorem integral_pow_simpleFunc (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : SimpleFunc ℝ ℝ) (j : ℕ) :
    (∫ x, f x ^ j ∂ν) = ∑ u ∈ f.range, ν.real (f ⁻¹' {u}) * u ^ j := by
  classical
  have hf : (fun x => f x ^ j) = fun x =>
      ∑ u ∈ f.range, (f ⁻¹' {u}).indicator (fun _ => u ^ j) x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    simp [eq_comm]
  rw [hf, integral_finsetSum]
  · apply sum_congr rfl
    intro u hu
    rw [integral_indicator_const _ (f.measurableSet_fiber u), smul_eq_mul]
  · exact fun u hu => (integrable_const _).indicator (f.measurableSet_fiber u)

/-- Any finite positive measure supported on `[0, β]` is a moment limit of
reachable finite translation--Lah atom lists, with total Lah time exactly `β`. -/
theorem exists_translationLahParameters_moments_tendsto
    {ν : Measure ℝ} [IsFiniteMeasure ν] {β : ℝ} (hβ : 0 ≤ β)
    (hsupport : ∀ᵐ u ∂ν, u ∈ Icc 0 β) :
    ∃ atoms : ℕ → List (ℝ × ℝ),
      (∀ M, TranslationLahParameters β (atoms M)) ∧
      ∀ j, Tendsto (fun M => ((atoms M).map fun ua => ua.2 * ua.1 ^ j).sum)
        atTop (𝓝 (∫ u : ℝ, u ^ j ∂ν)) := by
  have hz : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ⟩
  let f (M : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id (Icc 0 β) 0 ⟨le_rfl, hβ⟩ M
  let atoms (M : ℕ) := ((f M).range.sort (· ≥ ·)).map
    fun u => (u, ν.real (f M ⁻¹' {u}))
  have hfmem (M : ℕ) (x : ℝ) : f M x ∈ Icc 0 β :=
    SimpleFunc.approxOn_mem (f := id) measurable_id hz M x
  have hA (M : ℕ) (ua : ℝ × ℝ) (hua : ua ∈ atoms M) : ua.1 ∈ Icc 0 β ∧ 0 ≤ ua.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hua
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp ((mem_sort _).mp hu)
    exact ⟨hfmem M x, ENNReal.toReal_nonneg⟩
  refine ⟨atoms, fun M => translationLahParameters_of_pairwise hβ
    (fun ua hua => ⟨(hA M ua hua).1.1, (hA M ua hua).2⟩)
    (List.pairwise_map.mpr ((f M).range.pairwise_sort (· ≥ ·)))
    (fun ua hua => (hA M ua hua).1.2), fun j => ?_⟩
  have hsum (M : ℕ) : ((atoms M).map fun ua => ua.2 * ua.1 ^ j).sum =
      ∫ u, f M u ^ j ∂ν := by
    rw [integral_pow_simpleFunc]
    simp only [atoms, List.map_map]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    exact (Finset.sum_eq_multiset_sum _ _).symm
  simp_rw [hsum]
  refine tendsto_integral_of_dominated_convergence (fun _ => β ^ j)
    (fun M => ((f M).measurable.pow_const j).aestronglyMeasurable) (integrable_const _)
    (fun M => ae_of_all _ fun u => by
      simpa [abs_of_nonneg (hfmem M u).1] using
        pow_le_pow_left₀ (hfmem M u).1 (hfmem M u).2 j) ?_
  filter_upwards [hsupport] with u hu
  exact (SimpleFunc.tendsto_approxOn (f := id) measurable_id hz (subset_closure hu)).pow j

end
end RealRooted
