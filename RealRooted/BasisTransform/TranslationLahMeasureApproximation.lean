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
  · intro u hu
    exact (integrable_const _).indicator (f.measurableSet_fiber u)

/-- Any finite positive measure supported on `[0, β]` is a moment limit of
reachable finite translation--Lah atom lists, with total Lah time exactly `β`. -/
theorem exists_translationLahParameters_moments_tendsto
    {ν : Measure ℝ} [IsFiniteMeasure ν] {β : ℝ} (hβ : 0 ≤ β)
    (hsupport : ∀ᵐ u ∂ν, u ∈ Icc 0 β) :
    ∃ atoms : ℕ → List (ℝ × ℝ),
      (∀ M, TranslationLahParameters β (atoms M)) ∧
      ∀ j, Tendsto (fun M => ((atoms M).map fun ua => ua.2 * ua.1 ^ j).sum)
        atTop (𝓝 (∫ u : ℝ, u ^ j ∂ν)) := by
  classical
  have hz : (0 : ℝ) ∈ Icc 0 β := ⟨le_rfl, hβ⟩
  let f (M : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn id measurable_id (Icc 0 β) 0 ⟨le_rfl, hβ⟩ M
  let atoms (M : ℕ) := ((f M).range.sort (· ≥ ·)).map
    fun u => (u, ν.real (f M ⁻¹' {u}))
  have hmem (M : ℕ) {u : ℝ} (hu : u ∈ (f M).range) : u ∈ Icc 0 β := by
    obtain ⟨x, rfl⟩ := SimpleFunc.mem_range.mp hu
    exact SimpleFunc.approxOn_mem (f := id) measurable_id hz M x
  refine ⟨atoms, fun M => ?_, fun j => ?_⟩
  · apply translationLahParameters_of_pairwise hβ
    · intro ua hua
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hua
      exact ⟨(hmem M ((mem_sort _).mp hu)).1, ENNReal.toReal_nonneg⟩
    · exact (List.pairwise_map.mpr ((f M).range.pairwise_sort (· ≥ ·)))
    · intro ua hua
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hua
      exact (hmem M ((mem_sort _).mp hu)).2
  · have hsum (M : ℕ) : ((atoms M).map fun ua => ua.2 * ua.1 ^ j).sum =
        ∫ u, f M u ^ j ∂ν := by
      rw [integral_pow_simpleFunc]
      dsimp only [atoms]
      rw [List.map_map]
      change (((f M).range.sort (· ≥ ·)).map
        (fun u => ν.real (f M ⁻¹' {u}) * u ^ j)).sum = _
      rw [((f M).range.sort_perm_toList (· ≥ ·)).map _ |>.sum_eq]
      exact Finset.sum_map_toList _ _
    simp_rw [hsum]
    apply tendsto_integral_of_dominated_convergence (fun _ => β ^ j)
    · intro M
      exact ((f M).measurable.pow_const j).aestronglyMeasurable
    · exact integrable_const _
    · intro M
      exact ae_of_all _ fun u => by
        have hu := SimpleFunc.approxOn_mem (f := id) measurable_id hz M u
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hu.1]
        exact pow_le_pow_left₀ hu.1 hu.2 j
    · filter_upwards [hsupport] with u hu
      exact (SimpleFunc.tendsto_approxOn (f := id) measurable_id hz
        (subset_closure hu)).pow j

end
end RealRooted
