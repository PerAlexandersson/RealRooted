module

public import RealRooted.DerivativeProduct.OrderedBellEmpirical
import RealRooted.OrderedRoots
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf
import Mathlib.Order.UpperLower.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Optimality of the ordered root matching

The one-dimensional Wasserstein distance between empirical root measures is exactly
the ordered root distance divided by the common degree, as in RealRooted issue #2367.
We use the layer-cake formula and nested lower sets of the ordered index set.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set ProbabilityTheory
open scoped ENNReal symmDiff

namespace RealRooted

private theorem enorm_measureReal_sub_of_subset {ι : Type*} [MeasurableSpace ι]
    (μ : Measure ι) [IsFiniteMeasure μ] {s t : Set ι} (hs : MeasurableSet s)
    (hst : s ⊆ t) : ‖μ.real s - μ.real t‖ₑ = μ (s ∆ t) := by
  rw [symmDiff_of_le hst, Real.eNorm_eq_ofReal_abs,
    abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hst)), neg_sub,
    ← measureReal_sdiff hst hs, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ _)]

private theorem wassersteinEDist_map_monotone {n : ℕ}
    (μ : Measure (Fin n)) [IsProbabilityMeasure μ] (f g : Fin n → ℝ)
    (hf : Monotone f) (hg : Monotone g) :
    TauCeti.wassersteinEDist 1 (μ.map f) (μ.map g) =
      ∫⁻ i, ‖f i - g i‖ₑ ∂μ := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub,
    TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff μ
      (measurable_of_finite f).aemeasurable (measurable_of_finite g).aemeasurable]
  apply lintegral_congr
  intro t
  rw [Measure.cdf_map μ f (measurable_of_finite f).aemeasurable,
    Measure.cdf_map μ g (measurable_of_finite g).aemeasurable]
  have hlf : IsLowerSet {i | f i ≤ t} := fun _ _ hij hj => (hf hij).trans hj
  have hlg : IsLowerSet {i | g i ≤ t} := fun _ _ hij hj => (hg hij).trans hj
  rcases hlf.total hlg with h | h
  · exact enorm_measureReal_sub_of_subset μ (Set.toFinite _).measurableSet h
  · rw [Real.eNorm_eq_ofReal_abs, abs_sub_comm, ← Real.eNorm_eq_ofReal_abs, symmDiff_comm]
    exact enorm_measureReal_sub_of_subset μ (Set.toFinite _).measurableSet h

/-- Matching two increasing finite samples is optimal for the one-dimensional
Wasserstein distance, including samples with repeated entries. -/
theorem wassersteinEDist_finset_dirac_monotone {n : ℕ} (hn : n ≠ 0)
    (f g : Fin n → ℝ) (hf : Monotone f) (hg : Monotone g) :
    TauCeti.wassersteinEDist 1
        ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (f i))
        ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (g i)) =
      ENNReal.ofReal ((∑ i, |f i - g i|) / n) := by
  let μ : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac i
  have : IsProbabilityMeasure μ := by
    constructor
    change (n : ℝ≥0∞)⁻¹ * (∑ i : Fin n, Measure.dirac i) univ = 1
    rw [show (∑ i : Fin n, Measure.dirac i) univ = (n : ℝ≥0∞) by simp]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn) (by simp)
  have hmap (label : Fin n → ℝ) :
      μ.map label = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (label i) := by
    dsimp only [μ]
    rw [Measure.map_smul _ (measurable_of_finite label).aemeasurable, Measure.map_finset_sum'
      (measurable_of_finite label).aemeasurable]
    simp only [Measure.map_dirac' (measurable_of_finite label)]
  rw [← hmap f, ← hmap g, wassersteinEDist_map_monotone μ f g hf hg]
  dsimp only [μ]
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, Real.eNorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (f i - g i)),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm, smul_eq_mul]

private theorem ofFn_orderedRoot_eq {p : ℝ[X]} {n : ℕ} (hc : p.roots.card = n) :
    List.ofFn (orderedRoot p n) = p.roots.sort (· ≤ ·) := by
  apply List.ext_getElem
  · simp [hc]
  · intro i _ hi
    simp only [List.getElem_ofFn, orderedRoot]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem monotone_orderedRoot_of_card {p : ℝ[X]} {n : ℕ} (hc : p.roots.card = n) :
    Monotone (orderedRoot p n) := by
  have h : Monotone (p.roots.sort (· ≤ ·)).get :=
    (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort p.roots (· ≤ ·))).monotone_get
  intro i j hij
  have hi : i.val < (p.roots.sort (· ≤ ·)).length := by simpa only [Multiset.length_sort,
    hc] using i.isLt
  have hj : j.val < (p.roots.sort (· ≤ ·)).length := by simpa only [Multiset.length_sort,
    hc] using j.isLt
  change (p.roots.sort (· ≤ ·)).getD i.val 0 ≤ (p.roots.sort (· ≤ ·)).getD j.val 0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some]
  exact h (a := ⟨i.val, hi⟩) (b := ⟨j.val, hj⟩) hij

private theorem sum_dirac_orderedRoot {p : ℝ[X]} {n : ℕ} (hc : p.roots.card = n) :
    ∑ i, Measure.dirac (orderedRoot p n i) = rootCountingMeasure p := by
  calc
    _ = (List.ofFn (fun i => Measure.dirac (orderedRoot p n i))).sum :=
      List.sum_ofFn.symm
    _ = ((List.ofFn (orderedRoot p n)).map Measure.dirac).sum := by
      rw [List.map_ofFn]
      rfl
    _ = rootCountingMeasure p := by
      rw [ofFn_orderedRoot_eq hc]
      change (↑((p.roots.sort (· ≤ ·)).map Measure.dirac) : Multiset (Measure ℝ)).sum = _
      rw [← Multiset.map_coe, Multiset.sort_eq]
      rfl

/-- The exact one-dimensional Wasserstein identity for empirical root measures.
Equal positive degrees are essential; repeated roots are counted with multiplicity. -/
theorem wassersteinEDist_empiricalRootMeasure_eq {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hd : f.natDegree = g.natDegree)
    (hpos : f.natDegree ≠ 0) :
    TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g) =
      ENNReal.ofReal (rootDistance f g / f.natDegree) := by
  have hcf : f.roots.card = f.natDegree := hf.natDegree_eq_card_roots.symm
  have hcg : g.roots.card = f.natDegree := hg.natDegree_eq_card_roots.symm.trans hd.symm
  have h := wassersteinEDist_finset_dirac_monotone hpos
    (orderedRoot f f.natDegree) (orderedRoot g f.natDegree)
    (monotone_orderedRoot_of_card hcf) (monotone_orderedRoot_of_card hcg)
  rw [sum_dirac_orderedRoot hcf, sum_dirac_orderedRoot hcg] at h
  have hz : ((List.ofFn (orderedRoot f f.natDegree)).zipWith (fun x y => |x - y|)
      (List.ofFn (orderedRoot g f.natDegree))) =
        List.ofFn (fun i => |orderedRoot f f.natDegree i - orderedRoot g f.natDegree i|) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have hs : rootDistance f g =
      ∑ i, |orderedRoot f f.natDegree i - orderedRoot g f.natDegree i| := by
    rw [rootDistance, ← ofFn_orderedRoot_eq hcf, ← ofFn_orderedRoot_eq hcg,
      hz, List.sum_ofFn]
  simpa only [empiricalRootMeasure, ← hd, hs] using h

/-- The finite real value of Wasserstein distance between two empirical root measures. -/
theorem wassersteinEDist_empiricalRootMeasure_toReal {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits) (hd : f.natDegree = g.natDegree)
    (hpos : f.natDegree ≠ 0) :
    (TauCeti.wassersteinEDist 1 (empiricalRootMeasure f) (empiricalRootMeasure g)).toReal =
      rootDistance f g / f.natDegree := by
  rw [wassersteinEDist_empiricalRootMeasure_eq hf hg hd hpos]
  exact ENNReal.toReal_ofReal (div_nonneg (rootDistance_nonneg f g) (Nat.cast_nonneg _))

end RealRooted
