module

public import RealRooted.BasisTransform.TranslationLahMeasureEGF
public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RealRooted.BasisTransform.TranslationLahLogarithmLimits
import RealRooted.BasisTransform.TranslationLahMomentLimits
import RealRooted.BasisTransform.TranslationLahCoefficientLimits
import all RealRooted.BasisTransform.TranslationLahPositiveMeasure
import Mathlib.Tactic

/-!
# The translation--Lah closure classification

We prove both directions of the positive-measure EGF equivalence of issue #2185.
The logarithmic EGF recovers the total Lah time from its quadratic coefficient
and every translation moment from its constant polynomial coefficient. The
first two rows therefore bound the Lah times. Compactness of positive measures
and the explicit two-index coefficient limit passage finish the classification.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial

namespace RealRooted

noncomputable section

/-- The Lah time recovered from the logarithmic row EGF. It depends only on
the first two rows. -/
def translationLahBeta (P : ℕ → ℝ[X]) : ℝ :=
  (PowerSeries.coeff 2 (PowerSeries.logOf (polynomialRowEGF P))).coeff 1

/-- The translation moment recovered from the logarithmic row EGF. -/
def translationLahMoment (P : ℕ → ℝ[X]) (j : ℕ) : ℝ :=
  (PowerSeries.coeff (j + 1) (PowerSeries.logOf (polynomialRowEGF P))).coeff 0

/-- Polynomial row convergence recovers both logarithmic parameter limits. -/
private theorem translationLahWord_parameters_tendsto
    {words : ℕ → List TranslationLahGenerator} {P : ℕ → ℝ[X]}
    (ht : ∀ n k, Tendsto (fun M => (translationLahWordBasis (words M) n).coeff k)
      atTop (𝓝 ((P n).coeff k))) :
    Tendsto (fun M => translationLahWordBeta (words M)) atTop (𝓝 (translationLahBeta P)) ∧
      ∀ j, Tendsto (fun M => ((translationLahWordAtoms (words M)).map
        fun ua => ua.2 * ua.1 ^ j).sum) atTop (𝓝 (translationLahMoment P j)) := by
  have hw (M : ℕ) : polynomialRowEGF (translationLahWordBasis (words M)) =
      translationLahEGFSeries (translationLahWordBeta (words M))
        (translationLahLogSeries (translationLahWordAtoms (words M))) :=
    hasTranslationLahEGF_word (words M)
  have hz (M : ℕ) : PowerSeries.constantCoeff
      (polynomialRowEGF (translationLahWordBasis (words M))) = 1 := by
    rw [hw M]
    exact constantCoeff_translationLahEGFSeries _ (constantCoeff_translationLahLogSeries _)
  have htE := tendsto_polynomialRowEGF_iff.mpr ht
  have hP : PowerSeries.constantCoeff (polynomialRowEGF P) = 1 := by
    ext k
    have h := htE 0 k
    simp_rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hl := tendsto_coeff_coeff_logOf hz hP htE
  constructor
  · have h := hl 2 1
    simp_rw [hw, coeff_one_logOf_translationLahEGFSeries _
      (constantCoeff_translationLahLogSeries _)] at h
    simpa only [translationLahBeta, show (2 : ℕ) = 1 + 1 from rfl,
      coeff_translationLahSubstitutionSeries_succ, pow_one] using h
  · intro j
    have h := hl (j + 1) 0
    simp_rw [hw, coeff_zero_logOf_translationLahEGFSeries _
      (constantCoeff_translationLahLogSeries _), coeff_translationLahLogSeries_succ] at h
    exact h

/-- Every arbitrary coefficientwise limit of valid translation--Lah words has
a finite positive-measure EGF representation on its limiting Lah interval. -/
theorem IsTranslationLahWordClosure.exists_measure
    {P : ℕ → ℝ[X]} (hP : IsTranslationLahWordClosure P) :
    ∃ β : ℝ, ∃ ν : Measure ℝ, 0 ≤ β ∧ IsFiniteMeasure ν ∧
      (∀ᵐ u ∂ν, u ∈ Icc 0 β) ∧ HasTranslationLahMeasureEGF P β ν := by
  obtain ⟨words, hvalid, ht⟩ := hP
  obtain ⟨hβ, hm⟩ := translationLahWord_parameters_tendsto ht
  have hp (M : ℕ) := translationLahParameters_word (hvalid M)
  obtain ⟨ν, hfinite, hsupport, hmoments⟩ :=
    exists_measure_translationLah_moments_of_tendsto hp hβ hm
  have hβ0 : 0 ≤ translationLahBeta P :=
    ge_of_tendsto hβ (.of_forall fun M => (hp M).beta_nonneg)
  refine ⟨translationLahBeta P, ν, hβ0, hfinite, hsupport, ?_⟩
  have hlog : ∀ n, Tendsto
      (fun M => PowerSeries.coeff n (translationLahLogSeries (translationLahWordAtoms (words M))))
      atTop (𝓝 (PowerSeries.coeff n (translationLahMeasureLogSeries ν))) := by
    intro n
    cases n with
    | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_translationLahLogSeries, constantCoeff_translationLahMeasureLogSeries]
        exact tendsto_const_nhds
    | succ j =>
        rw [coeff_translationLahMeasureLogSeries_succ, hmoments j]
        simpa only [coeff_translationLahLogSeries_succ] using hm j
  change polynomialRowEGF P = translationLahEGFSeries _ _
  apply PowerSeries.ext
  intro n
  ext k
  have h := tendsto_translationLahEGFSeries
    (fun M => constantCoeff_translationLahLogSeries (translationLahWordAtoms (words M)))
    (constantCoeff_translationLahMeasureLogSeries ν) hβ hlog n k
  have hw (M : ℕ) : polynomialRowEGF (translationLahWordBasis (words M)) =
      translationLahEGFSeries (translationLahWordBeta (words M))
        (translationLahLogSeries (translationLahWordAtoms (words M))) :=
    hasTranslationLahEGF_word (words M)
  simp_rw [← hw] at h
  exact tendsto_nhds_unique (tendsto_polynomialRowEGF_iff.mpr ht n k) h

/-- The coefficientwise closure of translation--Lah words consists exactly
of the positive-measure EGFs from issue #2185. -/
theorem isTranslationLahWordClosure_iff_exists_measure (P : ℕ → ℝ[X]) :
    IsTranslationLahWordClosure P ↔
      ∃ β : ℝ, ∃ ν : Measure ℝ, 0 ≤ β ∧ IsFiniteMeasure ν ∧
        (∀ᵐ u ∂ν, u ∈ Icc 0 β) ∧ HasTranslationLahMeasureEGF P β ν := by
  constructor
  · exact IsTranslationLahWordClosure.exists_measure
  · rintro ⟨β, ν, hβ, hfinite, hsupport, hEGF⟩
    let := hfinite
    exact hEGF.isTranslationLahWordClosure hβ hsupport

end
end RealRooted
