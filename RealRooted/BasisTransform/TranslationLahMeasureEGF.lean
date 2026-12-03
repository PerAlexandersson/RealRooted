module

public import RealRooted.BasisTransform.TranslationLahCoefficientLimits
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.PowerSeries.Log
import RealRooted.BasisTransform.TranslationLahMeasureApproximation
public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
import all RealRooted.BasisTransform.TranslationLahPositiveMeasure
import Mathlib.Tactic

/-!
# Positive-measure translation--Lah generating functions

The formal logarithm is specified by the moments of a finite positive measure,
as in issue #2185. Atomic approximation and coefficientwise continuity give the
passage from a measure representation to actual finite words.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Polynomial

namespace RealRooted

noncomputable section

/-- The formal integral of `z / (1 - u z)` against a positive measure.
Its coefficient of degree `j + 1` is the `j`th moment. -/
def translationLahMeasureLogSeries (ν : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ∫ u : ℝ, u ^ (n - 1) ∂ν

/-- The measure logarithm has zero constant coefficient. -/
theorem constantCoeff_translationLahMeasureLogSeries (ν : Measure ℝ) :
    PowerSeries.constantCoeff (translationLahMeasureLogSeries ν) = 0 := by
  simp [translationLahMeasureLogSeries]

/-- The positive-degree coefficients of the measure logarithm are moments. -/
theorem coeff_translationLahMeasureLogSeries_succ (ν : Measure ℝ) (j : ℕ) :
    PowerSeries.coeff (j + 1) (translationLahMeasureLogSeries ν) =
      ∫ u : ℝ, u ^ j ∂ν := by
  simp [translationLahMeasureLogSeries]

/-- The positive-measure EGF identity in the translation--Lah classification.
Finiteness and interval support of the measure are separate hypotheses. -/
def HasTranslationLahMeasureEGF (P : ℕ → ℝ[X]) (β : ℝ) (ν : Measure ℝ) : Prop :=
  polynomialRowEGF P = translationLahEGFSeries β (translationLahMeasureLogSeries ν)

/-- The measure representation supplies the prefactor and its formal
logarithmic moment identities exactly as stated in issue #2185. -/
theorem HasTranslationLahMeasureEGF.exists_prefactor
    {P : ℕ → ℝ[X]} {β : ℝ} {ν : Measure ℝ} (h : HasTranslationLahMeasureEGF P β ν) :
    ∃ A : PowerSeries ℝ, PowerSeries.constantCoeff A = 1 ∧
      polynomialRowEGF P = A.map C *
        (PowerSeries.exp ℝ[X]).subst
          (PowerSeries.C X * (translationLahSubstitutionSeries β).map C) ∧
      ∀ j, PowerSeries.coeff (j + 1) (PowerSeries.logOf A) = ∫ u : ℝ, u ^ j ∂ν := by
  let L := translationLahMeasureLogSeries ν
  let A := (PowerSeries.exp ℝ).subst L
  have hL : PowerSeries.constantCoeff L = 0 := constantCoeff_translationLahMeasureLogSeries ν
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hL
  have hlog : PowerSeries.logOf A = L := by
    have hone : (1 : PowerSeries ℝ).subst L = 1 := by
      rw [← PowerSeries.coe_substAlgHom hs, map_one]
    have he : A - 1 = (PowerSeries.exp ℝ - 1).subst L := by
      rw [PowerSeries.subst_sub hs, hone]
    rw [PowerSeries.logOf_eq, he,
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
      PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hs]
  refine ⟨A, ?_, h, fun j => ?_⟩
  · rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hL,
      PowerSeries.constantCoeff_exp, map_one]
  · rw [hlog]
    exact coeff_translationLahMeasureLogSeries_succ ν j

/-- A positive-measure EGF supported on `[0, β]` is a coefficientwise limit of
valid finite translation--Lah words. Both row and EGF coefficients converge. -/
theorem HasTranslationLahMeasureEGF.isTranslationLahWordClosure
    {P : ℕ → ℝ[X]} {β : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    (h : HasTranslationLahMeasureEGF P β ν) (hβ : 0 ≤ β)
    (hsupport : ∀ᵐ u ∂ν, u ∈ Icc 0 β) : IsTranslationLahWordClosure P := by
  classical
  obtain ⟨atoms, hparams, hmoments⟩ :=
    exists_translationLahParameters_moments_tendsto hβ hsupport
  choose words hvalid htime hatoms using fun M => (hparams M).exists_word
  unfold IsTranslationLahWordClosure
  refine ⟨words, hvalid, tendsto_polynomialRowEGF_iff.mp ?_⟩
  have heq (M : ℕ) : polynomialRowEGF (translationLahWordBasis (words M)) =
      translationLahEGFSeries β (translationLahLogSeries (atoms M)) := by
    have hw := hasTranslationLahEGF_word (words M)
    rw [htime M, hatoms M] at hw
    exact hw
  intro n k
  simp_rw [heq]
  rw [show polynomialRowEGF P = _ from h]
  apply tendsto_translationLahEGFSeries (fun M => constantCoeff_translationLahLogSeries _)
    (constantCoeff_translationLahMeasureLogSeries ν) tendsto_const_nhds
  intro j
  cases j with
  | zero =>
      simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_translationLahLogSeries, constantCoeff_translationLahMeasureLogSeries]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | succ j =>
      simpa only [coeff_translationLahLogSeries_succ,
        coeff_translationLahMeasureLogSeries_succ] using hmoments j

end
end RealRooted
