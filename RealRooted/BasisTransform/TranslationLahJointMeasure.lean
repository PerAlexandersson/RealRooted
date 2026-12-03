module

public import RealRooted.BasisTransform.TranslationLahMeasureEGF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# The measure for the joint translation--Lah flow

For positive Lah time the measure has constant density `a / b` on `[0, b]`.
At zero Lah time it is the translation atom of mass `a` at zero. Its moments
are `a b^j / (j + 1)` in both cases (issue #2185).
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set

namespace RealRooted

noncomputable section

/-- The constant-density measure for the joint flow, with its translation
atom at the zero Lah boundary. -/
def translationLahJointMeasure (a b : ℝ) : Measure ℝ :=
  if b = 0 then ENNReal.ofReal a • Measure.dirac 0
  else ENNReal.ofReal (a / b) • volume.restrict (Icc 0 b)

/-- At zero Lah time the joint-flow measure is the translation atom. -/
theorem translationLahJointMeasure_zero (a : ℝ) :
    translationLahJointMeasure a 0 = ENNReal.ofReal a • Measure.dirac 0 := by
  simp [translationLahJointMeasure]

/-- At positive Lah time the joint-flow measure has constant density `a / b`. -/
theorem translationLahJointMeasure_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    translationLahJointMeasure a b =
      ENNReal.ofReal (a / b) • volume.restrict (Icc 0 b) := by
  simp [translationLahJointMeasure, hb.ne']

/-- The joint-flow measure is finite, including at the translation boundary. -/
instance instIsFiniteMeasureTranslationLahJointMeasure (a b : ℝ) :
    IsFiniteMeasure (translationLahJointMeasure a b) := by
  unfold translationLahJointMeasure
  split
  · exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  · exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The joint-flow measure is supported on the prescribed Lah interval. -/
theorem ae_mem_Icc_translationLahJointMeasure (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ u ∂translationLahJointMeasure a b, u ∈ Icc 0 b := by
  by_cases hb0 : b = 0
  · subst b
    rw [translationLahJointMeasure_zero]
    apply ae_smul_measure _ _
    simp
  · rw [translationLahJointMeasure, ite_eq_right hb0]
    exact ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- All moments of the joint-flow measure, including total mass and the zero
Lah boundary, have one formula. -/
theorem integral_pow_translationLahJointMeasure {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (j : ℕ) :
    (∫ u : ℝ, u ^ j ∂translationLahJointMeasure a b) = a * b ^ j / (j + 1) := by
  by_cases hb0 : b = 0
  · subst b
    rw [translationLahJointMeasure_zero, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal ha]
    cases j <;> simp
  · rw [translationLahJointMeasure, ite_eq_right hb0, integral_smul_measure,
      ENNReal.toReal_ofReal (div_nonneg ha hb), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hb, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero j), sub_zero]
    rw [pow_succ]
    simp only [smul_eq_mul]
    field_simp

/-- The logarithm of the joint-flow prefactor solves its rational ODE. -/
theorem derivative_translationLahJointMeasure_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - PowerSeries.C b * PowerSeries.X) *
      PowerSeries.derivative (translationLahMeasureLogSeries (translationLahJointMeasure a b)) =
      PowerSeries.C a := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul]
  cases n with
  | zero =>
      rw [map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_derivative,
        coeff_translationLahMeasureLogSeries_succ,
        integral_pow_translationLahJointMeasure ha hb]
      simp
  | succ n =>
      simp only [map_sub, PowerSeries.coeff_derivative,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        coeff_translationLahMeasureLogSeries_succ,
        integral_pow_translationLahJointMeasure ha hb, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ite_false, mul_assoc, Nat.cast_add, Nat.cast_one]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [pow_succ]
      field_simp
      ring

end
end RealRooted
