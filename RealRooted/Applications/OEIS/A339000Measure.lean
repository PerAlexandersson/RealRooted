module

public import RealRooted.Chebyshev.CubicIntegral
public import RealRooted.Chebyshev.CubicMeasure
public import RealRooted.Chebyshev.CubicTransform
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.Tactic

/-!
# The probability measure for A339000

The measure has an endpoint atom and density
`2 sqrt (4/5 - s²) / (π (1-s²))` on `[0, 2/√5]`.
The globally positive denominator below extends this density continuously off
its support. We prove the lower bound required by the general Chebyshev criterion
using the rational parameters `a = 17/45`, `h = 5/9`, `b = 4/5`.

Source: unpublished manuscript, short proof of A339000, Theorem 1 and reduction;
https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace RealRooted.A339000

/-- The right endpoint of the continuous part of the measure. -/
noncomputable def radius : ℝ := 2 / Real.sqrt 5

/-- A continuous nonnegative extension of the density on its support. -/
noncomputable def density (s : ℝ) : ℝ :=
  2 * Real.sqrt (4 / 5 - s ^ 2) / (Real.pi * max (1 / 5) (1 - s ^ 2))

/-- The continuous part of the moment measure. -/
noncomputable def continuousMeasure : Measure ℝ :=
  (volume.restrict (Icc 0 radius)).withDensity (fun s => ENNReal.ofReal (density s))

/-- The A339000 probability measure, with its endpoint atom. -/
noncomputable def momentMeasure : Measure ℝ :=
  ENNReal.ofReal atomMass • Measure.dirac 1 + continuousMeasure

private theorem radius_pos : 0 < radius := by unfold radius; positivity

private theorem radius_sq : radius ^ 2 = 4 / 5 := by
  rw [radius, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private theorem radius_lt_one : radius < 1 := by
  nlinarith [radius_pos, radius_sq]

private theorem density_nonneg (s : ℝ) : 0 ≤ density s := by unfold density; positivity

private theorem density_continuous : Continuous density := by
  unfold density
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro s
    have hm : 0 < max (1 / 5 : ℝ) (1 - s ^ 2) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (mul_pos Real.pi_pos hm).ne'

private theorem density_eq {s : ℝ} (hs : s ∈ Icc 0 radius) :
    density s = 2 * Real.sqrt (4 / 5 - s ^ 2) / (Real.pi * (1 - s ^ 2)) := by
  have hsq : s ^ 2 ≤ 4 / 5 := by nlinarith [hs.1, hs.2, radius_pos, radius_sq]
  rw [density, max_eq_right (by linarith)]

/-- Sine substitution for the continuous part, with an arbitrary continuous test function. -/
theorem integral_density {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0 : ℝ)..radius, density s * f s) =
      ∫ b in (0 : ℝ)..(Real.pi / 2),
        8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) *
          f (2 / Real.sqrt 5 * Real.sin b) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun b => radius * Real.sin b) (f' := fun b => radius * Real.cos b)
    (g := fun s => density s * f s)
    (fun b _ => (Real.hasDerivAt_sin b).const_mul radius)
    (by fun_prop) (density_continuous.mul hf)
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le (by positivity)] at hb
  have hcos := Real.cos_nonneg_of_mem_Icc
    (show b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩)
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have hs : radius * Real.sin b ∈ Icc (0 : ℝ) radius :=
    ⟨mul_nonneg radius_pos.le hsin, mul_le_of_le_one_right radius_pos.le (Real.sin_le_one b)⟩
  have hsqrt : Real.sqrt (4 / 5 - (radius * Real.sin b) ^ 2) = radius * Real.cos b := by
    rw [show (4 / 5 : ℝ) - (radius * Real.sin b) ^ 2 =
      (radius * Real.cos b) ^ 2 by nlinarith [radius_sq, Real.sin_sq_add_cos_sq b],
      Real.sqrt_sq (mul_nonneg radius_pos.le hcos)]
  have hd : 1 - (radius * Real.sin b) ^ 2 = (1 + 4 * Real.cos b ^ 2) / 5 := by
    nlinarith [radius_sq, Real.sin_sq_add_cos_sq b]
  dsimp only [Function.comp_apply]
  rw [density_eq hs, hsqrt, hd]
  have hden : 1 + 4 * Real.cos b ^ 2 ≠ 0 := by positivity
  change _ = _ * f (radius * Real.sin b)
  field_simp
  linear_combination (10 * f (radius * Real.sin b) * Real.cos b ^ 2) * radius_sq

private theorem continuousMeasure_integral (f : ℝ → ℝ) :
    (∫ s, f s ∂continuousMeasure) = ∫ s in Icc 0 radius, density s * f s := by
  rw [continuousMeasure, integral_withDensity_eq_integral_toReal_smul
    (density_continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    simp only [ENNReal.toReal_ofReal (density_nonneg s), smul_eq_mul]

private theorem integral_density_mass :
    (∫ s in Icc 0 radius, density s) = 1 - atomMass := by
  have h := integral_density (f := fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [integral_weight] at h
  rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le radius_pos.le]

private theorem continuousMeasure_mass :
    continuousMeasure univ = ENNReal.ofReal (1 - atomMass) := by
  rw [continuousMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (density_continuous.integrableOn_Icc (a := 0) (b := radius))
      (Filter.Eventually.of_forall density_nonneg), integral_density_mass]

/-- The moment measure has total mass one. -/
instance momentMeasure_isProbabilityMeasure : IsProbabilityMeasure momentMeasure := by
  have ha : 0 ≤ atomMass := (by norm_num : (0 : ℝ) ≤ 17 / 45).trans atomMass_ge
  have hmass : 0 ≤ 1 - atomMass := by
    rw [← integral_density_mass]
    exact integral_nonneg density_nonneg
  constructor
  rw [momentMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (mem_univ (1 : ℝ)), smul_eq_mul, mul_one, continuousMeasure_mass,
    ← ENNReal.ofReal_add ha hmass, add_sub_cancel, ENNReal.ofReal_one]

/-- The measure is supported on the unit interval. -/
theorem momentMeasure_ae_mem : ∀ᵐ s ∂momentMeasure, s ∈ Icc (0 : ℝ) 1 := by
  rw [momentMeasure, ae_add_measure_iff]
  constructor
  · exact Measure.smul_absolutelyContinuous.ae_le (by simp)
  · apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ⟨hs.1, hs.2.trans radius_lt_one.le⟩

/-- Integration against the probability measure in the sine coordinates used by
the native recurrence identification. -/
theorem integral_momentMeasure {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s, f s ∂momentMeasure) = atomMass * f 1 +
      ∫ b in (0 : ℝ)..(Real.pi / 2),
        8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) *
          f (2 / Real.sqrt 5 * Real.sin b) := by
  have hi := ChebyshevTransform.integrable_of_continuous momentMeasure_ae_mem hf
  have hia := hi.mono_measure (show ENNReal.ofReal atomMass • Measure.dirac 1 ≤
    momentMeasure from Measure.le_add_right le_rfl)
  have hic := hi.mono_measure (show continuousMeasure ≤ momentMeasure from
    Measure.le_add_left le_rfl)
  rw [momentMeasure, integral_add_measure hia hic, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (by linarith [atomMass_ge] : 0 ≤ atomMass),
    smul_eq_mul, continuousMeasure_integral, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le radius_pos.le, integral_density hf]

private theorem density_lower {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (4 / 5)) :
    (5 : ℝ) / 9 ≤ density s := by
  have hr : (4 : ℝ) / 5 ≤ radius := by nlinarith [radius_sq, radius_pos]
  rw [density_eq ⟨hs.1, hs.2.trans hr⟩]
  have hd : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  rw [le_div_iff₀ (mul_pos Real.pi_pos hd)]
  have hsq : 0 ≤ 4 / 5 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hroot := Real.sq_sqrt hsq
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hp := mul_nonneg (sq_nonneg s) (show 0 ≤ 3 / 5 - 4 / 5 * s ^ 2 by
    nlinarith [hs.1, hs.2])
  have hbound : ((5 / 9 : ℝ) * (Real.pi * (1 - s ^ 2))) ^ 2 <
      (2 * Real.sqrt (4 / 5 - s ^ 2)) ^ 2 := by
    nlinarith [sq_nonneg (1 - s ^ 2),
      mul_nonneg (show 0 ≤ 10 - Real.pi ^ 2 by linarith) (sq_nonneg (1 - s ^ 2))]
  nlinarith [Real.sqrt_nonneg (4 / 5 - s ^ 2)]

/-- The atom and a uniform subinterval give the strict domination certificate. -/
theorem lowerMeasure_le_momentMeasure :
    ChebyshevTransform.lowerMeasure (17 / 45) (5 / 9) (4 / 5) ≤ momentMeasure := by
  change ENNReal.ofReal (17 / 45 : ℝ) • Measure.dirac 1 +
    ENNReal.ofReal (5 / 9 : ℝ) • volume.restrict (Icc 0 (4 / 5)) ≤
      ENNReal.ofReal atomMass • Measure.dirac 1 + continuousMeasure
  apply add_le_add
  · apply Measure.le_iff.mpr
    intro t _
    simp only [smul_apply, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal atomMass_ge) _
  · rw [← withDensity_const]
    have hsub : Icc (0 : ℝ) (4 / 5) ⊆ Icc 0 radius := by
      intro s hs
      exact ⟨hs.1, hs.2.trans (by nlinarith [radius_sq, radius_pos])⟩
    have hbase : (volume.restrict (Icc (0 : ℝ) (4 / 5))).withDensity
        (fun s => ENNReal.ofReal (density s)) ≤ continuousMeasure := by
      apply Measure.le_iff.mpr
      intro t ht
      rw [continuousMeasure, withDensity_apply _ ht, withDensity_apply _ ht]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl
        (Measure.restrict_mono hsub le_rfl)) le_rfl
    apply (withDensity_mono ?_).trans hbase
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ENNReal.ofReal_le_ofReal (density_lower hs)

/-- The rational certificate satisfies the strict hypothesis of the general theorem. -/
theorem strict_domination :
    (1 : ℝ) < 2 * (17 / 45) + (5 / 9) * (4 / 5 - 1 / Real.pi) := by
  have hpi := Real.pi_gt_three
  have hinv : 1 / Real.pi < (1 : ℝ) / 3 := by
    exact one_div_lt_one_div_of_lt (by norm_num) hpi
  linarith

/-- The moment transform for A339000 has simple roots in all the Chebyshev gaps. -/
theorem momentRow_roots (n : ℕ) :
    (ChebyshevTransform.momentRow momentMeasure n).natDegree = n ∧
      (ChebyshevTransform.momentRow momentMeasure n).Splits ∧
      (ChebyshevTransform.momentRow momentMeasure n).roots.Nodup ∧
      (∀ z ∈ (ChebyshevTransform.momentRow momentMeasure n).roots, z ∈ Ioo (-4 : ℝ) 0) ∧
      ∀ j : Fin n, ∃! z,
        z ∈ Ioo (ChebyshevTransform.grid n (j + 1)) (ChebyshevTransform.grid n j) ∧
          (ChebyshevTransform.momentRow momentMeasure n).IsRoot z :=
  ChebyshevTransform.momentRow_roots momentMeasure_ae_mem (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) lowerMeasure_le_momentMeasure strict_domination n

end RealRooted.A339000
