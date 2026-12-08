module

public import RealRooted.BasisTransform.TranslationLahPositiveMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RealRooted.Mathlib.MeasureTheory.Measure.CompactMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-!
# Moment limits with a varying Lah parameter

Issue #2185 needs compactness when the supporting intervals vary. We clamp
atoms to the limiting interval. The error in the `j`th moment is bounded by
the change of endpoint times a fixed power bound and the total mass. The
compact-moment theorem then supplies a measure on the exact limiting interval,
including when that interval is a singleton.
-/

public section

open MeasureTheory Set Filter Topology

namespace RealRooted

noncomputable section

/-- Projection to a nonnegative compact interval. -/
private def translationLahIntervalPoint {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) : Icc (0 : ℝ) β :=
  ⟨max 0 (min u β), le_max_left _ _, max_le hβ (min_le_right _ _)⟩

/-- A weighted atom of the clamped measure. -/
private def translationLahIntervalAtom {β : ℝ} (hβ : 0 ≤ β) (u a : ℝ) :
    FiniteMeasure (Icc (0 : ℝ) β) :=
  ⟨ENNReal.ofReal a • Measure.dirac (translationLahIntervalPoint hβ u),
    Measure.smul_finite _ ENNReal.ofReal_ne_top⟩

/-- The clamped atomic measure, with negative weights discarded. -/
private def translationLahIntervalMeasure {β : ℝ} (hβ : 0 ≤ β) :
    List (ℝ × ℝ) → FiniteMeasure (Icc (0 : ℝ) β)
  | [] => 0
  | (u, a) :: atoms =>
      translationLahIntervalAtom hβ u a + translationLahIntervalMeasure hβ atoms

/-- Powers are integrable on the compact interval. -/
private theorem translationLahInterval_integrable_pow
    {β : ℝ} (μ : Measure (Icc (0 : ℝ) β)) [IsFiniteMeasure μ] (j : ℕ) :
    Integrable (fun x : Icc (0 : ℝ) β => (x : ℝ) ^ j) μ := by
  exact (BoundedContinuousFunction.mkOfCompact
    (⟨fun x : Icc (0 : ℝ) β => (x : ℝ) ^ j, continuous_subtype_val.pow j⟩)).integrable μ

/-- Integrating a power gives the clamped weighted moment. -/
private theorem integral_translationLahIntervalMeasure
    {β : ℝ} (hβ : 0 ≤ β) {atoms : List (ℝ × ℝ)}
    (ha : ∀ ua ∈ atoms, 0 ≤ ua.2) (j : ℕ) :
    (∫ x : Icc (0 : ℝ) β, (x : ℝ) ^ j
      ∂(translationLahIntervalMeasure hβ atoms : Measure _)) =
      (atoms.map fun ua => ua.2 * (max 0 (min ua.1 β)) ^ j).sum := by
  induction atoms with
  | nil => simp [translationLahIntervalMeasure]
  | cons ua atoms ih =>
      rw [translationLahIntervalMeasure, FiniteMeasure.toMeasure_add,
        integral_add_measure (translationLahInterval_integrable_pow _ j)
          (translationLahInterval_integrable_pow _ j)]
      change (∫ x : Icc (0 : ℝ) β, (x : ℝ) ^ j
        ∂(ENNReal.ofReal ua.2 • Measure.dirac (translationLahIntervalPoint hβ ua.1))) + _ = _
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha ua (by simp))]
      rw [ih (fun va hva => ha va (by simp [hva]))]
      rfl

/-- A power changes by at most a fixed Lipschitz bound when the interval
endpoint changes. -/
private theorem translationLahInterval_pow_sub_le
    {u β b B : ℝ} (hu : 0 ≤ u) (hub : u ≤ b) (hbB : b ≤ B)
    (hβ : 0 ≤ β) (hβB : β ≤ B) (j : ℕ) :
    |(max 0 (min u β)) ^ j - u ^ j| ≤ |b - β| * j * B ^ (j - 1) := by
  have hv : 0 ≤ min u β := le_min hu hβ
  rw [max_eq_right hv]
  have hdist : |min u β - u| ≤ |b - β| := by
    by_cases h : u ≤ β
    · simp [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), abs_sub_comm]
      rw [abs_of_nonneg (by linarith : 0 ≤ u - β),
        abs_of_nonneg (by linarith : 0 ≤ b - β)]
      linarith
  calc
    |min u β ^ j - u ^ j| ≤ |min u β - u| * j *
        max |min u β| |u| ^ (j - 1) := abs_pow_sub_pow_le ..
    _ ≤ |b - β| * j * B ^ (j - 1) := by
      gcongr
      · rw [abs_of_nonneg hv, abs_of_nonneg hu]
        exact max_le ((min_le_right _ _).trans hβB) (hub.trans hbB)

/-- The clamping error is bounded by total mass times the endpoint error. -/
private theorem translationLahInterval_moment_sub_le
    {β b B : ℝ} (hβ : 0 ≤ β) (hbB : b ≤ B) (hβB : β ≤ B)
    {atoms : List (ℝ × ℝ)}
    (ha : ∀ ua ∈ atoms, 0 ≤ ua.1 ∧ ua.1 ≤ b ∧ 0 ≤ ua.2) (j : ℕ) :
    |(atoms.map (fun ua => ua.2 * (max 0 (min ua.1 β)) ^ j)).sum -
      (atoms.map (fun ua => ua.2 * ua.1 ^ j)).sum| ≤
      (|b - β| * j * B ^ (j - 1)) * (atoms.map (fun ua => ua.2)).sum := by
  induction atoms with
  | nil => simp
  | cons ua atoms ih =>
      obtain ⟨hu, hub, hw⟩ := ha ua (by simp)
      have ht := ih (fun va hva => ha va (by simp [hva]))
      simp only [List.map_cons, List.sum_cons]
      calc
        _ = |ua.2 * ((max 0 (min ua.1 β)) ^ j - ua.1 ^ j) +
            ((atoms.map (fun va => va.2 * (max 0 (min va.1 β)) ^ j)).sum -
              (atoms.map (fun va => va.2 * va.1 ^ j)).sum)| := by congr 1; ring
        _ ≤ |ua.2 * ((max 0 (min ua.1 β)) ^ j - ua.1 ^ j)| +
            |(atoms.map (fun va => va.2 * (max 0 (min va.1 β)) ^ j)).sum -
              (atoms.map (fun va => va.2 * va.1 ^ j)).sum| := abs_add_le _ _
        _ ≤ ua.2 * (|b - β| * j * B ^ (j - 1)) +
            (|b - β| * j * B ^ (j - 1)) * (atoms.map (fun va => va.2)).sum := by
          rw [abs_mul, abs_of_nonneg hw]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (translationLahInterval_pow_sub_le hu hub hbB hβ hβB j) hw) ht
        _ = _ := by ring

/-- Limits of reachable atomic moments have a finite positive representing
measure supported on the limiting interval, even when its endpoint is zero. -/
theorem exists_measure_translationLah_moments_of_tendsto
    {βs : ℕ → ℝ} {β : ℝ} {atoms : ℕ → List (ℝ × ℝ)} {m : ℕ → ℝ}
    (hp : ∀ M, TranslationLahParameters (βs M) (atoms M))
    (hβ : Tendsto βs atTop (𝓝 β))
    (hm : ∀ j, Tendsto (fun M => ((atoms M).map fun ua => ua.2 * ua.1 ^ j).sum)
      atTop (𝓝 (m j))) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ (∀ᵐ u ∂ν, u ∈ Icc 0 β) ∧
      ∀ j, (∫ u : ℝ, u ^ j ∂ν) = m j := by
  have hβ0 : 0 ≤ β := ge_of_tendsto hβ (.of_forall fun M => (hp M).beta_nonneg)
  obtain ⟨C, hC⟩ := hβ.isBoundedUnder_le.bddAbove_range
  let B := max C β
  have hbB (M : ℕ) : βs M ≤ B := (hC (mem_range_self M)).trans (le_max_left _ _)
  have hβB : β ≤ B := le_max_right _ _
  apply exists_measure_moments_Icc_of_tendsto
    (fun M => translationLahIntervalMeasure hβ0 (atoms M)) m
  intro j
  simp_rw [integral_translationLahIntervalMeasure hβ0
    (fun ua hua => ((hp _).atom_mem_Icc hua).2.2)]
  have hmass : Tendsto (fun M => ((atoms M).map fun ua => ua.2).sum)
      atTop (𝓝 (m 0)) := by simpa only [pow_zero, mul_one] using hm 0
  have herr : Tendsto (fun M => (|βs M - β| * j * B ^ (j - 1)) *
      ((atoms M).map fun ua => ua.2).sum) atTop (𝓝 0) := by
    simpa using (((hβ.sub_const β).abs.mul_const (j : ℝ)).mul_const
      (B ^ (j - 1))).mul hmass
  have hdiff : Tendsto (fun M =>
      ((atoms M).map (fun ua => ua.2 * (max 0 (min ua.1 β)) ^ j)).sum -
      ((atoms M).map (fun ua => ua.2 * ua.1 ^ j)).sum) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun M => ?_) herr
    rw [Real.norm_eq_abs]
    exact translationLahInterval_moment_sub_le hβ0 (hbB M) hβB
      (fun ua hua => (hp M).atom_mem_Icc hua) j
  have ht := hdiff.add (hm j)
  simpa only [sub_add_cancel, zero_add] using ht

end
end RealRooted
