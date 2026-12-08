module

public import RealRooted.Recurrence.CubicGeometry
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Uniform growth at cubic phase samples

The concavity estimate from the unpublished A361357 manuscript and its referee report.
-/

public section

namespace RealRooted.CubicRecurrence

open Real Set

private theorem radius_pos {θ : ℝ} (hθ : θ ∈ Icc 0 π) : 0 < radius θ := by
  have h := radius_strictMonoOn.monotoneOn ⟨le_rfl, pi_pos.le⟩ hθ hθ.1
  rw [radius_zero] at h
  linarith

private theorem log_radius_hasDerivAt {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    HasDerivAt (fun x => log (radius x)) (tan ((π - θ) / 3) / 3) θ := by
  have h := (((hasDerivAt_const θ π).sub (hasDerivAt_id θ)).div_const 3).cos
  have h' := (h.const_mul 2).log (ne_of_gt (radius_pos hθ))
  convert h' using 1
  · rfl
  · rw [tan_eq_sin_div_cos]
    dsimp [radius]
    ring

/-- The logarithm of the modulus is concave on the full phase interval. -/
theorem log_radius_concaveOn : ConcaveOn ℝ (Icc 0 π) (fun θ => log (radius θ)) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) ?_ ?_ ?_
  · exact (continuous_const.mul (continuous_cos.comp
      ((continuous_const.sub continuous_id).div_const 3))).continuousOn.log
        (fun θ hθ => ne_of_gt (radius_pos hθ))
  · intro θ hθ
    exact (log_radius_hasDerivAt (interior_subset hθ)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(log_radius_hasDerivAt (interior_subset hx)).deriv,
      (log_radius_hasDerivAt (interior_subset hy)).deriv]
    have hx' := interior_subset hx
    have hy' := interior_subset hy
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3)
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact (tan_lt_tan_of_nonneg_of_lt_pi_div_two
        (by linarith [hy'.2]) (by linarith [hx'.1, pi_pos]) (by linarith)).le

private theorem log_radius_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    0 ≤ log (radius θ) := by
  apply log_nonneg
  simpa only [radius_zero] using
    radius_strictMonoOn.monotoneOn ⟨le_rfl, pi_pos.le⟩ hθ hθ.1

/-- Concavity bounds the growth at every sample to the left of a fixed phase. -/
theorem radius_pow_le_of_phase_le {θ b : ℝ} {n m : ℕ}
    (hθ : θ ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (hθb : θ ≤ b)
    (hm : (m : ℝ) * b ≤ (n : ℝ) * θ) :
    radius b ^ m ≤ radius θ ^ n := by
  have hbpos := hb.1
  have hchord := log_radius_concaveOn.2
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    ⟨hb.1.le, hb.2.le⟩ (by have := (div_le_one hbpos).mpr hθb; linarith :
      0 ≤ 1 - θ / b) (div_nonneg hθ.1.le hbpos.le) (by ring : 1 - θ / b + θ / b = 1)
  have heq : (1 - θ / b) • (0 : ℝ) + (θ / b) • b = θ := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hbpos)]
  rw [heq] at hchord
  dsimp only at hchord
  rw [radius_zero, log_one] at hchord
  simp only [smul_eq_mul, mul_zero, zero_add] at hchord
  have hprod : θ * log (radius b) ≤ b * log (radius θ) := by
    have := (div_le_iff₀ hbpos).mp (by
      simpa only [div_mul_eq_mul_div] using hchord)
    nlinarith [div_mul_cancel₀ θ (ne_of_gt hbpos)]
  have hlog : (m : ℝ) * log (radius b) ≤ (n : ℝ) * log (radius θ) := by
    have h₁ := mul_le_mul_of_nonneg_right hm
      (log_radius_nonneg ⟨hb.1.le, hb.2.le⟩)
    have h₂ := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith
  exact (log_le_log_iff (pow_pos (radius_pos ⟨hb.1.le, hb.2.le⟩) m)
    (pow_pos (radius_pos ⟨hθ.1.le, hθ.2.le⟩) n)).mp (by
      simpa only [log_pow] using hlog)

/-- Every sample of order at least four has modulus power at least four. -/
theorem four_le_radius_pow {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo 0 π)
    (hn : 4 ≤ n) (hsample : π ≤ (n : ℝ) * θ) : 4 ≤ radius θ ^ n := by
  have hvalue : radius (π / 4) ^ 4 = 4 := by
    rw [radius, show (π - π / 4) / 3 = π / 4 by ring, cos_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hvalue]
  by_cases h : θ ≤ π / 4
  · exact radius_pow_le_of_phase_le hθ ⟨by positivity, by linarith [pi_pos]⟩ h
      (by linarith)
  · have hmono := radius_strictMonoOn.monotoneOn
      (show π / 4 ∈ Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
      ⟨hθ.1.le, hθ.2.le⟩ (le_of_not_ge h)
    exact (pow_le_pow_left₀ (radius_pos ⟨by positivity, by linarith [pi_pos]⟩).le
      hmono 4).trans (pow_le_pow_right₀ (radius_mem hθ).1.le hn)

private theorem parameter_pi_div_eight : (22 / 15 : ℝ) < parameter (π / 8) := by
  have h := cos_two_mul ((π - π / 8) / 3)
  rw [show 2 * ((π - π / 8) / 3) = π / 3 + π / 4 by ring,
    cos_add, cos_pi_div_three, sin_pi_div_three, cos_pi_div_four, sin_pi_div_four] at h
  have hprod : sqrt 3 * sqrt 2 = sqrt 6 := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hs2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs6 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have hlo : (7 / 5 : ℝ) < sqrt 2 := by nlinarith [sqrt_nonneg 2]
  have hhi : sqrt 6 < (49 / 20 : ℝ) := by nlinarith [sqrt_nonneg 6]
  dsimp [parameter, radius]
  nlinarith

/-- On the first parameter interval the sharper modulus bound is `23/5`. -/
theorem first_interval_le_radius_pow {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo 0 π)
    (hu : parameter θ ≤ 4 / 3) (hsample : π ≤ (n : ℝ) * θ) :
    (23 / 5 : ℝ) ≤ radius θ ^ n := by
  have hb : π / 8 ∈ Ioo (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
  have hθb : θ ≤ π / 8 := by
    by_contra h
    have hmono := radius_strictMonoOn.monotoneOn ⟨hb.1.le, hb.2.le⟩
      ⟨hθ.1.le, hθ.2.le⟩ (le_of_not_ge h)
    have hsq := pow_le_pow_left₀ (radius_pos ⟨hb.1.le, hb.2.le⟩).le hmono 2
    have hbound := parameter_pi_div_eight
    dsimp [parameter] at hu hbound
    linarith
  have hg := radius_pow_le_of_phase_le hθ hb hθb
    (show (8 : ℝ) * (π / 8) ≤ (n : ℝ) * θ by linarith)
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 22 / 15)
    parameter_pi_div_eight.le 4
  have heq : parameter (π / 8) ^ 4 = radius (π / 8) ^ 8 := by
    dsimp [parameter]
    ring
  rw [heq] at hp
  exact (by norm_num : (23 / 5 : ℝ) ≤ (22 / 15) ^ 4).trans (hp.trans hg)

/-- On the last parameter interval the modulus power is at least nine. -/
theorem last_interval_le_radius_pow {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo 0 π)
    (hn : 4 ≤ n) (hu : 3 < parameter θ) : 9 ≤ radius θ ^ n := by
  have h := pow_le_pow_right₀ (radius_mem hθ).1.le hn
  have heq : radius θ ^ 4 = parameter θ ^ 2 := by dsimp [parameter]; ring
  rw [heq] at h
  nlinarith

end RealRooted.CubicRecurrence
