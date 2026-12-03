module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Geometry of the cubic recurrence

The parametrization used in the unpublished manuscript `A361357: Noncrossing
caterpillars by diameter`, with the corrections in its referee report.
-/

@[expose] public section

namespace RealRooted.CubicRecurrence

open Real Set

/-- The modulus of the conjugate characteristic roots. -/
noncomputable def radius (θ : ℝ) : ℝ := 2 * cos ((π - θ) / 3)

/-- The square modulus parameter. -/
noncomputable def parameter (θ : ℝ) : ℝ := radius θ ^ 2

/-- The negative real coordinate of the cubic parametrization. -/
noncomputable def coordinate (u : ℝ) : ℝ := -(u - 1) ^ 3 / u

/-- The modulus increases strictly on the closed phase interval. -/
theorem radius_strictMonoOn : StrictMonoOn radius (Icc 0 π) := by
  intro x hx y hy hxy
  change 0 ≤ x ∧ x ≤ π at hx
  change 0 ≤ y ∧ y ≤ π at hy
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 2)
  exact strictAntiOn_cos ⟨by linarith [hy.2], by linarith [hy.1, pi_pos]⟩
    ⟨by linarith [hx.2], by linarith [hx.1, pi_pos]⟩ (by linarith)

/-- The modulus at the right endpoint is two. -/
theorem radius_pi : radius π = 2 := by simp [radius]

/-- The modulus at the left endpoint is one. -/
theorem radius_zero : radius 0 = 1 := by
  simp [radius, cos_pi_div_three]

/-- The open phase interval gives modulus strictly between one and two. -/
theorem radius_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : radius θ ∈ Ioo 1 2 := by
  constructor
  · simpa only [radius_zero] using
      radius_strictMonoOn ⟨le_rfl, pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  · simpa only [radius_pi] using
      radius_strictMonoOn ⟨hθ.1.le, hθ.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hθ.2

/-- The square modulus lies in the interval `(1,4)`. -/
theorem parameter_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : parameter θ ∈ Ioo 1 4 := by
  have h := radius_mem hθ
  dsimp [parameter]
  constructor <;> nlinarith [h.1, h.2]

/-- The triple-angle identity supplies the sum of the conjugate roots. -/
theorem radius_cos (θ : ℝ) :
    2 * radius θ * cos θ = parameter θ * (3 - parameter θ) := by
  have h := cos_three_mul ((π - θ) / 3)
  rw [show 3 * ((π - θ) / 3) = π - θ by ring, cos_pi_sub] at h
  dsimp [radius, parameter]
  have hc : cos θ = -(4 * cos ((π - θ) / 3) ^ 3 -
      3 * cos ((π - θ) / 3)) := by linarith
  rw [hc]
  ring

/-- The negative coordinate decreases strictly on the square-modulus interval. -/
theorem coordinate_strictAntiOn : StrictAntiOn coordinate (Ioi 1) := by
  intro u hu v hv huv
  change 1 < u at hu
  change 1 < v at hv
  dsimp [coordinate]
  apply (div_lt_div_iff₀ (by linarith : 0 < v) (by linarith : 0 < u)).mpr
  have h : 0 < (v - u) * (u * v * (u + v - 3) + 1) := by
    have hpos : 0 < u * v * (u + v - 3) + 1 := by
      nlinarith [mul_pos (by linarith : 0 < u - 1) (by linarith : 0 < v - 1),
        mul_pos (by linarith : 0 < u - 1) (sq_pos_of_pos (by linarith : 0 < v - 1)),
        mul_pos (by linarith : 0 < v - 1) (sq_pos_of_pos (by linarith : 0 < u - 1))]
    exact mul_pos (sub_pos.mpr huv) hpos
  nlinarith

/-- All sample coordinates lie in the interval on which the perturbation is bounded. -/
theorem coordinate_mem {u : ℝ} (hu : u ∈ Ioo 1 4) :
    coordinate u ∈ Ioo (-(27 / 4)) 0 := by
  constructor
  · have h := coordinate_strictAntiOn hu.1 (by norm_num : (4 : ℝ) ∈ Ioi 1) hu.2
    norm_num [coordinate] at h ⊢
    exact h
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (sub_pos.mpr hu.1) 3))
      (by linarith [hu.1])

end RealRooted.CubicRecurrence
