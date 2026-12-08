module

public import RealRooted.OperatorMatrix.CouplingThresholds
import Mathlib.Tactic

/-!
# Exact coupling thresholds with proportional endpoint coefficients

For `J(t) = a² + j t + b² t²` and
`S(t) = theta a² + s t + theta b² t²`, the two endpoint coefficients
occupy the same fraction `theta` of those of `J`. The square
`E(t) = (a - b t)²` gives

* `J(t) = (j + 2 a b) t + E(t)`;
* `S(t) = (s + 2 theta a b) t + theta E(t)`.

When `a,b > 0`, the ray criterion is determined by the single ray
`t = a / b`, where `E` vanishes. The existing boundary theorem covers
`a b = 0`. Together they give an exact distance formula, without a
stationary-point search, whenever `j + 2 a b > 0`.

The common-remainder lemma is independent of quadratic data. These are
scalar statements about `CouplingRayCriterion`; they do not assert the
operator-preservation equivalence still open in RealRooted issue #2150.
-/

public section

namespace RealRooted.OperatorMatrix

/-- Adding a nonnegative remainder to one side moves that side toward the
admissible interval and increases the quadratic bound. -/
private theorem raySide_of_nonneg_remainder {p h w t e theta : ℝ}
    (hw : 0 ≤ w) (ht : 0 < t) (he : 0 ≤ e) (htheta : 0 ≤ theta)
    (hp : 0 ≤ p ∨ p ^ 2 ≤ 4 * w * h) :
    0 ≤ p * t + theta * e ∨
      (p * t + theta * e) ^ 2 ≤ 4 * w * t * (h * t + e) := by
  rcases hp with hp | hp
  · left
    positivity
  by_cases hsum : 0 ≤ p * t + theta * e
  · exact Or.inl hsum
  right
  have hleft : 0 ≤ -(p * t + theta * e) := by linarith
  have hbound : -(p * t + theta * e) ≤ -p * t := by
    nlinarith [mul_nonneg htheta he]
  have hright : 0 ≤ -p * t := hleft.trans hbound
  have hsq := (sq_le_sq₀ hleft hright).mpr hbound
  calc
    (p * t + theta * e) ^ 2 = (-(p * t + theta * e)) ^ 2 := by ring
    _ ≤ (-p * t) ^ 2 := hsq
    _ = p ^ 2 * t ^ 2 := by ring
    _ ≤ (4 * w * h) * t ^ 2 := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
    _ ≤ 4 * w * t * (h * t + e) := by
      nlinarith [mul_nonneg (mul_nonneg hw ht.le) he]

/-- A positive rescaling of one scalar side of the ray test can be cancelled. -/
private theorem raySide_of_pos_rescaling {p h w t : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p * t ∨ (p * t) ^ 2 ≤ 4 * w * t * (h * t)) :
    0 ≤ p ∨ p ^ 2 ≤ 4 * w * h := by
  rcases hp with hp | hp
  · left
    exact nonneg_of_mul_nonneg_left hp ht
  · right
    have hmul : t ^ 2 * p ^ 2 ≤ t ^ 2 * (4 * w * h) := by
      convert hp using 1 <;> ring
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ht)

/-- If `J = h t + E` and `S = c t + theta E` with `E ≥ 0`,
`0 ≤ theta ≤ 1`, and `E` vanishing on one positive ray, that ray determines
the complete coupling criterion. -/
theorem couplingRayCriterion_iff_common_remainder
    {J S E : ℝ → ℝ} {h c theta w tau : ℝ}
    (hw : 0 ≤ w) (htheta₀ : 0 ≤ theta) (htheta₁ : theta ≤ 1)
    (htau : 0 < tau) (hE : ∀ t, 0 < t → 0 ≤ E t)
    (hJ : ∀ t, 0 < t → J t = h * t + E t)
    (hS : ∀ t, 0 < t → S t = c * t + theta * E t)
    (hEtau : E tau = 0) :
    CouplingRayCriterion J S w ↔
      (0 ≤ c ∨ c ^ 2 ≤ 4 * w * h) ∧
        (c ≤ h ∨ (h - c) ^ 2 ≤ 4 * w * h) := by
  constructor
  · intro hcriterion
    have hray := hcriterion tau htau
    rw [hJ tau htau, hS tau htau, hEtau] at hray
    simp only [mul_zero, add_zero] at hray
    constructor
    · exact raySide_of_pos_rescaling htau hray.1
    · have hupper :
          0 ≤ (h - c) * tau ∨
            ((h - c) * tau) ^ 2 ≤ 4 * w * tau * (h * tau) := by
        rcases hray.2 with hle | hsq
        · left
          nlinarith
        · right
          convert hsq using 1
          ring
      rcases raySide_of_pos_rescaling htau hupper with hle | hsq
      · exact Or.inl (sub_nonneg.mp hle)
      · exact Or.inr hsq
  · rintro ⟨hlower, hupper⟩ t ht
    rw [hJ t ht, hS t ht]
    constructor
    · exact raySide_of_nonneg_remainder hw ht (hE t ht) htheta₀ hlower
    · have hupper' : 0 ≤ h - c ∨ (h - c) ^ 2 ≤ 4 * w * h := by
        simpa only [sub_nonneg] using hupper
      have hu := raySide_of_nonneg_remainder hw ht (hE t ht)
        (sub_nonneg.mpr htheta₁) hupper'
      rcases hu with hu | hu
      · left
        nlinarith
      · right
        convert hu using 1
        ring

/-- Proportional endpoint coefficients give an exact scalar test on the
whole nonnegative endpoint cone, including either vanishing endpoint. -/
theorem couplingRayCriterion_iff_proportional_endpoints
    {a b j s theta w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htheta₀ : 0 ≤ theta) (htheta₁ : theta ≤ 1) (hw : 0 ≤ w) :
    CouplingRayCriterion
        (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ theta * a ^ 2 + s * t + theta * b ^ 2 * t ^ 2) w ↔
      (0 ≤ s + 2 * theta * a * b ∨
        (s + 2 * theta * a * b) ^ 2 ≤ 4 * w * (j + 2 * a * b)) ∧
      (s + 2 * theta * a * b ≤ j + 2 * a * b ∨
        (j + 2 * a * b - (s + 2 * theta * a * b)) ^ 2 ≤
          4 * w * (j + 2 * a * b)) := by
  by_cases hab : a * b = 0
  · have hboundary : a ^ 2 * b ^ 2 = 0 := by
      rw [← mul_pow, hab]
      norm_num
    have hs₀ : theta * a ^ 2 ≤ a ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htheta₁ (sq_nonneg a)
    have hs₂ : theta * b ^ 2 ≤ b ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htheta₁ (sq_nonneg b)
    have hcriterion := couplingRayCriterion_quadratic_iff_of_boundary (j₁ := j) (s₁ := s) hw
      (sq_nonneg a) (sq_nonneg b) (mul_nonneg htheta₀ (sq_nonneg a)) hs₀
      (mul_nonneg htheta₀ (sq_nonneg b)) hs₂ hboundary
    have hab₂ : 2 * a * b = 0 := by nlinarith [hab]
    have habtheta : 2 * theta * a * b = 0 := by
      calc
        2 * theta * a * b = 2 * theta * (a * b) := by ring
        _ = 0 := by rw [hab, mul_zero]
    simpa only [hab₂, habtheta, add_zero] using hcriterion
  · have ha₀ : a ≠ 0 := fun h ↦ hab (by rw [h, zero_mul])
    have hb₀ : b ≠ 0 := fun h ↦ hab (by rw [h, mul_zero])
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha₀)
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb₀)
    apply couplingRayCriterion_iff_common_remainder
      (E := fun t ↦ (a - b * t) ^ 2) (tau := a / b)
      hw htheta₀ htheta₁ (div_pos hapos hbpos)
    · intro t ht
      exact sq_nonneg _
    · intro t ht
      ring
    · intro t ht
      ring
    · have hcancel : b * (a / b) = a := by field_simp [hb₀]
      rw [hcancel, sub_self, zero_pow (by decide : 2 ≠ 0)]

/-- The least scalar coupling is a single interval distance when the
constant and quadratic endpoint coefficients have the same proportion. -/
theorem couplingRayCriterion_iff_distance_proportional_endpoints
    {a b j s theta w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htheta₀ : 0 ≤ theta) (htheta₁ : theta ≤ 1) (hw : 0 ≤ w)
    (hh : 0 < j + 2 * a * b) :
    CouplingRayCriterion
        (fun t ↦ a ^ 2 + j * t + b ^ 2 * t ^ 2)
        (fun t ↦ theta * a ^ 2 + s * t + theta * b ^ 2 * t ^ 2) w ↔
      couplingIntervalDistance (s + 2 * theta * a * b) (j + 2 * a * b) ^ 2 /
        (4 * (j + 2 * a * b)) ≤ w := by
  rw [couplingRayCriterion_iff_proportional_endpoints ha hb htheta₀ htheta₁ hw]
  have hcriterion := couplingRayCriterion_quadratic_iff_of_boundary
    (j₀ := 0) (j₁ := j + 2 * a * b) (j₂ := 0)
    (s₀ := 0) (s₁ := s + 2 * theta * a * b) (s₂ := 0)
    hw (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by simp)
  have hdistance := couplingRayCriterion_quadratic_iff_distance_of_boundary
    (j₀ := 0) (j₁ := j + 2 * a * b) (j₂ := 0)
    (s₀ := 0) (s₁ := s + 2 * theta * a * b) (s₂ := 0)
    hw (by rfl) hh (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by simp)
  exact hcriterion.symm.trans hdistance

end RealRooted.OperatorMatrix
