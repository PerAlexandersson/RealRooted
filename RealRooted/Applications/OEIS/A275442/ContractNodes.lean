module

public import RealRooted.Applications.OEIS.A275442.ContractParameters
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Algebraic nodes for the A275442 numerator interval

The parameter `k` is selected by a quadratic equation for the squared cosine.
Polynomial differences prove the strict order of the nodes, replacing the derivative
computations in the unpublished refereed A275442 short-proof manuscript.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A275442

/-- The equation specifying the parameter from an interior squared cosine. -/
def parameterEquation (c k : ℝ) : ℝ :=
  (4 * c ^ 2 - 2) * (k * (k + 1) - 1) - (k + 3)

/-- Every cosine strictly between the quarter-circle endpoints has a parameter above one. -/
theorem exists_parameter {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hc2 : 1 / 2 < c ^ 2) :
    ∃ k : ℝ, 1 < k ∧ parameterEquation c k = 0 := by
  let a := 4 * c ^ 2 - 2
  let B := 8 / a
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha2 : a < 2 := by dsimp [a]; nlinarith
  have hB : 1 < B := by
    dsimp [B]
    rw [lt_div_iff₀ ha0]
    linarith
  have hmul : a * B = 8 := by dsimp [B]; exact mul_div_cancel₀ _ ha0.ne'
  have hneg : parameterEquation c 1 < 0 := by dsimp [parameterEquation]; nlinarith
  have hid : parameterEquation c B = 7 * B + 5 - a := by
    change a * (B * (B + 1) - 1) - (B + 3) = _
    linear_combination (B + 1) * hmul
  have hpos : 0 < parameterEquation c B := by rw [hid]; linarith
  have hc : ContinuousOn (parameterEquation c) (Set.Icc 1 B) := by
    unfold parameterEquation
    fun_prop
  obtain ⟨k, hk, hzero⟩ := intermediate_value_Icc hB.le hc ⟨hneg.le, hpos.le⟩
  refine ⟨k, ?_, hzero⟩
  rcases lt_or_eq_of_le hk.1 with h | h
  · exact h
  · exact False.elim ((ne_of_lt hneg) (h ▸ hzero))

/-- The parameter equation is the squared-cosine identity for the dominant factor. -/
theorem mul_sq_cosine_eq {c k : ℝ} (hk : 1 < k) (h : parameterEquation c k = 0) :
    4 * c ^ 2 * dominantCoeff k = (k + 1) ^ 2 := by
  have hm : 2 * k + 1 ≠ 0 := by linarith
  dsimp [parameterEquation] at h
  dsimp [dominantCoeff, scale]
  field_simp
  linear_combination h

/-- Smaller positive cosines have strictly larger algebraic parameters. -/
theorem parameter_lt {c₁ c₂ k₁ k₂ : ℝ} (hc₂ : 0 < c₂) (hc : c₂ < c₁)
    (hk₁ : 1 < k₁) (hk₂ : 1 < k₂)
    (h₁ : parameterEquation c₁ k₁ = 0) (h₂ : parameterEquation c₂ k₂ = 0) : k₁ < k₂ := by
  have hk₁0 : 0 < k₁ := by linarith
  have hk₂0 : 0 < k₂ := by linarith
  have hw₁ : 0 < k₁ * (k₁ + 1) - 1 := by nlinarith
  have hw₂ : 0 < k₂ * (k₂ + 1) - 1 := by nlinarith
  have hcs : 0 < c₁ ^ 2 - c₂ ^ 2 := by nlinarith
  have hid : 4 * (c₁ ^ 2 - c₂ ^ 2) * (k₁ * (k₁ + 1) - 1) *
      (k₂ * (k₂ + 1) - 1) =
        (k₂ - k₁) * (k₁ * k₂ + 3 * k₁ + 3 * k₂ + 4) := by
    dsimp [parameterEquation] at h₁ h₂
    linear_combination (k₂ * (k₂ + 1) - 1) * h₁ - (k₁ * (k₁ + 1) - 1) * h₂
  have hpos : 0 < (k₂ - k₁) * (k₁ * k₂ + 3 * k₁ + 3 * k₂ + 4) := by
    rw [← hid]
    positivity
  have hbr : 0 < k₁ * k₂ + 3 * k₁ + 3 * k₂ + 4 := by positivity
  have := (mul_pos_iff_of_pos_right hbr).mp hpos
  linarith

/-- The shared factor scale increases strictly with the parameter. -/
theorem scale_lt {k₁ k₂ : ℝ} (hk₁ : 1 < k₁) (h : k₁ < k₂) : scale k₁ < scale k₂ := by
  have hm₁ : 0 < 2 * k₁ + 1 := by linarith
  have hm₂ : 0 < 2 * k₂ + 1 := by linarith
  have hk₁0 : 0 < k₁ := by linarith
  have hk₂0 : 0 < k₂ := by linarith
  dsimp [scale]
  rw [div_lt_div_iff₀ hm₁ hm₂]
  have hid : (k₂ * (k₂ + 1) - 1) * (2 * k₁ + 1) -
      (k₁ * (k₁ + 1) - 1) * (2 * k₂ + 1) =
        (k₂ - k₁) * (2 * k₁ * k₂ + k₁ + k₂ + 3) := by ring
  have hp : 0 < (k₂ - k₁) * (2 * k₁ * k₂ + k₁ + k₂ + 3) := by
    have hd : 0 < k₂ - k₁ := sub_pos.mpr h
    positivity
  linarith

/-- The negative evaluation coordinate decreases strictly with the parameter. -/
theorem coordinate_lt {k₁ k₂ : ℝ} (hk₁ : 1 < k₁) (h : k₁ < k₂) :
    coordinate k₂ < coordinate k₁ := by
  have hs₁ := scale_pos hk₁
  have hs₂ := scale_pos (hk₁.trans h)
  have hs := scale_lt hk₁ h
  have hw₁ : 0 < k₁ * (k₁ + 1) := by nlinarith
  have hw : k₁ * (k₁ + 1) < k₂ * (k₂ + 1) := by nlinarith
  have hsq : scale k₁ ^ 2 < scale k₂ ^ 2 := by nlinarith
  have hprod := (mul_lt_mul_of_pos_right hw (sq_pos_of_pos hs₁)).trans
    (mul_lt_mul_of_pos_left hsq (by nlinarith : 0 < k₂ * (k₂ + 1)))
  dsimp [coordinate, dominantCoeff, residualCoeff]
  nlinarith

end RealRooted.Applications.OEIS.A275442
