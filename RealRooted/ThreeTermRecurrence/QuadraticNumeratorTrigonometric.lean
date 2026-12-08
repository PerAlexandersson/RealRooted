module

public import RealRooted.ThreeTermRecurrence.QuadraticNumerator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Chebyshev.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric evaluations for the explicit prefix obstruction

The numerator `1 + 2z + (1 + ε)z²` has a convenient sine-multiplied
expression. We use the existing general-seed quadratic recurrence formula.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The sine-multiplied evaluation formula for the explicit obstruction family. -/
theorem eval_neg_cos_mul_sin (ε θ : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * (polynomial 1 2 (1 + ε) (n + 1)).eval (-2 * Real.cos θ) *
        Real.sin θ =
      -2 * (1 - Real.cos θ) * Real.sin ((n + 1) * θ) + ε * Real.sin (n * θ) := by
  let E : ℕ → ℝ := fun k =>
    (-1) ^ k * (polynomial 1 2 (1 + ε) (k + 1)).eval (-2 * Real.cos θ)
  have hE : (LinearRecurrence.quadratic (2 * Real.cos θ) (-1)).IsSolution E := by
    rw [LinearRecurrence.quadratic_isSolution_iff]
    intro k
    simp only [E, polynomial_add_three, eval_sub, eval_mul, eval_X, eval_C,
      pow_succ]
    ring
  have h0 : E 0 = 2 * (1 - Real.cos θ) := by simp [E]; ring
  have h1 : E 1 = 2 * Real.cos θ * (2 * (1 - Real.cos θ)) - ε := by
    simp [E, polynomial_two]
    ring
  have hform := LinearRecurrence.isSolution_mul_sin_eq_cos hE n
  rw [h0, h1] at hform
  have hsin := Real.sin_add ((n : ℝ) * θ) θ
  rw [show ((n : ℝ) + 1) * θ = (n : ℝ) * θ + θ by ring]
  simp only [E, pow_succ] at hform ⊢
  linear_combination -hform + 2 * (1 - Real.cos θ) * hsin

/-- The left endpoint has the positive normalized value `ε(n - 1)`. -/
theorem eval_neg_two (ε : ℝ) (n : ℕ) :
    (polynomial 1 2 (1 + ε) (n + 2)).eval (-2) = (-1 : ℝ) ^ (n + 2) * ε * (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polynomial_two]; ring
  | one =>
    rw [polynomial_add_three]
    simp [polynomial_two]
    ring
  | more n hprev hnext =>
    rw [polynomial_add_three]
    simp only [eval_sub, eval_mul, eval_X, eval_C, hprev, hnext, pow_succ]
    push_cast
    ring

/-- The extra prefix grid point lies beyond the perturbation scale `1 / m²`. -/
theorem one_div_sq_lt_cos_gap (m : ℕ) (hm : 0 < m) :
    1 / (m : ℝ) ^ 2 < 2 * (1 - Real.cos (Real.pi / (2 * m))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let t := Real.pi / (4 * m)
  have hs : 1 / (2 * (m : ℝ)) < Real.sin t := by
    have he := Real.lt_sin_mul
      (by positivity : 0 < 1 / (2 * (m : ℝ)))
      ((div_lt_one (by positivity : 0 < 2 * (m : ℝ))).2 (by linarith))
    convert he using 1
    dsimp [t]
    congr 1
    ring
  have hspos : 0 < Real.sin t := lt_trans (by positivity) hs
  have hsq : (1 / (2 * (m : ℝ))) ^ 2 < Real.sin t ^ 2 := by
    have he : 0 < (Real.sin t - 1 / (2 * (m : ℝ))) *
        (Real.sin t + 1 / (2 * (m : ℝ))) := mul_pos (sub_pos.2 hs) (add_pos hspos (by positivity))
    nlinarith
  have hangle : 2 * t = Real.pi / (2 * m) := by dsimp [t]; ring
  have hc := Real.cos_two_mul t
  rw [hangle] at hc
  have hf : 4 * (1 / (2 * (m : ℝ))) ^ 2 = 1 / (m : ℝ) ^ 2 := by ring
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The normalized values at the ordinary Chebyshev grid points are exactly alternating. -/
theorem eval_neg_cos_grid (ε : ℝ) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (hjm : j < m) :
    (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval
      (-2 * Real.cos ((j : ℝ) * Real.pi / m)) = ε * (-1) ^ (j + 1) := by
  have hmreal : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : 1 ≤ m := hm
  let θ := (j : ℝ) * Real.pi / m
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ < Real.pi := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < m)).2
    have hjmreal : (j : ℝ) < m := by exact_mod_cast hjm
    simpa only [mul_comm (m : ℝ)] using mul_lt_mul_of_pos_right hjmreal Real.pi_pos
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne'
  have hform := eval_neg_cos_mul_sin ε θ (m - 1)
  rw [Nat.sub_add_cancel hm1, Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel] at hform
  have harg : (m : ℝ) * θ = j * Real.pi := by
    dsimp [θ]
    field_simp [hmreal]
  have harg' : ((m : ℝ) - 1) * θ = j * Real.pi - θ := by
    rw [sub_mul, one_mul, harg]
  rw [harg, harg', Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at hform
  simp only [zero_mul, zero_sub, mul_zero, zero_add] at hform
  apply mul_right_cancel₀ hsin
  change (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval (-2 * Real.cos θ) *
    Real.sin θ = _
  rw [pow_succ]
  linear_combination hform

/-- The extra half-grid point has the required opposite sign throughout the prefix range. -/
theorem eval_neg_cos_half_grid_neg {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ m)
    (hbound : ε ≤ 1 / (m : ℝ) ^ 2) :
    (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval
      (-2 * Real.cos (Real.pi / (2 * m))) < 0 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by lia)
  let θ := Real.pi / (2 * m)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ < Real.pi := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hform := eval_neg_cos_mul_sin ε θ (m - 1)
  rw [Nat.sub_add_cancel (by lia : 1 ≤ m), Nat.cast_sub (by lia : 1 ≤ m),
    Nat.cast_one, sub_add_cancel] at hform
  have harg : (m : ℝ) * θ = Real.pi / 2 := by
    dsimp [θ]
    field_simp [hmpos.ne']
  have harg' : ((m : ℝ) - 1) * θ = Real.pi / 2 - θ := by
    rw [sub_mul, one_mul, harg]
  rw [harg, harg', Real.sin_pi_div_two, Real.sin_pi_div_two_sub, mul_one] at hform
  have hgap := one_div_sq_lt_cos_gap m (by lia)
  have hneg : (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval (-2 * Real.cos θ) *
      Real.sin θ < 0 := by
    rw [hform]
    have he := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hε.le
    change 1 / (m : ℝ) ^ 2 < 2 * (1 - Real.cos θ) at hgap
    nlinarith
  by_contra hn
  have he := mul_nonneg (le_of_not_gt hn) hsin.le
  linarith

end RealRooted.QuadraticNumerator
