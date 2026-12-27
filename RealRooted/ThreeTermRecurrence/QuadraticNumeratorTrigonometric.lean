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
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 1 / (2 * (m : ℝ)) < Real.sin (Real.pi / (4 * m)) := by
    convert Real.lt_sin_mul (by positivity : 0 < 1 / (2 * (m : ℝ)))
      ((div_lt_one (by positivity : 0 < 2 * (m : ℝ))).2 (by linarith)) using 2
    ring
  have hsq := pow_lt_pow_left₀ hs (by positivity) two_ne_zero
  have hc : Real.cos (Real.pi / (2 * m)) = 1 - 2 * Real.sin (Real.pi / (4 * m)) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]
    congr 1
    ring
  have hf : 4 * (1 / (2 * (m : ℝ))) ^ 2 = 1 / (m : ℝ) ^ 2 := by ring
  linarith

/-- The normalized values at the ordinary Chebyshev grid points are exactly alternating. -/
theorem eval_neg_cos_grid (ε : ℝ) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) (hjm : j < m) :
    (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval
      (-2 * Real.cos ((j : ℝ) * Real.pi / m)) = ε * (-1) ^ (j + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have hjR : (j : ℝ) < n + 1 := by exact_mod_cast hjm
  have hmpos : (0 : ℝ) < n + 1 := by positivity
  push_cast
  generalize hθ : (j : ℝ) * Real.pi / (n + 1) = θ
  have harg : (n + 1) * θ = j * Real.pi := by rw [← hθ]; field_simp
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by rw [← hθ]; positivity)
    (by rw [← hθ, div_lt_iff₀ hmpos]; nlinarith [Real.pi_pos])
  have hform := eval_neg_cos_mul_sin ε θ n
  rw [harg, show (n : ℝ) * θ = j * Real.pi - θ by linarith, Real.sin_sub, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi] at hform
  apply mul_right_cancel₀ hsin.ne'
  linear_combination hform

/-- The extra half-grid point has the required opposite sign throughout the prefix range. -/
theorem eval_neg_cos_half_grid_neg {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 2 ≤ m)
    (hbound : ε ≤ 1 / (m : ℝ) ^ 2) :
    (-1 : ℝ) ^ m * (polynomial 1 2 (1 + ε) m).eval
      (-2 * Real.cos (Real.pi / (2 * m))) < 0 := by
  have hgap := one_div_sq_lt_cos_gap m (by lia)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have hmreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by lia)
  push_cast at *
  generalize hθ : Real.pi / (2 * (n + 1)) = θ at *
  have harg : (n + 1) * θ = Real.pi / 2 := by rw [← hθ]; field_simp
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by rw [← hθ]; positivity)
    (by rw [← hθ, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
  have hform := eval_neg_cos_mul_sin ε θ n
  rw [harg, show (n : ℝ) * θ = Real.pi / 2 - θ by linarith, Real.sin_pi_div_two,
    Real.sin_pi_div_two_sub] at hform
  refine neg_of_mul_neg_left (b := Real.sin θ) ?_ hsin.le
  rw [hform]
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hε.le]

end RealRooted.QuadraticNumerator
