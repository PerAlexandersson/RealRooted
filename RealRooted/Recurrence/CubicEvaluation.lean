module

public import RealRooted.Recurrence.CubicGeometry
public import Mathlib.Algebra.Polynomial.Eval.Defs
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic
import RealRooted.Mathlib.Algebra.LinearRecurrence.Quadratic.Chebyshev.Trigonometric
import Mathlib.Tactic

/-!
# Evaluation of cubic recurrences at phase samples

The real characteristic component is eliminated from the first three values,
as in the unpublished A361357 manuscript and its referee report.
-/

@[expose] public section

namespace RealRooted.CubicRecurrence

open Polynomial Real

/-- The coefficient of the real characteristic root, for a sequence with constant seed one. -/
noncomputable def amplitude (P : ℕ → ℝ[X]) (u : ℝ) : ℝ :=
  ((P 2).eval (coordinate u) - u * (3 - u) * (P 1).eval (coordinate u) + u) /
    ((u - 1) ^ 2 * (1 + 2 * u) / u ^ 2)

private theorem characteristic_coefficients {u : ℝ} (hu : 1 < u) :
    coordinate u + 3 = u * (3 - u) + 1 / u ∧
      u + (1 / u) * (u * (3 - u)) = 3 := by
  have h : u ≠ 0 := by linarith
  dsimp [coordinate]
  constructor <;> field_simp <;> ring

private theorem residual_recurrence (P : ℕ → ℝ[X])
    (hzero : P 0 = 1)
    (hrec : ∀ j, P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {u : ℝ} (hu : 1 < u) :
    ∀ j, (P (j + 2)).eval (coordinate u) - amplitude P u * (1 / u) ^ (j + 2) =
      u * (3 - u) * ((P (j + 1)).eval (coordinate u) -
        amplitude P u * (1 / u) ^ (j + 1)) -
      u * ((P j).eval (coordinate u) - amplitude P u * (1 / u) ^ j) := by
  have hu0 : u ≠ 0 := by linarith
  have hu1 : u - 1 ≠ 0 := by linarith
  have hu2 : 1 + 2 * u ≠ 0 := by linarith
  have hc := characteristic_coefficients hu
  intro j
  induction j with
  | zero =>
      simp only [zero_add, hzero, eval_one, pow_zero, pow_one, mul_one]
      dsimp [amplitude]
      field_simp
      ring
  | succ j ih =>
      have hr := congrArg (eval (coordinate u)) (hrec j)
      simp only [eval_add, eval_sub, eval_mul, eval_X, eval_ofNat] at hr
      rw [show j + 1 + 2 = j + 3 by lia, show j + 1 + 1 = j + 2 by lia]
      rw [hc.1] at hr
      simp only [pow_add, pow_one] at ih ⊢
      field_simp at hr ih ⊢
      linear_combination u ^ 2 * hr + ih

private theorem quadratic_trig (q : ℕ → ℝ) (r θ : ℝ) (hr : r ≠ 0)
    (hq : ∀ j, q (j + 2) = 2 * r * cos θ * q (j + 1) - r ^ 2 * q j) :
    ∀ j, q j * sin θ = r ^ j *
      (q 0 * cos ((j : ℝ) * θ) * sin θ +
        (q 1 / r - q 0 * cos θ) * sin ((j : ℝ) * θ)) := by
  have hsol : (LinearRecurrence.quadratic (2 * cos θ) (-1)).IsSolution
      (fun j => q j / r ^ j) := by
    rw [LinearRecurrence.quadratic_isSolution_iff]
    intro j
    rw [hq j]
    field_simp [pow_add, hr]
    ring
  intro j
  have h := LinearRecurrence.isSolution_mul_sin_eq_cos hsol j
  simp only [pow_zero, pow_one, div_one] at h
  field_simp [hr] at h ⊢
  linear_combination h

/-- At each phase sample the oscillating part has no sine term. -/
theorem eval_at_sample (P : ℕ → ℝ[X]) (hzero : P 0 = 1)
    (hrec : ∀ j, P (j + 3) = (X + 3) * P (j + 2) - 3 * P (j + 1) + P j)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) {n k : ℕ} (hsample : (n : ℝ) * θ = k * π) :
    (P n).eval (coordinate (parameter θ)) =
      amplitude P (parameter θ) / (radius θ ^ n) ^ 2 +
        (-1 : ℝ) ^ k * (1 - amplitude P (parameter θ)) * radius θ ^ n := by
  let u := parameter θ
  let a := amplitude P u
  let q := fun j => (P j).eval (coordinate u) - a * (1 / u) ^ j
  have hu := parameter_mem hθ
  have hr := radius_mem hθ
  have hq : ∀ j, q (j + 2) = 2 * radius θ * cos θ * q (j + 1) - radius θ ^ 2 * q j := by
    intro j
    rw [radius_cos]
    exact residual_recurrence P hzero hrec hu.1 j
  have h := quadratic_trig q (radius θ) θ (by linarith [hr.1]) hq n
  rw [hsample, sin_nat_mul_pi, cos_nat_mul_pi] at h
  simp only [mul_zero, add_zero] at h
  have hs : sin θ ≠ 0 := ne_of_gt (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have heq : q n = radius θ ^ n * (q 0 * (-1 : ℝ) ^ k) := by
    apply mul_right_cancel₀ hs
    nlinarith only [h]
  have hq0 : q 0 = 1 - a := by simp [q, hzero]
  rw [hq0] at heq
  have hpow : (1 / u) ^ n = 1 / (radius θ ^ n) ^ 2 := by
    dsimp [u, parameter]
    rw [div_pow, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]
  dsimp only [q, a, u] at heq
  rw [hpow] at heq
  simp only [one_div] at heq
  rw [div_eq_mul_inv]
  linear_combination (heq)

end RealRooted.CubicRecurrence
