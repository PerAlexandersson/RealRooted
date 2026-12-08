module

public import RealRooted.CombinatorialExamples.QuadraticLah
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Quadratic Lah scaling and curvature

We define the scale and odd polynomial from RealRooted #2684. Exact derivative
identities transfer curvature between the two variables. Together with the
normalized root recurrence they give the sign needed for consecutive-row
interlacing. Uniform analytic bounds and the growing root count are separate
obligations. The source is the unpublished proof in RealRooted #2065,
comment 7304914414, equations (2) and (6).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticLah

/-- The positive scale `2 d^(-1/2) sinh ((π/2) sqrt (d/c))`. -/
def rootScale (c d : ℝ) : ℝ :=
  2 / Real.sqrt d * Real.sinh (Real.pi / 2 * Real.sqrt (d / c))

/-- The root scale is positive for both positive parameters. -/
theorem rootScale_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < rootScale c d := by
  apply mul_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr hd))
  apply Real.sinh_pos_iff.mpr
  exact mul_pos (div_pos Real.pi_pos (by norm_num)) (Real.sqrt_pos.mpr (div_pos hd hc))

/-- The odd rescaled row `g_n(v) = v Q_n(-v² / S²)`. -/
def scaledPolynomial (c d : ℝ) (n : ℕ) : ℝ[X] :=
  X * (normalizedPolynomial c d n).comp (C (-(rootScale c d ^ 2)⁻¹) * X ^ 2)

/-- Evaluation of the odd row agrees with the prescribed square-root scaling. -/
theorem eval_scaledPolynomial (c d v : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).eval v =
      v * (normalizedPolynomial c d n).eval (-v ^ 2 / rootScale c d ^ 2) := by
  simp only [scaledPolynomial, eval_mul, eval_X, eval_comp, eval_C, eval_pow]
  congr 2
  ring

private theorem eval_derivative_scaledPolynomial (c d v : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).derivative.eval v =
      (normalizedPolynomial c d n).eval (-v ^ 2 / rootScale c d ^ 2) -
        2 * v ^ 2 / rootScale c d ^ 2 *
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) := by
  simp only [scaledPolynomial, derivative_mul, derivative_X, one_mul, derivative_comp,
    derivative_C, zero_mul, zero_add, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_pow]
  have heq : -(rootScale c d ^ 2)⁻¹ * v ^ 2 = -v ^ 2 / rootScale c d ^ 2 := by ring
  rw [heq]
  ring

private theorem eval_second_derivative_scaledPolynomial (c d v : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).derivative.derivative.eval v =
      -6 * v / rootScale c d ^ 2 *
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) +
        4 * v ^ 3 / (rootScale c d ^ 2) ^ 2 *
          (normalizedPolynomial c d n).derivative.derivative.eval
            (-v ^ 2 / rootScale c d ^ 2) := by
  simp only [scaledPolynomial, derivative_mul, derivative_add, derivative_X,
    one_mul, zero_mul, zero_add, derivative_comp, derivative_C, derivative_X_pow,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eval_add, eval_mul, eval_C, eval_X,
    eval_comp, eval_pow, eval_one]
  have heq : -(rootScale c d ^ 2)⁻¹ * v ^ 2 = -v ^ 2 / rootScale c d ^ 2 := by ring
  rw [heq]
  ring

/-- A nonzero root has the exact curvature identity under the square-root substitution. -/
theorem curvature_normalizedPolynomial_eq_scaledPolynomial {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (n : ℕ) (v : ℝ) (hv : v ≠ 0)
    (hr : (normalizedPolynomial c d n).IsRoot (-v ^ 2 / rootScale c d ^ 2))
    (hr' : (normalizedPolynomial c d n).derivative.eval
      (-v ^ 2 / rootScale c d ^ 2) ≠ 0) :
    3 + (-v ^ 2 / rootScale c d ^ 2) *
        (normalizedPolynomial c d n).derivative.derivative.eval
          (-v ^ 2 / rootScale c d ^ 2) /
        (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) =
      3 / 2 + v / 2 * (scaledPolynomial c d n).derivative.derivative.eval v /
        (scaledPolynomial c d n).derivative.eval v := by
  rw [eval_derivative_scaledPolynomial, eval_second_derivative_scaledPolynomial, hr.eq_zero]
  have hS := (rootScale_pos hc hd).ne'
  generalize (normalizedPolynomial c d n).derivative.eval
    (-v ^ 2 / rootScale c d ^ 2) = a at hr' ⊢
  generalize (normalizedPolynomial c d n).derivative.derivative.eval
    (-v ^ 2 / rootScale c d ^ 2) = b
  field_simp [hr', hS, hv]
  ring

/-- Positive curvature forces the next row to have the opposite derivative sign at an old root. -/
theorem eval_succ_mul_derivative_neg {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hrneg : r < 0)
    (hr : (normalizedPolynomial c d n).IsRoot r)
    (hr' : (normalizedPolynomial c d n).derivative.eval r ≠ 0)
    (hcurv : 0 < 3 + r * (normalizedPolynomial c d n).derivative.derivative.eval r /
      (normalizedPolynomial c d n).derivative.eval r) :
    (normalizedPolynomial c d (n + 1)).eval r *
      (normalizedPolynomial c d n).derivative.eval r < 0 := by
  rw [eval_normalizedPolynomial_succ_of_isRoot hc hd n hn r hr hr']
  have hden : 0 < c * (n : ℝ) ^ 2 + d := by positivity
  have hfactor := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hrneg) hden
  have hsq := sq_pos_of_ne_zero hr'
  calc
    _ = (d * r / (c * (n : ℝ) ^ 2 + d)) *
        ((normalizedPolynomial c d n).derivative.eval r) ^ 2 *
        (3 + r * (normalizedPolynomial c d n).derivative.derivative.eval r /
          (normalizedPolynomial c d n).derivative.eval r) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfactor hsq) hcurv

end RealRooted.QuadraticLah
