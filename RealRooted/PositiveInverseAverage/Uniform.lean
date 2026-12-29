module

public import RealRooted.PositiveInverseAverage.Series
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# The EGF denominator of the uniform measure

For the uniform probability measure on `[0,h]`, the EGF denominator of issue #2681 is
`M(z) = (1/h) ∫₀ʰ (1 - h z)^(s/h) ds = -h z / log(1 - h z)`. We define it coefficientwise,
`uniformDenominator h`, by integrating the coefficients of `shiftSeries h s`, and prove the
closed form of issue #2681 (remaining item 3 of the last comment):

* `uniformDenominator_mul_logQuotient`: `M(z) · ∑_k h^k z^k / (k + 1) = 1`;
* `uniformDenominator_eq_inv`: `M = (∑_k h^k z^k / (k + 1))⁻¹ = -h z / log(1 - h z)`;
* `uniformDenominator_mul_negLog`: `M(z) · ∑_{k ≥ 1} h^k z^k / k = h z`, i.e.
  `M(z) · (-log(1 - h z)) = h z`.

`uniform_average_risingFactorial` shows that this `M` plays the same role for the uniform
average as `egfDenominator` does for finite averages: `A G_h(Xⁿ) = G_h(M(D) Xⁿ)`, where
`A q(x) = (1/h) ∫₀ʰ q(x - s) ds`.

The proof of the closed form differentiates the binomial-type identity of rising factorials:
`D (x | h)_{n+1} = ∑_{i+j=n} C(n+1,i) j! h^j (x | h)_i`. Integrating this over `[-h,0]` gives
the coefficients of `M(z) · ∑_k h^k z^k / (k + 1)`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

/-- The EGF denominator of the uniform probability measure on `[0,h]`,
`M(z) = (1/h) ∫₀ʰ (1 - h z)^(s/h) ds`, defined coefficientwise. -/
def uniformDenominator (h : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => h⁻¹ * ∫ s in (0 : ℝ)..h, PowerSeries.coeff k (shiftSeries h s)

/-- The coefficients of the uniform `M` are the uniform averages of the rising factorials at
zero, over `k!`. -/
theorem coeff_uniformDenominator (h : ℝ) (k : ℕ) :
    PowerSeries.coeff k (uniformDenominator h) =
      (h⁻¹ * ∫ s in (0 : ℝ)..h, (risingFactorialPolynomial h k).eval (0 - s)) / k.factorial := by
  simp only [uniformDenominator, PowerSeries.coeff_mk, coeff_shiftSeries, zero_sub,
    intervalIntegral.integral_div, mul_div_assoc]

private theorem factorial_eq_choose_mul {n : ℕ} {ij : ℕ × ℕ} (hij : ij.1 + ij.2 = n) :
    (n.factorial : ℝ) = n.choose ij.1 * ij.1.factorial * ij.2.factorial := by
  rw [← hij, Nat.choose_symm_add]
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2).symm

private theorem coeff_one_risingFactorialPolynomial (h : ℝ) (j : ℕ) :
    (risingFactorialPolynomial h (j + 1)).coeff 1 = j.factorial * h ^ j := by
  induction j with
  | zero => simp [risingFactorialPolynomial]
  | succ j ih =>
    have h0 : (risingFactorialPolynomial h (j + 1)).coeff 0 = 0 := by
      simp [risingFactorialPolynomial_succ_shift]
    rw [risingFactorialPolynomial_succ_mul, mul_add, coeff_add, coeff_mul_C, ih, coeff_mul_X, h0,
      Nat.factorial_succ]
    push_cast
    ring

/-- **Derivative of a rising factorial.**
`D (x | h)_{n+1} = ∑_{i+j=n} C(n+1,i) j! h^j (x | h)_i`. -/
theorem eval_derivative_risingFactorialPolynomial (h y : ℝ) (n : ℕ) :
    (derivative (risingFactorialPolynomial h (n + 1))).eval y =
      ∑ ij ∈ antidiagonal n, ((n + 1).choose ij.1 : ℝ) * ij.2.factorial * h ^ ij.2 *
        (risingFactorialPolynomial h ij.1).eval y := by
  rw [← taylor_coeff_one, taylor_risingFactorialPolynomial, finsetSum_coeff,
    Finset.Nat.sum_antidiagonal_succ']
  simp only [coeff_C_mul, coeff_one_risingFactorialPolynomial]
  have h1 : (risingFactorialPolynomial h 0).coeff 1 = 0 := by
    simp [risingFactorialPolynomial, Polynomial.coeff_one]
  rw [h1, mul_zero, zero_add]
  refine sum_congr rfl fun ij _ => ?_
  ring

private theorem eval_risingFactorialPolynomial_zero_sub (h : ℝ) (n : ℕ) :
    (risingFactorialPolynomial h (n + 1)).eval 0 -
        (risingFactorialPolynomial h (n + 1)).eval (-h) = if n = 0 then h else 0 := by
  rcases n with _ | n
  · simp [risingFactorialPolynomial]
  · have h0 : (0 : ℕ) ∈ range (n + 2) := by simp
    have h1 : (1 : ℕ) ∈ range (n + 2) := by simp
    simp only [risingFactorialPolynomial, eval_prod, eval_add, eval_X, eval_C]
    rw [prod_eq_zero h0 (by simp), prod_eq_zero h1 (by simp)]
    simp

private theorem sum_integral_risingFactorialPolynomial (h : ℝ) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, ((n + 1).choose ij.1 : ℝ) * ij.2.factorial * h ^ ij.2 *
        ∫ s in (0 : ℝ)..h, (risingFactorialPolynomial h ij.1).eval (-s) =
      if n = 0 then h else 0 := by
  set P := risingFactorialPolynomial h (n + 1)
  have hI : ∫ y in (-h)..0, (derivative P).eval y = if n = 0 then h else 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => P.hasDerivAt y)
      ((derivative P).continuous.intervalIntegrable _ _)]
    exact eval_risingFactorialPolynomial_zero_sub h n
  rw [← hI, intervalIntegral.integral_congr
      (fun y _ => eval_derivative_risingFactorialPolynomial h y n),
    intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun ij _ => ?_
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := h)
      (fun y => (risingFactorialPolynomial h ij.1).eval y)
    rw [neg_zero] at hneg
    rw [intervalIntegral.integral_const_mul, hneg]
  · exact fun ij _ => Continuous.intervalIntegrable (by fun_prop) _ _

/-- **Closed form of the uniform `M`.** `M(z) · ∑_k h^k z^k / (k + 1) = 1`, where
`∑_k h^k z^k / (k + 1) = -log(1 - h z) / (h z)`. -/
theorem uniformDenominator_mul_logQuotient {h : ℝ} (hh : h ≠ 0) :
    uniformDenominator h * PowerSeries.mk (fun k => h ^ k / (k + 1)) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [coeff_uniformDenominator, PowerSeries.coeff_mk, zero_sub]
  have hterm : ∀ ij ∈ antidiagonal n,
      (h⁻¹ * ∫ s in (0 : ℝ)..h, (risingFactorialPolynomial h ij.1).eval (-s)) /
          ij.1.factorial * (h ^ ij.2 / (ij.2 + 1)) =
        h⁻¹ / (n + 1).factorial * (((n + 1).choose ij.1 : ℝ) * ij.2.factorial * h ^ ij.2 *
          ∫ s in (0 : ℝ)..h, (risingFactorialPolynomial h ij.1).eval (-s)) := by
    intro ij hij
    have hij' : ij.1 + (ij.2 + 1) = n + 1 := by
      have := mem_antidiagonal.mp hij
      lia
    rw [factorial_eq_choose_mul (ij := (ij.1, ij.2 + 1)) hij', Nat.factorial_succ]
    have hc : ((n + 1).choose ij.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by lia)).ne'
    have h1 : (ij.1.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (ij.2.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, sum_integral_risingFactorialPolynomial]
  split_ifs with hn
  · subst hn
    field_simp
    simp
  · rw [mul_zero]

/-- **`M = -h z / log(1 - h z)`** for the uniform measure, stated as
`M = (∑_k h^k z^k / (k + 1))⁻¹`. -/
theorem uniformDenominator_eq_inv {h : ℝ} (hh : h ≠ 0) :
    uniformDenominator h = (PowerSeries.mk fun k => h ^ k / (k + 1))⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr (uniformDenominator_mul_logQuotient hh)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  norm_num

/-- **`M(z) · (-log(1 - h z)) = h z`** for the uniform measure, with
`-log(1 - h z) = ∑_{k ≥ 1} h^k z^k / k` (the `k = 0` term is `1 / 0 = 0`). -/
theorem uniformDenominator_mul_negLog {h : ℝ} (hh : h ≠ 0) :
    uniformDenominator h * PowerSeries.mk (fun k => h ^ k / k) =
      PowerSeries.C h * PowerSeries.X := by
  have hL : PowerSeries.mk (fun k : ℕ => h ^ k / k) =
      PowerSeries.C h * (PowerSeries.mk (fun k : ℕ => h ^ k / (k + 1)) * PowerSeries.X) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_mk]
      push_cast
      ring
  rw [hL]
  linear_combination (PowerSeries.C h * PowerSeries.X) * uniformDenominator_mul_logQuotient hh

private theorem diffOpRow_eq (F : PowerSeries ℝ) (n : ℕ) :
    diffOpRow F n = ∑ ij ∈ antidiagonal n,
      C (PowerSeries.coeff ij.1 F * ij.1.factorial * n.choose ij.1) * X ^ ij.2 := by
  rw [diffOpRow, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.cast_mul, C_mul]
  ring

/-- **The uniform average of a rising factorial.** With `A q(x) = (1/h) ∫₀ʰ q(x - s) ds`,
`A G_h(Xⁿ) = G_h(M(D) Xⁿ)` for `M = uniformDenominator h`: the uniform analogue of
`average_basisTransform`. -/
theorem uniform_average_risingFactorial (h x : ℝ) (n : ℕ) :
    h⁻¹ * ∫ s in (0 : ℝ)..h, (risingFactorialPolynomial h n).eval (x - s) =
      (basisTransform (risingFactorialPolynomial h)
        (diffOp (uniformDenominator h) (X ^ n))).eval x := by
  rw [diffOp_X_pow, diffOpRow_eq, basisTransform_finset_sum, eval_finsetSum]
  simp only [basisTransform_C_mul_X_pow, eval_mul, eval_C, sub_eq_add_neg,
    eval_risingFactorialPolynomial_add]
  rw [intervalIntegral.integral_finsetSum, mul_sum]
  · refine sum_congr rfl fun ij _ => ?_
    simp_rw [← mul_assoc]
    rw [coeff_uniformDenominator, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    simp only [zero_sub]
    have h1 : (ij.1.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · exact fun ij _ => Continuous.intervalIntegrable (by fun_prop) _ _

end RealRooted.PositiveInverseAverage
