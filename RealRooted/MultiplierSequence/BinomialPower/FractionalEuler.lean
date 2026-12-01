module

public import RealRooted.EulerOperator
public import RealRooted.MultiplierSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.Polynomial.Div
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Fractional Euler operators on polynomials

We define the coefficient operator `D^s` in Kabluchko–Marynych (2026),
arXiv:2611.40129, equation (3), and prove weighted integral identities used in
Lemma 2.1. All integrals are ordinary real interval integrals; the quotient at
zero is irrelevant to the integral.
-/

@[expose] public section

open Polynomial MeasureTheory Set

noncomputable section

namespace RealRooted.BinomialPower

/-- The fractional Euler operator of Kabluchko–Marynych (2026),
arXiv:2611.40129, equation (3). For `s > 0`, its constant coefficient is zero. -/
def fractionalEuler (s : ℝ) (p : ℝ[X]) : ℝ[X] :=
  diagonalOperator (fun k => (k : ℝ) ^ s) p

/-- The fractional Euler operator is diagonal in the monomial basis. -/
@[simp] theorem coeff_fractionalEuler (s : ℝ) (p : ℝ[X]) (k : ℕ) :
    (fractionalEuler s p).coeff k = (k : ℝ) ^ s * p.coeff k :=
  coeff_diagonalOperator _ _ _

/-- At exponent one the fractional Euler operator is the ordinary Euler operator. -/
@[simp] theorem fractionalEuler_one (p : ℝ[X]) : fractionalEuler 1 p = theta p := by
  ext k
  simp only [coeff_fractionalEuler, Real.rpow_one, coeff_theta]

/-- At exponent two the fractional Euler operator is the square of the Euler operator. -/
@[simp] theorem fractionalEuler_two (p : ℝ[X]) :
    fractionalEuler 2 p = theta (theta p) := by
  ext k
  simp only [coeff_fractionalEuler, Real.rpow_two, coeff_theta]
  ring

/-- Fractional Euler operators never increase polynomial degree. -/
theorem natDegree_fractionalEuler_le (s : ℝ) (p : ℝ[X]) :
    (fractionalEuler s p).natDegree ≤ p.natDegree :=
  natDegree_diagonalOperator_le _ _

/-- A positive fractional Euler operator annihilates the constant coefficient. -/
theorem coeff_zero_fractionalEuler {s : ℝ} (hs : 0 < s) (p : ℝ[X]) :
    (fractionalEuler s p).coeff 0 = 0 := by
  simp only [coeff_fractionalEuler, Nat.cast_zero, Real.zero_rpow hs.ne', zero_mul]

private theorem eval_eq_mul_divX {p : ℝ[X]} (hp : p.eval 0 = 0) (x : ℝ) :
    p.eval x = x * p.divX.eval x := by
  have h := congrArg (fun q : ℝ[X] => q.eval x) (X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero, hp, add_zero] using
    h.symm

/-- The singular weighted polynomial product is integrable when the first factor
vanishes at zero, as required in Kabluchko–Marynych (2026), arXiv:2611.40129,
Lemma 2.1. -/
theorem intervalIntegrable_eval_mul_eval_div {p : ℝ[X]} (hp : p.eval 0 = 0)
    (q : ℝ[X]) (a b : ℝ) :
    IntervalIntegrable (fun x => p.eval x * q.eval x / x) volume a b := by
  apply ((p.divX.continuous.mul q.continuous).intervalIntegrable a b).congr_ae
  filter_upwards [Measure.ae_ne _ (0 : ℝ)] with x hx
  change p.divX.eval x * q.eval x = p.eval x * q.eval x / x
  rw [eval_eq_mul_divX hp x]
  field_simp [hx]

/-- Weighted integration against the Euler operator is a boundary square.
This is the orthogonality identity in the proof of Kabluchko–Marynych (2026),
arXiv:2611.40129, Lemma 2.1. -/
theorem integral_eval_mul_theta_div (p : ℝ[X]) (r : ℝ) :
    (∫ x in 0..r, p.eval x * (theta p).eval x / x) =
      (p.eval r ^ 2 - p.eval 0 ^ 2) / 2 := by
  have heq : (∫ x in 0..r, p.eval x * (theta p).eval x / x) =
      ∫ x in 0..r, p.eval x * p.derivative.eval x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne _ (0 : ℝ)] with x hx
    intro _
    simp only [theta, eval_mul, eval_X]
    field_simp [hx]
  have hderiv (x : ℝ) : HasDerivAt (fun t => p.eval t ^ 2 / 2)
      (p.eval x * p.derivative.eval x) x := by
    convert ((p.hasDerivAt x).pow 2).div_const 2 using 1
    ring
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((p.continuous.mul p.derivative.continuous).intervalIntegrable 0 r)]
  ring

/-- Orthogonality to the Euler derivative under the two boundary conditions in
Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem integral_eval_mul_theta_div_eq_zero {p : ℝ[X]} {r : ℝ}
    (h0 : p.eval 0 = 0) (hr : p.eval r = 0) :
    (∫ x in 0..r, p.eval x * (theta p).eval x / x) = 0 := by
  rw [integral_eval_mul_theta_div, h0, hr]
  norm_num

/-- Lemma 2.1 of Kabluchko–Marynych (2026), arXiv:2611.40129,
at the endpoint `s = 1`, including the exact equality. -/
theorem integral_eval_mul_fractionalEuler_one {p : ℝ[X]} {r : ℝ}
    (h0 : p.eval 0 = 0) (hr : p.eval r = 0) :
    (∫ x in 0..r, p.eval x * (fractionalEuler 1 p).eval x / x) = 0 := by
  rw [fractionalEuler_one]
  exact integral_eval_mul_theta_div_eq_zero h0 hr

/-- The exact negative energy identity at the endpoint `s = 2` of
Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem integral_eval_mul_fractionalEuler_two {p : ℝ[X]} {r : ℝ}
    (hr : p.eval r = 0) :
    (∫ x in 0..r, p.eval x * (fractionalEuler 2 p).eval x / x) =
      -(∫ x in 0..r, x * p.derivative.eval x ^ 2) := by
  have heq : (∫ x in 0..r, p.eval x * (fractionalEuler 2 p).eval x / x) =
      ∫ x in 0..r, p.eval x * (theta p).derivative.eval x := by
    rw [fractionalEuler_two]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne _ (0 : ℝ)] with x hx
    intro _
    simp only [theta, eval_mul, eval_X]
    field_simp [hx]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    p.continuous.continuousOn (theta p).continuous.continuousOn
    (fun x _ => p.hasDerivAt x) (fun x _ => (theta p).hasDerivAt x)
    (p.derivative.continuous.intervalIntegrable 0 r)
    ((theta p).derivative.continuous.intervalIntegrable 0 r)
  rw [heq, hparts, hr]
  simp only [theta, eval_mul, eval_X, mul_zero, zero_mul, sub_zero, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

/-- Lemma 2.1 of Kabluchko–Marynych (2026), arXiv:2611.40129,
at the endpoint `s = 2`. -/
theorem integral_eval_mul_fractionalEuler_two_nonpos {p : ℝ[X]} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : p.eval r = 0) :
    (∫ x in 0..r, p.eval x * (fractionalEuler 2 p).eval x / x) ≤ 0 := by
  rw [integral_eval_mul_fractionalEuler_two hr]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg hr0 fun x hx =>
    mul_nonneg hx.1 (sq_nonneg _))

/-- Scale invariance of the measure `dx/x` under positive dilations, as used in
Kabluchko–Marynych (2026), arXiv:2611.40129, Lemma 2.1. -/
theorem integral_eval_dilate_sq_div (p : ℝ[X]) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ x in 0..r, p.eval (c * x) ^ 2 / x) =
      ∫ x in 0..c * r, p.eval x ^ 2 / x := by
  have heq (x : ℝ) : p.eval (c * x) ^ 2 / x =
      c * (p.eval (c * x) ^ 2 / (c * x)) := by
    by_cases hx : x = 0
    · simp only [hx, mul_zero, div_zero]
    · field_simp
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ => p.eval x ^ 2 / x) hc.ne']
  simp only [mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Dilation is a contraction for the square integral with weight `dx/x`.
This is the norm estimate in Kabluchko–Marynych (2026), arXiv:2611.40129,
Lemma 2.1. -/
theorem integral_eval_dilate_sq_div_le {p : ℝ[X]} (hp : p.eval 0 = 0)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ x in 0..r, p.eval (c * x) ^ 2 / x) ≤
      ∫ x in 0..r, p.eval x ^ 2 / x := by
  rw [integral_eval_dilate_sq_div p r hc]
  apply intervalIntegral.integral_mono_interval le_rfl (mul_nonneg hc.le hr)
    (by nlinarith)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      div_nonneg (sq_nonneg _) hx.1.le
  · simpa only [pow_two] using intervalIntegrable_eval_mul_eval_div hp p 0 r

/-- The dissipative dilation estimate in equation (7) of Kabluchko–Marynych
(2026), arXiv:2611.40129, in the proof of Lemma 2.1. The proof uses the
square inequality `2ab ≤ a²+b²`, together with the dilation contraction. -/
theorem integral_eval_dilate_sub_mul_div_nonpos {p : ℝ[X]} (hp : p.eval 0 = 0)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ x in 0..r, (p.eval (c * x) - p.eval x) * p.eval x / x) ≤ 0 := by
  let q := p.comp (C c * X)
  have hqeval (x : ℝ) : q.eval x = p.eval (c * x) := by
    simp only [q, eval_comp, eval_mul, eval_C, eval_X]
  have hq0 : q.eval 0 = 0 := by rw [hqeval, mul_zero, hp]
  have hd0 : (q - p).eval 0 = 0 := by rw [eval_sub, hq0, hp, sub_self]
  have hqint : IntervalIntegrable (fun x => q.eval x ^ 2 / x) volume 0 r := by
    simpa only [pow_two] using intervalIntegrable_eval_mul_eval_div hq0 q 0 r
  have hpint : IntervalIntegrable (fun x => p.eval x ^ 2 / x) volume 0 r := by
    simpa only [pow_two] using intervalIntegrable_eval_mul_eval_div hp p 0 r
  have hdint := intervalIntegrable_eval_mul_eval_div hd0 p 0 r
  have hle := intervalIntegral.integral_mono_on hr (hdint.const_mul 2)
    (hqint.sub hpint) (fun x hx => ?_)
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hqint hpint] at hle
    simp only [eval_sub, hqeval] at hle
    have hcontract := integral_eval_dilate_sq_div_le hp hr hc hc1
    linarith
  · have hs : 2 * ((q.eval x - p.eval x) * p.eval x) ≤
        q.eval x ^ 2 - p.eval x ^ 2 := by
      nlinarith [sq_nonneg (q.eval x - p.eval x)]
    simpa only [eval_sub, mul_div_assoc, sub_div] using
      div_le_div_of_nonneg_right hs hx.1

end RealRooted.BinomialPower
