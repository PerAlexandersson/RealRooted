module

public import RealRooted.DerivativeProduct.ProductPower
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
import RealRooted.DerivativeProduct.ProductPowerEvaluation
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform

/-!
# First derivatives of product-power maps at zeros of the weight

At a zero `e` of the weight, evaluation plus `c 1 * w'(e)` times derivative is a
multiplicative character. It gives the first endpoint derivative by a divided difference,
for both generalized diamond and Poisson products.

Source: unpublished manuscript, [RealRooted #2375]
(https://github.com/PerAlexandersson/RealRooted/issues/2375).
-/

public section

open Polynomial

namespace RealRooted

variable {w : ℝ[X]} {c : ℕ → ℝ} {e : ℝ}

/-- The derivative of a derivative product at a zero of the weight receives contributions
only from the zeroth and first summands. -/
theorem eval_derivative_derivProduct_of_eval_eq_zero {w : ℝ[X]} {c : ℕ → ℝ} {e : ℝ}
    (he : w.eval e = 0) (f g : ℝ[X]) :
    (derivProduct w c f g).derivative.eval e =
      c 0 * (f.derivative.eval e * g.eval e + f.eval e * g.derivative.eval e) +
        c 1 * w.derivative.eval e * f.derivative.eval e * g.derivative.eval e := by
  rw [derivProduct_eq_sum_range (N := f.natDegree + 3) (by lia), derivative_sum,
    eval_finsetSum]
  have hz (k : ℕ) :
      ((C (c (k + 2)) * w ^ (k + 2) * (derivative^[k + 2]) f *
        (derivative^[k + 2]) g).derivative).eval e = 0 := by
    simp [derivative_mul, derivative_pow, he, pow_succ]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range (f.natDegree + 1),
      ((C (c (k + 1 + 1)) * w ^ (k + 1 + 1) * (derivative^[k + 1 + 1]) f *
        (derivative^[k + 1 + 1]) g).derivative).eval e = 0 :=
    Finset.sum_eq_zero fun k _ => hz k
  rw [hsum]
  simp only [Function.iterate_zero, Function.iterate_one, id, pow_zero, pow_one,
    mul_one, derivative_mul, derivative_C, zero_mul, mul_zero,
    zero_add, add_zero, eval_add, eval_mul, eval_C, he]
  ring

/-- Evaluation plus a scaled first derivative is a multiplicative endpoint character. -/
theorem endpoint_first_character_mul (hc0 : c 0 = 1) (he : w.eval e = 0)
    (u v : ℝ[X]) :
    (derivProduct w c u v).eval e + c 1 * w.derivative.eval e *
        (derivProduct w c u v).derivative.eval e =
      (u.eval e + c 1 * w.derivative.eval e * u.derivative.eval e) *
        (v.eval e + c 1 * w.derivative.eval e * v.derivative.eval e) := by
  rw [eval_derivProduct_of_eval_eq_zero he, hc0, one_mul,
    eval_derivative_derivProduct_of_eval_eq_zero he, hc0, one_mul]
  ring

/-- The first endpoint character of a product-power image is the source evaluated at the
first endpoint character of the kernel. Associativity is not needed. -/
theorem endpoint_first_character_derivProductPowMap (hc0 : c 0 = 1)
    (he : w.eval e = 0) (g p : ℝ[X]) :
    (derivProductPowMap w c g p).eval e + c 1 * w.derivative.eval e *
        (derivProductPowMap w c g p).derivative.eval e =
      p.eval (g.eval e + c 1 * w.derivative.eval e * g.derivative.eval e) := by
  induction p using Polynomial.induction_on with
  | C a => simp [derivProductPowMap_C]
  | add p q hp hq =>
    simp only [map_add, eval_add] at *
    linear_combination hp + hq
  | monomial n a ih =>
    have hx : C a * X ^ (n + 1) = X * (C a * X ^ n) := by ring
    rw [hx, derivProductPowMap_X_mul, endpoint_first_character_mul hc0 he, ih]
    simp only [eval_mul, eval_X]

/-- The first endpoint derivative is a divided difference of source evaluations. -/
theorem eval_derivative_derivProductPowMap (hc0 : c 0 = 1) (he : w.eval e = 0)
    (g p : ℝ[X]) :
    c 1 * w.derivative.eval e * (derivProductPowMap w c g p).derivative.eval e =
      p.eval (g.eval e + c 1 * w.derivative.eval e * g.derivative.eval e) -
        p.eval (g.eval e) := by
  have h := endpoint_first_character_derivProductPowMap hc0 he g p
  rw [eval_derivProductPowMap_of_eval_eq_zero hc0 he] at h
  linarith

end RealRooted
