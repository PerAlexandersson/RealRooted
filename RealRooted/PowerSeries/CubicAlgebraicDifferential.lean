/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Tactic

/-!
# Differential certificates for quadratic algebraic branches

A polynomial certificate gives a first-order differential equation for any
branch of a quadratic whose derivative in the algebraic variable is a unit.
The two derivations can be formal partial derivatives. Source: RealRooted
issue #2231, equations (4)--(7), and the unpublished short proof of A114580.
-/

public section

namespace Derivation

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R A] [Algebra S A]

omit [Algebra R A] [Algebra S A] in
/-- Algebraic elimination for the derivatives of a nonsingular quadratic branch. -/
theorem quadratic_linear_identity (a c f da dc df ea ec ef u v w r : A)
    (hq : a * f ^ 2 - c * f + 1 = 0)
    (ht : da * f ^ 2 + 2 * a * f * df - dc * f - c * df = 0)
    (hx : ea * f ^ 2 + 2 * a * f * ef - ec * f - c * ef = 0)
    (ha : -u * da - w * ea + 2 * a * v = a * r * c)
    (hc : u * dc + w * ec - v * c - 2 * a * r = -r * c ^ 2)
    (hf : IsUnit (2 * a * f - c)) : u * df + w * ef + v * f = r := by
  have hprod : (2 * a * f - c) * (u * df + w * ef + v * f - r) = 0 := by
    linear_combination u * ht + w * hx + f ^ 2 * ha + f * hc + r * c * hq
  apply sub_eq_zero.mp
  apply hf.mul_left_cancel
  rw [mul_zero]
  exact hprod

/-- A quadratic algebraic equation and its two polynomial certificates imply
an affine differential identity for every nonsingular branch. -/
theorem quadratic_derivative_eq_of_certificate (dt : Derivation R A A)
    (dx : Derivation S A A)
    (a c f u v w r : A) (hq : a * f ^ 2 - c * f + 1 = 0)
    (ha : -u * dt a - w * dx a + 2 * a * v = a * r * c)
    (hc : u * dt c + w * dx c - v * c - 2 * a * r = -r * c ^ 2)
    (hf : IsUnit (2 * a * f - c)) :
    u * dt f + w * dx f + v * f = r := by
  have ht := congrArg dt hq
  have hx := congrArg dx hq
  simp only [map_add, map_sub, leibniz, leibniz_pow, smul_eq_mul,
    map_one_eq_zero, map_zero, add_zero] at ht hx
  have hprod : (2 * a * f - c) * (u * dt f + w * dx f + v * f - r) = 0 := by
    linear_combination u * ht + w * hx + f ^ 2 * ha + f * hc + r * c * hq
  apply sub_eq_zero.mp
  apply hf.mul_left_cancel
  rw [mul_zero]
  exact hprod

private theorem eval_equivPolynomialSelf (p : PolynomialModule A A) (f : A) :
    Polynomial.eval f (PolynomialModule.equivPolynomialSelf p) =
      PolynomialModule.eval f p := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | single n a =>
    simp only [PolynomialModule.equivPolynomialSelf_apply_eq,
      PolynomialModule.equivPolynomial_single, Polynomial.eval_monomial,
      PolynomialModule.eval_single, smul_eq_mul, mul_comm]

/-- A polynomial differential certificate implies its affine differential equation
at every branch where the derivative in the algebraic variable is a unit.
This is the sufficient certificate criterion of issue #2231, equation (7). -/
theorem derivative_eval_eq_of_certificate (dt : Derivation R A A)
    (dx : Derivation S A A)
    (q : Polynomial A) (f u v w r m : A) (hq : q.eval f = 0)
    (hcert : Polynomial.C u * PolynomialModule.equivPolynomialSelf (dt.mapCoeffs q) +
      Polynomial.C w * PolynomialModule.equivPolynomialSelf (dx.mapCoeffs q) +
      (Polynomial.C r - Polynomial.C v * Polynomial.X) * q.derivative =
        Polynomial.C m * q)
    (hf : IsUnit (q.derivative.eval f)) :
    u * dt f + w * dx f + v * f = r := by
  have ht := dt.apply_eval_eq f q
  have hx := dx.apply_eval_eq f q
  rw [hq, map_zero, ← eval_equivPolynomialSelf] at ht hx
  simp only [smul_eq_mul] at ht hx
  have he := congrArg (Polynomial.eval f) hcert
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, hq, mul_zero] at he
  have hprod : q.derivative.eval f * (u * dt f + w * dx f + v * f - r) = 0 := by
    linear_combination -u * ht - w * hx - he
  apply sub_eq_zero.mp
  apply hf.mul_left_cancel
  rw [mul_zero]
  exact hprod

end Derivation
