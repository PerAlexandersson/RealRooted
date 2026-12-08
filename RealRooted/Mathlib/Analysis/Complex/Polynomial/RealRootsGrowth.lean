/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Quadratic exponential growth of real splitting polynomials

The estimate uses the first two logarithmic derivatives at a real point where the
polynomial does not vanish. It is the polynomial growth step in the converse
Laguerre–Pólya characterization (RealRooted issue #1868).
-/

public section

open Polynomial Complex

namespace Complex

/-- The norm of an affine factor is bounded by an exponential involving its real part
and squared norm. -/
theorem norm_one_add_le_exp_re_add_norm_sq (z : ℂ) :
    ‖1 + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  have hnorm : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hexp := Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)
  have heq : Real.exp (z.re + ‖z‖ ^ 2 / 2) ^ 2 =
      Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  nlinarith [Real.exp_pos (z.re + ‖z‖ ^ 2 / 2), norm_nonneg (1 + z)]

/-- The affine-factor growth estimate after translating by a nonzero real constant. -/
theorem norm_ofReal_add_le_exp {a : ℝ} (ha : a ≠ 0) (z : ℂ) :
    ‖(a : ℂ) + z‖ ≤ |a| * Real.exp (z.re / a + ‖z‖ ^ 2 / (2 * a ^ 2)) := by
  have h := mul_le_mul_of_nonneg_left (norm_one_add_le_exp_re_add_norm_sq (z / a))
    (abs_nonneg a)
  have hleft : |a| * ‖1 + z / (a : ℂ)‖ = ‖(a : ℂ) + z‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
    congr 1
    field_simp [ha]
  rw [hleft] at h
  convert h using 2
  simp only [Complex.div_ofReal_re, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_pow, sq_abs]
  ring

end Complex

namespace Polynomial

private theorem eval_derivative_mul_div_eval {p q : ℝ[X]} {x : ℝ}
    (hp : p.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    (p * q).derivative.eval x / (p * q).eval x =
      p.derivative.eval x / p.eval x + q.derivative.eval x / q.eval x := by
  simp only [derivative_mul, eval_add, eval_mul]
  field_simp

private theorem eval_derivative_mul_sq_sub_div_eval {p q : ℝ[X]} {x : ℝ}
    (hp : p.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    ((p * q).derivative.eval x / (p * q).eval x) ^ 2 -
        (p * q).derivative.derivative.eval x / (p * q).eval x =
      ((p.derivative.eval x / p.eval x) ^ 2 - p.derivative.derivative.eval x / p.eval x) +
        ((q.derivative.eval x / q.eval x) ^ 2 - q.derivative.derivative.eval x / q.eval x) := by
  simp only [derivative_mul, derivative_add, eval_add, eval_mul]
  field_simp
  ring

/-- The sum of squared reciprocal distances to the roots of a splitting polynomial is
the negative second logarithmic derivative. Roots are counted with multiplicity. -/
theorem Splits.sum_inv_sq_sub_roots {p : ℝ[X]} (hp : p.Splits) {x : ℝ}
    (hx : p.eval x ≠ 0) :
    (p.roots.map (fun r => (x - r)⁻¹ ^ 2)).sum =
      (p.derivative.eval x / p.eval x) ^ 2 - p.derivative.derivative.eval x / p.eval x := by
  classical
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp
    · simp
  | one => simp
  | mul p q _ _ ihp ihq =>
    have hp : p.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).1
    have hq : q.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).2
    have hpq : p * q ≠ 0 := by
      intro h
      apply hx
      rw [h, eval_zero]
    rw [roots_mul hpq, Multiset.map_add, Multiset.sum_add, ihp hp, ihq hq,
      eval_derivative_mul_sq_sub_div_eval hp hq]

/-- A real splitting polynomial has a quadratic exponential bound determined by its
first two derivatives at any real point where it does not vanish. -/
theorem Splits.norm_aeval_add_le_exp {p : ℝ[X]} (hp : p.Splits) {x : ℝ}
    (hx : p.eval x ≠ 0) (z : ℂ) :
    ‖aeval ((x : ℂ) + z) p‖ ≤ |p.eval x| *
      Real.exp (p.derivative.eval x / p.eval x * z.re +
        ((p.derivative.eval x / p.eval x) ^ 2 -
          p.derivative.derivative.eval x / p.eval x) * ‖z‖ ^ 2 / 2) := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp
    · simp only [derivative_X, derivative_C, add_zero, derivative_one,
        eval_add, eval_X, eval_C, eval_one, eval_zero, zero_div, sub_zero, map_add,
        aeval_X, aeval_C] at hx ⊢
      have h := Complex.norm_ofReal_add_le_exp hx z
      convert h using 1
      · simp only [Complex.ofReal_add, Algebra.algebraMap_eq_smul_one,
          Complex.real_smul, mul_one]
        congr 1
        ring
      · congr 2
        field_simp
  | one => simp
  | mul p q _ _ ihp ihq =>
    have hp : p.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).1
    have hq : q.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).2
    rw [map_mul, norm_mul]
    have h := mul_le_mul (ihp hp) (ihq hq) (norm_nonneg _) (by positivity)
    refine h.trans_eq ?_
    rw [eval_derivative_mul_sq_sub_div_eval hp hq,
      eval_derivative_mul_div_eval hp hq, eval_mul, abs_mul]
    simp only [add_mul, add_div, Real.exp_add]
    ring

/-- To the right of all its roots, a real splitting polynomial has an exponential
bound controlled by its logarithmic derivative. -/
theorem Splits.norm_aeval_add_le_exp_of_roots_lt {p : ℝ[X]} (hp : p.Splits) {x : ℝ}
    (hx : p.eval x ≠ 0) (hroots : ∀ r ∈ p.roots, r < x) (z : ℂ) :
    ‖aeval ((x : ℂ) + z) p‖ ≤ |p.eval x| *
      Real.exp (p.derivative.eval x / p.eval x * ‖z‖) := by
  classical
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp
    · have ha : 0 < x + a := by
        have h := hroots (-a) (by simp)
        linarith
      simp only [derivative_X, derivative_C, add_zero, eval_add, eval_X, eval_C,
        eval_one, map_add, aeval_X, aeval_C]
      have hn : ‖(x : ℂ) + z + (algebraMap ℝ ℂ) a‖ ≤ x + a + ‖z‖ := by
        have heq : (x : ℂ) + z + (algebraMap ℝ ℂ) a = ((x + a : ℝ) : ℂ) + z := by
          change (x : ℂ) + z + (a : ℂ) = ((x + a : ℝ) : ℂ) + z
          push_cast
          ring
        rw [heq]
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using
          norm_add_le ((x + a : ℝ) : ℂ) z
      refine hn.trans ?_
      rw [abs_of_pos ha]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖z‖ / (x + a))) ha.le
      convert h using 1 <;> field_simp
      ring
  | one => simp
  | mul p q _ _ ihp ihq =>
    have hp : p.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).1
    have hq : q.eval x ≠ 0 := (mul_ne_zero_iff.mp (by simpa only [eval_mul] using hx)).2
    have hpq : p * q ≠ 0 := by
      intro h
      apply hx
      rw [h, eval_zero]
    rw [roots_mul hpq] at hroots
    have hpr : ∀ r ∈ p.roots, r < x := fun r hr =>
      hroots r (Multiset.mem_add.mpr (Or.inl hr))
    have hqr : ∀ r ∈ q.roots, r < x := fun r hr =>
      hroots r (Multiset.mem_add.mpr (Or.inr hr))
    rw [map_mul, norm_mul]
    refine (mul_le_mul (ihp hp hpr) (ihq hq hqr) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [eval_derivative_mul_div_eval hp hq, eval_mul, abs_mul, add_mul, Real.exp_add]
    ring

end Polynomial
