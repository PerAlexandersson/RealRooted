module

public import RealRooted.Basic.Coefficients
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.OuterDifference
import RealRooted.Wronskian.Forward
import Mathlib.Algebra.Polynomial.Inductions

/-!
# An anchored quotient inequality for interlacing polynomials

The cleared partial-fraction inequality in Theorem 1 of the unpublished
A157012 short-proof manuscript (with its referee corrections). We prove it
by dividing the constant-anchored difference by `X` and applying the existing
Wronskian certificate, so the inequality also holds at roots of the denominator.
-/

public section

open Polynomial

namespace RealRooted

/-- The tangent remainder of a consecutive-degree interlacing quotient with
negative poles is bounded below by its value at zero. This division-free
form remains valid at the poles and when the denominator is constant. -/
theorem StrictInterl.eval_mul_sub_mul_wronskian_ge
    {f g : ℝ[X]} (hfg : StrictInterl f g)
    (hf : HasPosLeadingCoeff f) (hg : HasPosLeadingCoeff g)
    (hd : g.natDegree = f.natDegree + 1) (hc : IsCoprime f g)
    (hneg : ∀ r, f.IsRoot r → r < 0) (hzero : 0 < f.eval 0) (x : ℝ) :
    g.eval 0 / f.eval 0 * f.eval x ^ 2 ≤
      g.eval x * f.eval x -
        x * (g.derivative.eval x * f.eval x - g.eval x * f.derivative.eval x) := by
  let k := g.eval 0 / f.eval 0
  let p := g - C k * f
  let q := p.divX
  have hp0 : p.coeff 0 = 0 := by
    simp only [p, coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, k]
    rw [div_mul_cancel₀ _ hzero.ne', sub_self]
  have hform : g = C k * f + X * q := by
    have he : X * q = p := by
      simpa only [hp0, C_0, add_zero] using X_mul_divX_add p
    dsimp only [p] at he
    linear_combination -he
  have hqdeg : q.natDegree ≤ f.natDegree := by
    have hpdeg : p.natDegree ≤ g.natDegree := by
      apply (natDegree_sub_le _ _).trans
      apply max_le le_rfl
      exact (natDegree_C_mul_le _ _).trans (by lia)
    rw [show q.natDegree = p.natDegree - 1 from natDegree_divX_eq_natDegree_tsub_one]
    lia
  have hW : ∀ t, 0 ≤ (-q).derivative.eval t * f.eval t -
      (-q).eval t * f.derivative.eval t := by
    by_cases hfd : f.natDegree = 0
    · have hqd : q.natDegree = 0 := by lia
      intro t
      simp only [derivative_neg, derivative_eq_zero.mpr hqd,
        derivative_eq_zero.mpr hfd, eval_neg, eval_zero, neg_zero,
        zero_mul, mul_zero, sub_zero, le_refl]
    · have hroot : ∀ r, f.IsRoot r →
          0 < (-q).derivative.eval r * f.eval r -
            (-q).eval r * f.derivative.eval r := by
        intro r hr
        have hs := hfg.eval_mul_derivative_neg_of_left_root_of_isCoprime hf hg hc hr
        have he := congrArg (Polynomial.eval r) hform
        simp only [eval_add, eval_mul, eval_C, eval_X, hr.eq_zero, mul_zero,
          zero_add] at he
        rw [he] at hs
        have hprod : 0 < q.eval r * f.derivative.eval r := by
          have hn := hneg r hr
          nlinarith
        simpa only [eval_neg, hr.eq_zero, mul_zero, neg_mul, sub_neg_eq_add,
          zero_add] using hprod
      exact fun t => (wronskian_pos_of_pos_at_roots hfg.1.2
        (d := f.natDegree - 1) (by lia) (by rw [natDegree_neg]; lia) hroot t).le
  have he := congrArg (Polynomial.eval x) hform
  have hed := congrArg (fun p : ℝ[X] => p.derivative.eval x) hform
  simp only [eval_add, eval_mul, eval_C, eval_X] at he
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
    zero_mul, one_mul, eval_add, eval_mul, eval_C, eval_X, zero_add] at hed
  have hw := mul_nonneg (sq_nonneg x) (hW x)
  simp only [derivative_neg, eval_neg] at hw
  dsimp only [k] at he hed
  rw [he, hed]
  nlinarith only [hw]

end RealRooted
