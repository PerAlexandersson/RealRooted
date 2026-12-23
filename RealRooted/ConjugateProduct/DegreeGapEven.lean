/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
public import RealRooted.ConjugateProduct.DegreeGapReplay
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer-ray exclusion for an even degree gap

The even-gap witness chooses a real level of sign opposite to `lc(A)/lc(B)`.
The code first makes each tail smaller than a quarter of its leading monomial
at a positive radius. The normalized tail decreases outside this radius, so
the quotient has its asymptotic sign on both outer real rays when the gap is
even. The chosen opposite level therefore has no real outer root.

This file proves the ray-exclusion step with the code's factor `4`, for monic
`B` and the level polynomial `A - y B`. Source:
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

/-- The quarter-tail test at the base radius controls the tail on both closed
outer rays, even if the tail has many zero leading coefficients. -/
theorem abs_eval_sub_leading_lt_of_quarter_tail {p : ℝ[X]} {r t : ℝ}
    (hr : 0 < r) (ht : r ≤ |t|)
    (htail : 4 * coefficientMagnitudeBound p.eraseLead r <
      |p.leadingCoeff| * r ^ p.natDegree) :
    |p.eval t - p.leadingCoeff * t ^ p.natDegree| <
      |p.leadingCoeff * t ^ p.natDegree| := by
  have hbound := coefficientMagnitudeBound_le_mul_div_pow
    (p.eraseLead_natDegree_le.trans (Nat.sub_le _ _)) hr ht
  have hstrict := mul_lt_mul_of_pos_right
    (show coefficientMagnitudeBound p.eraseLead r < |p.leadingCoeff| * r ^ p.natDegree by
      linarith [coefficientMagnitudeBound_nonneg p.eraseLead hr.le])
    (pow_pos (div_pos (hr.trans_le ht) hr) p.natDegree)
  rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne'] at hstrict
  have heval := congrArg (eval t) p.eraseLead_add_C_mul_X_pow
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at heval
  rw [abs_mul, abs_pow, sub_eq_of_eq_add heval.symm]
  simpa only [Real.norm_eq_abs] using
    (norm_eval_le_coefficientMagnitudeBound p.eraseLead (r := |t|) (z := t)
      (by rw [Real.norm_eq_abs])).trans_lt (hbound.trans_lt hstrict)

/-- Under the quarter-tail test, a real polynomial has the sign of its leading
monomial everywhere on both closed outer rays. -/
theorem eval_mul_leading_pos_of_quarter_tail {p : ℝ[X]} {r t : ℝ}
    (hr : 0 < r) (ht : r ≤ |t|)
    (htail : 4 * coefficientMagnitudeBound p.eraseLead r <
      |p.leadingCoeff| * r ^ p.natDegree) :
    0 < p.eval t * (p.leadingCoeff * t ^ p.natDegree) := by
  have h := abs_eval_sub_leading_lt_of_quarter_tail hr ht htail
  rcases lt_trichotomy 0 (p.leadingCoeff * t ^ p.natDegree) with hp | he | hn
  · rw [abs_of_pos hp] at h
    have heval : 0 < p.eval t := by linarith [(abs_lt.mp h).1]
    exact mul_pos heval hp
  · rw [← he, sub_zero, abs_zero] at h
    exact ((not_lt_of_ge (abs_nonneg _)) h).elim
  · rw [abs_of_neg hn] at h
    have heval : p.eval t < 0 := by linarith [(abs_lt.mp h).2]
    exact mul_pos_of_neg_of_neg heval hn

/-- An opposite-sign real level has no real root on either closed outer ray
when the degree gap is even. `B` is monic, as in the compiler's pencil normal form. -/
theorem abs_lt_of_isRoot_sub_C_mul_of_even_gap {A B : ℝ[X]} (hB : B.Monic)
    (hdeg : B.natDegree ≤ A.natDegree) (hgap : Even (A.natDegree - B.natDegree))
    {r y : ℝ} (hr : 0 < r) (hy : y * A.leadingCoeff < 0)
    (hA : 4 * coefficientMagnitudeBound A.eraseLead r <
      |A.leadingCoeff| * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r < r ^ B.natDegree)
    {t : ℝ} (ht : (A - C y * B).IsRoot t) : |t| < r := by
  by_contra! houter
  have ha := eval_mul_leading_pos_of_quarter_tail hr houter hA
  have hb := eval_mul_leading_pos_of_quarter_tail (p := B) hr houter (by
    simpa only [hB.leadingCoeff, abs_one, one_mul] using hBtail)
  rw [hB.leadingCoeff, one_mul] at hb
  have hpow : 0 < t ^ (A.natDegree - B.natDegree) :=
    hgap.pow_pos (by rintro rfl; rw [abs_zero] at houter; linarith)
  have hroot : A.eval t = y * B.eval t := by
    simpa only [IsRoot, eval_sub, eval_mul, eval_C, sub_eq_zero] using ht
  rw [hroot, show A.natDegree = B.natDegree + (A.natDegree - B.natDegree) by lia, pow_add] at ha
  nlinarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy hb) hpow]

end Polynomial
