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
  have hnonneg := coefficientMagnitudeBound_nonneg p.eraseLead hr.le
  have hsmall : coefficientMagnitudeBound p.eraseLead r <
      |p.leadingCoeff| * r ^ p.natDegree := by linarith
  have hratio : 0 < (|t| / r) ^ p.natDegree := pow_pos (div_pos (hr.trans_le ht) hr) _
  have hbound := coefficientMagnitudeBound_le_mul_div_pow
    (p.eraseLead_natDegree_le.trans (Nat.sub_le _ _)) hr ht
  have hstrict := mul_lt_mul_of_pos_right hsmall hratio
  have he : |p.leadingCoeff| * r ^ p.natDegree * (|t| / r) ^ p.natDegree =
      |p.leadingCoeff| * |t| ^ p.natDegree := by
    rw [div_pow]
    field_simp
  rw [he] at hstrict
  have hval := norm_eval_le_coefficientMagnitudeBound p.eraseLead
    (r := |t|) (z := t) (by rw [Real.norm_eq_abs])
  have hpoly : p.eval t - p.leadingCoeff * t ^ p.natDegree = p.eraseLead.eval t := by
    have heval := congrArg (eval t) p.eraseLead_add_C_mul_X_pow
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at heval
    linarith
  rw [hpoly, abs_mul, abs_pow]
  exact (show |p.eraseLead.eval t| ≤ _ by simpa only [Real.norm_eq_abs] using hval).trans_lt
    (hbound.trans_lt hstrict)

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
  have htne : t ≠ 0 := by
    intro he
    rw [he, abs_zero] at houter
    linarith
  have hsum : Even (A.natDegree + B.natDegree) := by
    obtain ⟨k, hk⟩ := hgap
    exact ⟨k + B.natDegree, by lia⟩
  have hpow : 0 < t ^ (A.natDegree + B.natDegree) := hsum.pow_pos htne
  have hprod := mul_pos ha hb
  have he : (A.eval t * (A.leadingCoeff * t ^ A.natDegree)) *
      (B.eval t * t ^ B.natDegree) =
        (A.eval t * B.eval t * A.leadingCoeff) * t ^ (A.natDegree + B.natDegree) := by
    rw [pow_add]
    ring
  rw [he] at hprod
  have hsign : 0 < A.eval t * B.eval t * A.leadingCoeff :=
    (mul_pos_iff_of_pos_right hpow).mp hprod
  have hroot : A.eval t = y * B.eval t := by
    simpa only [IsRoot, eval_sub, eval_mul, eval_C, sub_eq_zero] using ht
  rw [hroot] at hsign
  have hn : y * B.eval t * B.eval t * A.leadingCoeff ≤ 0 := by
    have := mul_nonpos_of_nonpos_of_nonneg hy.le (sq_nonneg (B.eval t))
    nlinarith
  exact not_lt_of_ge hn hsign

end Polynomial
