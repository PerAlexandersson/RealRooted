module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
import Mathlib.Tactic

/-!
# Initial size estimates

These are the initial inequalities used with Lemma 2.2 of Shi-Mei Ma,
*Interlacing of genus polynomials for iterated 3-wheels and 3-prisms*,
arXiv:2612.06072. The polynomials are defined by recurrence; their identification
with embedding counts is in the paper and is not formalized. The applications
settle the GMTW conjecture and the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- The initial wheel values meet the strict size condition at every negative point. -/
theorem wheel_initial_size {s : ℝ} (hs : s < 0) :
    (wheel 0).eval s < max (|(wheel 1).eval s| / (-6 * s))
      (|(wheel 2).eval s| / (36 * s ^ 2)) := by
  have ht : 0 < -6 * s := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_neg hs
  have ht2 : 0 < 36 * s ^ 2 := mul_pos (by norm_num) hs2
  norm_num only [wheel, recurrence, eval_C, eval_add, eval_mul, eval_pow,
    eval_one, eval_ofNat, eval_X]
  by_cases h : (1 / 27 : ℝ) < |1 + 7 * s| / (-6 * s)
  · exact lt_max_of_lt_left h
  · have hb : |1 + 7 * s| ≤ -2 * s / 9 := by
      have := (div_le_iff₀ ht).mp (le_of_not_gt h)
      linarith
    have hb' : |1 + 7 * s| < -s := by linarith
    have hinterval := abs_lt.mp hb'
    have hl : -1 / 6 < s := by linarith [hinterval.1]
    have hu : s < -1 / 8 := by linarith [hinterval.2]
    have h132 : |1 + 132 * s| ≤ -132 * s := by
      rw [abs_of_neg (by linarith : 1 + 132 * s < 0)]
      linarith
    have hm := mul_le_mul h132 hb (abs_nonneg (1 + 7 * s)) (by linarith : 0 ≤ -132 * s)
    have hn := neg_abs_le ((1 + 132 * s) * (1 + 7 * s))
    rw [abs_mul] at hn
    have htail : 118 * s ^ 2 < s ^ 2 * (196 + 468 * s) := by
      nlinarith only [mul_pos hs2 (show 0 < s + 1 / 6 by linarith)]
    have hval : (4 / 3 : ℝ) * s ^ 2 < 1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3 := by
      nlinarith only [hm, hn, htail, hs2]
    apply lt_max_of_lt_right
    apply (lt_div_iff₀ ht2).mpr
    nlinarith only [hval, le_abs_self (1 + 139 * s + 1120 * s ^ 2 + 468 * s ^ 3)]

/-- The initial prism values meet the strict size condition at every negative point. -/
theorem prism_initial_size {s : ℝ} (hs : s < 0) :
    (prism 0).eval s < max (|(prism 1).eval s| / (-6 * s))
      (|(prism 2).eval s| / (36 * s ^ 2)) := by
  have ht : 0 < -6 * s := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_neg hs
  have ht2 : 0 < 36 * s ^ 2 := mul_pos (by norm_num) hs2
  norm_num only [prism, recurrence, eval_C, eval_add, eval_mul, eval_pow,
    eval_one, eval_ofNat, eval_X]
  by_cases h : (4 / 27 : ℝ) < |1 + 19 * s + 12 * s ^ 2| / (-6 * s)
  · exact lt_max_of_lt_left h
  · have hb : |1 + 19 * s + 12 * s ^ 2| ≤ -8 * s / 9 := by
      have := (div_le_iff₀ ht).mp (le_of_not_gt h)
      linarith
    have hb' : |1 + 19 * s + 12 * s ^ 2| < -s := by linarith
    have hu : s < -1 / 20 := by
      have := (abs_lt.mp hb').2
      nlinarith only [this, hs2]
    have h156 : |1 + 156 * s| ≤ -156 * s := by
      rw [abs_of_neg (by linarith : 1 + 156 * s < 0)]
      linarith
    have hm := mul_le_mul h156 hb'.le (abs_nonneg (1 + 19 * s + 12 * s ^ 2))
      (by linarith : 0 ≤ -156 * s)
    have hn := le_abs_self ((1 + 156 * s) * (1 + 19 * s + 12 * s ^ 2))
    rw [abs_mul] at hn
    have htail : 416 * s ^ 2 < s ^ 2 * (416 - 2304 * s) := by
      nlinarith only [mul_pos hs2 (show 0 < -s by linarith)]
    have hval : 1 + 175 * s + 2560 * s ^ 2 + 4176 * s ^ 3 < -(16 / 3 : ℝ) * s ^ 2 := by
      nlinarith only [hm, hn, htail, hs2]
    apply lt_max_of_lt_right
    apply (lt_div_iff₀ ht2).mpr
    nlinarith only [hval, neg_abs_le (1 + 175 * s + 2560 * s ^ 2 + 4176 * s ^ 3)]

/-- At a zero of the first prism, the initial outer values have opposite signs. -/
theorem prism_initial_root_sign {s : ℝ} (hs : s < 0) (hr : (prism 1).IsRoot s) :
    (prism 0).eval s * (prism 2).eval s < 0 := by
  have he : 1 + 19 * s + 12 * s ^ 2 = 0 := by
    simpa [Polynomial.IsRoot.def, prism, recurrence] using hr
  have hsq : 0 < s ^ 2 := sq_pos_of_neg hs
  have hcube : s ^ 3 < 0 := by nlinarith [mul_pos hsq (show 0 < -s by linarith)]
  norm_num [prism, recurrence]
  nlinarith only [he, hsq, hcube, mul_eq_zero_of_left he (1 + 156 * s)]

end RealRooted.GenusPolynomials
