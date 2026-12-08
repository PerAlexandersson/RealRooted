module

public import RealRooted.CombinatorialExamples.GenusPolynomials.Basic
public import RealRooted.Basic.ProperPosition
import RealRooted.Interlacing.InsertedRoot
import RealRooted.Linear
import Mathlib.Tactic

/-!
# Initial inserted-root interlacings

We verify the initial interlacings in Shi-Mei Ma, *Interlacing of genus
polynomials for iterated 3-wheels and 3-prisms*, arXiv:2612.06072.
The polynomials are defined by recurrence; their identification with embedding
counts is in the paper and is not formalized. These are the initial cases for
the GMTW conjecture and the prism case of Stahl's Conjecture 6.9.
-/

public section

open Polynomial

namespace RealRooted.GenusPolynomials

/-- The second wheel is negative throughout the interval containing both
wheel insertion points used in the paper. -/
theorem wheel_two_eval_neg {a : ℝ} (hl : -11 / 100 < a) (hu : a ≤ -1 / 10) :
    (wheel 2).eval a < 0 := by
  have ha : a < 0 := by linarith
  have hsq : 0 < a ^ 2 := sq_pos_of_neg ha
  have hcub : a ^ 3 < 0 := by nlinarith [mul_neg_of_pos_of_neg hsq ha]
  have hmul := mul_neg_of_neg_of_pos ha (show 0 < 139 + 1120 * a - 15 by linarith)
  norm_num [wheel, recurrence]
  nlinarith only [hmul, hcub, hu]

/-- The initial wheel interlacing works for every insertion point between
`-11/100` and `-1/10`, including the second quadratic insertion point. -/
theorem wheel_inserted_initial {a : ℝ} (hl : -11 / 100 < a) (hu : a ≤ -1 / 10) :
    (StrictInterl ((X - C a) * wheel 1) (wheel 2) ∧
      ∀ r, ((X - C a) * wheel 1).IsRoot r → ¬(wheel 2).IsRoot r) ∧
      ∀ r, (wheel 2).IsRoot r → r < 0 := by
  have ha : a < 0 := by linarith
  have hp := (wheel_pos_natDegree 1).1
  have hg := (wheel_pos_natDegree 2).1
  have hlin : HasPosLeadingCoeff (X - C a) :=
    hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
  have hsplit : (wheel 1).Splits :=
    Splits.of_natDegree_le_one (by rw [(wheel_pos_natDegree 1).2])
  have hd : ((X - C a) * wheel 1).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hp.ne_zero, natDegree_X_sub_C,
      (wheel_pos_natDegree 1).2]
  have hstep := strictInterl_and_no_common_of_eval_mul_derivative_neg
    ((Splits.X_sub_C a).mul hsplit) (hlin.mul hp) hg (by lia :
      ((X - C a) * wheel 1).natDegree ≠ 0)
    (by rw [hd, (wheel_pos_natDegree 2).2]; norm_num)
    (by rw [hd, (wheel_pos_natDegree 2).2]) (by
      intro r hr
      have hr' : (r - a) * (1 + 7 * r) = 0 := by
        simpa [Polynomial.IsRoot.def, wheel, recurrence] using hr
      rcases mul_eq_zero.mp hr' with hr' | hr'
      · have : r = a := sub_eq_zero.mp hr'
        subst r
        have hw : 0 < (wheel 1).eval a := by
          norm_num [wheel, recurrence]
          linarith
        have hs := mul_neg_of_neg_of_pos (wheel_two_eval_neg hl hu) hw
        simpa [derivative_mul] using hs
      · have he : r = -1 / 7 := by linarith
        subst r
        have hb : (wheel 2).eval (-1 / 7) = (904 / 343 : ℝ) := by
          norm_num [wheel, recurrence]
        rw [hb]
        norm_num [wheel, recurrence, derivative_mul]
        linarith)
  refine ⟨hstep, hstep.1.roots_neg_of_eval_zero_pos hg (by rw [wheel_eval_zero 1]; norm_num) ?_⟩
  intro r hr
  have hr' : (r - a) * (1 + 7 * r) = 0 := by
    simpa [Polynomial.IsRoot.def, wheel, recurrence] using hr
  rcases mul_eq_zero.mp hr' with hr' | hr' <;> linarith

/-- The initial prism is negative at every possible quadratic insertion point. -/
theorem prism_one_eval_neg {a : ℝ} (hl : -11 / 100 < a) (hu : a < -1 / 10) :
    (prism 1).eval a < 0 := by
  have ha : a < 0 := by linarith
  have hm := mul_neg_of_neg_of_pos ha (show 0 < 19 + 12 * a - 17 by linarith)
  norm_num [prism, recurrence]
  nlinarith only [hm, hu]

/-- The constant initial prism with an inserted root precedes the first prism. -/
theorem prism_inserted_initial {a : ℝ} (hl : -11 / 100 < a) (hu : a < -1 / 10) :
    (StrictInterl ((X - C a) * prism 0) (prism 1) ∧
      ∀ r, ((X - C a) * prism 0).IsRoot r → ¬(prism 1).IsRoot r) ∧
      ∀ r, (prism 1).IsRoot r → r < 0 := by
  have ha : a < 0 := by linarith
  have hp := (prism_pos_natDegree 0).1
  have hg := (prism_pos_natDegree 1).1
  have hlin : HasPosLeadingCoeff (X - C a) :=
    hasPosLeadingCoeff_of_monic (monic_X_sub_C a)
  have hsplit : (prism 0).Splits := by simp [prism, recurrence]
  have hd : ((X - C a) * prism 0).natDegree = 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hp.ne_zero, natDegree_X_sub_C,
      (prism_pos_natDegree 0).2]
  have hstep := strictInterl_and_no_common_of_eval_mul_derivative_neg
    ((Splits.X_sub_C a).mul hsplit) (hlin.mul hp) hg (by lia :
      ((X - C a) * prism 0).natDegree ≠ 0)
    (by rw [hd, (prism_pos_natDegree 1).2]; norm_num)
    (by rw [hd, (prism_pos_natDegree 1).2]) (by
      intro r hr
      have he : r = a := by
        have : (r - a) * (4 / 27 : ℝ) = 0 := by
          simpa [Polynomial.IsRoot.def, prism, recurrence] using hr
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · norm_num at h
      subst r
      have hs := mul_neg_of_neg_of_pos (prism_one_eval_neg hl hu) (by norm_num : (0 : ℝ) < 4 / 27)
      simpa [derivative_mul, prism, recurrence] using hs)
  refine ⟨hstep, hstep.1.roots_neg_of_eval_zero_pos hg (by rw [prism_eval_zero 0]; norm_num) ?_⟩
  intro r hr
  have : (r - a) * (4 / 27 : ℝ) = 0 := by
    simpa [Polynomial.IsRoot.def, prism, recurrence] using hr
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · norm_num at h

end RealRooted.GenusPolynomials
