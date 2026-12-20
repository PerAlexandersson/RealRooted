module

public import RealRooted.Applications.EulerianVariations.TernaryRuns.Recurrence
import RealRooted.Linear
import RealRooted.MaWang.DerivativeStep
public import RealRooted.PFPolynomial

/-!
# Ternary increasing runs

This file proves the real-rootedness result for the ternary increasing-run
polynomials in Theorem `thm:ternaryRuns`, under Section
`sec:furtherFamilies`, of
[arXiv:2609.07325](https://arxiv.org/abs/2609.07325).

The paper identifies the recurrence family with the enumerator of increasing
runs in ternary words. That counting identity is cited rather than formalized
here; the interlacing and real-rootedness consequences are proved from the
explicit recurrence.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.EulerianVariations

private lemma ternaryRunPolynomial_succ_eq_linear_add_derivative (n : ℕ) :
    ternaryRunPolynomial (n + 1) =
      (C (-(n : ℝ) / ((n : ℝ) + 1)) +
          C ((4 * (n : ℝ) + 3) / ((n : ℝ) + 1)) * X) *
          ternaryRunPolynomial n +
        (C (3 / ((n : ℝ) + 1)) * X * (1 - X)) *
          (ternaryRunPolynomial n).derivative := by
  rw [ternaryRunPolynomial_succ, show -3 / ((n : ℝ) + 1) = -(3 / ((n : ℝ) + 1)) by ring]
  simp only [map_neg]
  ring

/-- Consecutive ternary-run polynomials are in weak interlacing. -/
theorem ternaryRunPolynomial_strictInterl (n : ℕ) :
    StrictInterl (ternaryRunPolynomial n) (ternaryRunPolynomial (n + 1)) := by
  induction n with
  | zero =>
      have hdeg : (ternaryRunPolynomial 1).natDegree = 1 :=
        natDegree_ternaryRunPolynomial 1
      simpa [ternaryRunPolynomial] using (interlaces_one_linear hdeg).toStrictInterl
  | succ n ih =>
      have hF := ternaryRunPolynomial_succ_eq_linear_add_derivative (n + 1)
      have hpos := ternaryRunPolynomial_pos_leadingCoeff
      rw [hF]
      refine MaWang.strictInterl_derivative_of_nonpos_of_splits ih.2.1.2 ?_ ?_ ?_ (hpos _) ?_
      · rw [← hF, natDegree_ternaryRunPolynomial, natDegree_ternaryRunPolynomial]
        lia
      · rw [← hF, natDegree_ternaryRunPolynomial, natDegree_ternaryRunPolynomial]
      · rw [← hF]
        exact hpos _
      · intro r hr
        have := isRoot_nonpos_of_hasNonnegCoeffs (ternaryRunPolynomial_hasNonnegCoeffs (n + 1))
          (hpos _).ne_zero hr
        simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) this) (by linarith)

/-- The ternary increasing-run recurrence polynomial is a Pólya-frequency
polynomial at every rank. -/
theorem ternaryRunPolynomial_isPF (n : ℕ) :
    IsPFPolynomial (ternaryRunPolynomial n) := by
  apply IsPFPolynomial.of_realRooted_nonneg
    (ternaryRunPolynomial_hasNonnegCoeffs n)
  cases n with
  | zero => simp [ternaryRunPolynomial]
  | succ n => exact (ternaryRunPolynomial_strictInterl n).2.1.2

end RealRooted.Applications.EulerianVariations
