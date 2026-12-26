module

import RealRooted.CoefficientDominance.LogConcavity
import RealRooted.RootCounting.Threshold.Basic
import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Signed evaluation from log-concave coefficient dominance

Positive log-concavity and two small adjacent term ratios make the central
coefficient term dominant. This converts that coefficient certificate into the
signed evaluation needed by thresholded root counting.
-/

public section

namespace RealRooted.RootCounting

open Polynomial

/-- A positive log-concave coefficient sequence fixes the sign at `-s` when
each adjacent coefficient term is less than one third of the central term. -/
theorem sign_of_dominant_logConcave {p : ℝ[X]} {N : ℕ} (hdegree : p.natDegree = N)
    (hpositive : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    {s : ℝ} (hs : 0 < s) (j : ℕ) (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    (hupper : (p.coeff (j + 1) * s ^ (j + 1)) / (p.coeff j * s ^ j) < 1 / 3)
    (hlower : (p.coeff (j - 1) * s ^ (j - 1)) / (p.coeff j * s ^ j) < 1 / 3) :
    0 < (-1 : ℝ) ^ j * p.eval (-s) := by
  have hpositive_j : 0 < p.coeff j := hpositive j (by lia)
  have hdegree_lt : p.natDegree < N + 1 := by rw [hdegree]; lia
  have hjN : j < N + 1 := by lia
  refine sign_of_dominant hs hdegree_lt hjN hpositive_j ?_
  exact CoefficientDominance.sum_abs_coeff_mul_pow_erase_lt_of_logConcave hpositive
    hlog_concave hs j hj hnext hupper hlower

/-- Division-free adjacent-term bounds imply the hypotheses of
`sign_of_dominant_logConcave`. -/
theorem sign_of_dominant_logConcave_of_adjacent_bounds
    {p : ℝ[X]} {N : ℕ} (hdegree : p.natDegree = N)
    (hpositive : ∀ i, i ≤ N → 0 < p.coeff i)
    (hlog_concave : ∀ i, 0 < i → i < N →
      p.coeff (i - 1) * p.coeff (i + 1) ≤ (p.coeff i) ^ 2)
    (j : ℕ) (hj : 1 ≤ j) (hnext : j + 1 ≤ N)
    {s : ℝ} (hs : 0 < s)
    (hupper : 3 * p.coeff (j + 1) * s < p.coeff j)
    (hlower : 3 * p.coeff (j - 1) < p.coeff j * s) :
    0 < (-1 : ℝ) ^ j * p.eval (-s) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by lia⟩
  rw [Nat.add_sub_cancel] at hlower
  have hden : 0 < p.coeff (i + 1) * s ^ (i + 1) := mul_pos (hpositive _ (by lia)) (pow_pos hs _)
  refine sign_of_dominant_logConcave hdegree hpositive hlog_concave hs _ hj hnext ?_ ?_ <;>
    rw [div_lt_div_iff₀ hden (by norm_num)]
  · rw [pow_succ]
    nlinarith [mul_lt_mul_of_pos_right hupper (pow_pos hs (i + 1))]
  · rw [Nat.add_sub_cancel, pow_succ]
    nlinarith [mul_lt_mul_of_pos_right hlower (pow_pos hs i)]

end RealRooted.RootCounting
