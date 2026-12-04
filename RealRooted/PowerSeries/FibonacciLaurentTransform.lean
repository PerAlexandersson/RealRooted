/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.RankTwoMatching.Transform
public import RealRooted.GarloffWagner.Iterated
import RealRooted.Linear
import RealRooted.Hadamard.Grace
import Mathlib.Tactic

/-!
# The integrated rank-two binomial transform

The transform in the unpublished, refereed short proof of A114690 is the
rank-two matching transform followed by Garloff–Wagner integration and removal
of the factor `X`. See RealRooted issue #2216 for the earlier Lagrange route.
-/

@[expose] public section

noncomputable section

namespace RealRooted.FibonacciLaurent

open Polynomial

/-- The normalized binomial transform with coefficient
`∑ j, fⱼ choose(j,k) choose(M-j,k) / (k+1)`. -/
def binomialTransform (M : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (divFactorialShift 1 (Graph.rankTwoBinomialTransform p M)).divX

/-- Integrating the matching transform gives `X` times the normalized transform. -/
theorem X_mul_binomialTransform (M : ℕ) (p : ℝ[X]) :
    X * binomialTransform M p = divFactorialShift 1 (Graph.rankTwoBinomialTransform p M) := by
  have h0 : (divFactorialShift 1 (Graph.rankTwoBinomialTransform p M)).coeff 0 = 0 := by
    rw [show 1 = 0 + 1 from rfl, divFactorialShift_succ]
    exact coeff_antiderivative_zero _
  simpa only [binomialTransform, h0, map_zero, add_zero] using
    X_mul_divX_add (divFactorialShift 1 (Graph.rankTwoBinomialTransform p M))

/-- The coefficient formula holds also outside the degree of the input. -/
theorem coeff_binomialTransform (M : ℕ) (p : ℝ[X]) (k : ℕ) :
    (binomialTransform M p).coeff k =
      (∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (j.choose k : ℝ) * ((M - j).choose k : ℝ)) / (k + 1 : ℝ) := by
  rw [binomialTransform, coeff_divX,
    show 1 = 0 + 1 from rfl, divFactorialShift_succ, coeff_antiderivative_succ,
    divFactorialShift_zero_apply, coeff_divFactorial, Graph.coeff_rankTwoBinomialTransform]
  by_cases hk : k ≤ M
  · rw [ite_eq_left hk]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right hk, mul_zero, mul_zero]
    have hs : ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (j.choose k : ℝ) * ((M - j).choose k : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Nat.choose_eq_zero_of_lt (by lia : M - j < k), Nat.cast_zero, mul_zero]
    rw [hs, zero_div]

/-- The normalized binomial transform preserves PF, including the case `M = 0`. -/
theorem binomialTransform_isPF {M : ℕ} {p : ℝ[X]} (hp : IsPFPolynomial p)
    (h0 : p.coeff 0 = 1) (hdegree : p.natDegree ≤ M) :
    IsPFPolynomial (binomialTransform M p) := by
  apply isPFPolynomial_of_X_mul
  rw [X_mul_binomialTransform]
  exact (Graph.rankTwoBinomialTransform_isPF hp h0 hdegree).divFactorialShift 1

/-- A degree bound allows the coefficient sum to use a prescribed upper index. -/
theorem coeff_binomialTransform_of_natDegree_le {d : ℕ} (M : ℕ) (p : ℝ[X])
    (hd : p.natDegree ≤ d) (k : ℕ) :
    (binomialTransform M p).coeff k =
      (∑ j ∈ Finset.range (d + 1),
        p.coeff j * (j.choose k : ℝ) * ((M - j).choose k : ℝ)) / (k + 1 : ℝ) := by
  rw [coeff_binomialTransform]
  congr 1
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hd 1))
  intro j _ hj
  have hjd : p.natDegree < j := by
    have hjd : p.natDegree + 1 ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
    lia
  rw [coeff_eq_zero_of_natDegree_lt hjd, zero_mul, zero_mul]

end RealRooted.FibonacciLaurent
