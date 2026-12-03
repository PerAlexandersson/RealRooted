module

public import RealRooted.PFPolynomial
public import RealRooted.MultiplierSequence
public import RealRooted.MultiplierSequence.Cubic
public import RealRooted.CombinatorialExamples.PathPowerClique
import Mathlib.Tactic

/-!
# The peakless Motzkin triangle A089732

The row at `n = m + 1` is the cubic multiplier at `w = 1` applied to the
unscaled path polynomial. We define the rows by the binomial formula in the
A273717 short-proof report and identify that model structurally. The exceptional
row zero is one.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted.Applications.OEIS

/-- The peakless Motzkin row, with the separate row-zero convention. -/
def A089732 : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => ∑ k ∈ Finset.range (m / 2 + 1), C
      (((m + 1 - k).choose k : ℝ) * ((m + 1 - k).choose (k + 1) : ℝ) /
        (m + 1 - k : ℕ)) * X ^ k

private lemma pathPowerCliquePolynomial_two_natDegree_le (m : ℕ) :
    (pathPowerCliquePolynomial 2 m).natDegree ≤ m / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  simp only [coeff_pathPowerCliquePolynomial, Nat.reduceSub, one_mul]
  rw [Nat.choose_eq_zero_of_lt (by lia : m - k < k), Nat.cast_zero]

private lemma peaklessMotzkin_coeff (m k : ℕ) (hk : k ≤ m / 2) :
    ((m + 1 - k).choose k : ℝ) * ((m + 1 - k).choose (k + 1) : ℝ) /
        (m + 1 - k : ℕ) =
      cubicMultiplier m 1 k * ((m - k).choose k : ℝ) := by
  rw [cubicMultiplier_one m k (by lia), show m + 1 - k = m - k + 1 by lia]
  have h := Nat.add_one_mul_choose_eq (m - k) k
  have hc : ((m - k : ℕ) : ℝ) * ((m - k).choose k : ℝ) +
      ((m - k).choose k : ℝ) =
      ((m - k + 1).choose (k + 1) : ℝ) * (k + 1) := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at hc
    nlinarith [hc]
  have hn : ((m - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -((m - k + 1).choose k : ℝ) * hc

/-- Each positive-index Motzkin row is the unscaled path polynomial's cubic transform. -/
theorem A089732_add_one_eq_diagonalOperator (m : ℕ) :
    A089732 (m + 1) =
      diagonalOperator (cubicMultiplier m 1) (pathPowerCliquePolynomial 2 m) := by
  ext k
  simp only [A089732, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, coeff_diagonalOperator, coeff_pathPowerCliquePolynomial,
    Nat.reduceSub, one_mul]
  by_cases hk : k ≤ m / 2
  · rw [ite_eq_left (by lia)]
    exact peaklessMotzkin_coeff m k hk
  · rw [ite_eq_right (by lia), Nat.choose_eq_zero_of_lt (by lia : m - k < k)]
    simp

/-- Every peakless Motzkin row is PF, including row zero. -/
theorem A089732_isPFPolynomial (n : ℕ) : IsPFPolynomial (A089732 n) := by
  cases n with
  | zero => exact IsPFPolynomial.one
  | succ m =>
      rw [A089732_add_one_eq_diagonalOperator]
      exact (isPFPolynomial_pathPowerCliquePolynomial 2 m).diagonalOperator_cubicMultiplier m
        (pathPowerCliquePolynomial_two_natDegree_le m) zero_le_one

/-- Every peakless Motzkin row splits over the reals. -/
theorem A089732_splits (n : ℕ) : (A089732 n).Splits :=
  (A089732_isPFPolynomial n).splits

end RealRooted.Applications.OEIS
