module

public import RealRooted.GeneralizedEulerian
import RealRooted.EulerOperator.OrbitPerturbationCayley
import RealRooted.Recurrence.Uniqueness

/-!
# A recurrence for combinations of Eulerian and binomial rows

For real `s` and `c` let `R n = c * generalizedEulerian s n + (1 - c) * (1 + X) ^ n`.  With the
Eulerian step `E_n p = (1 + (s n + 1) X) p + s X (1 - X) p'`, the binomial summand leaves the
defect `R (n + 2) - E_{n+1} (R (n + 1)) = -2 (1 - c) s (n + 1) X (1 + X) ^ n`.  Eliminating it
gives

`R (n + 3) = E_{n+2} (R (n + 2)) + (n + 2) / (n + 1) * (1 + X) * (R (n + 2) - E_{n+1} (R (n + 1)))`,

a recurrence of order three that does not mention `c`.  Together with its first three rows it
determines the family, so its rows split for `1 ≤ s` and `1 / 2 ≤ c`
(`splits_of_eulerianBinomial_recurrence`).

Ported from `RowEulerPerturbation` in `real-rooted-oeis-proofs`
(https://github.com/sqrt-of-2/real-rooted-oeis-proofs).
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The step `p ↦ (1 + (s n + 1) X) p + s X (1 - X) p'` of the generalized Eulerian recurrence. -/
def generalizedEulerianStep (s : ℝ) (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (1 + C (s * n + 1) * X) * p + C s * X * (1 - X) * p.derivative

/-- The combination `c * generalizedEulerian s n + (1 - c) * (1 + X) ^ n`. -/
def eulerianBinomial (s c : ℝ) (n : ℕ) : ℝ[X] :=
  C c * generalizedEulerian s n + C (1 - c) * (1 + X) ^ n

/-- The defect of the Eulerian recurrence on a combination of Eulerian and binomial rows. -/
theorem eulerianBinomial_sub_step (s c : ℝ) (n : ℕ) :
    eulerianBinomial s c (n + 2) -
        generalizedEulerianStep s (n + 1) (eulerianBinomial s c (n + 1)) =
      -C (2 * (1 - c) * s * (n + 1)) * X * (1 + X) ^ n := by
  simp only [eulerianBinomial, generalizedEulerianStep, generalizedEulerian_succ,
    derivative_add, derivative_C_mul, derivative_pow, derivative_one, derivative_X, zero_add,
    mul_one, Nat.add_sub_cancel]
  simp only [pow_succ]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  push_cast
  ring

/-- Eliminating the defect gives a recurrence of order three that does not mention `c`. -/
theorem eulerianBinomial_add_three (s c : ℝ) (n : ℕ) :
    eulerianBinomial s c (n + 3) =
      generalizedEulerianStep s (n + 2) (eulerianBinomial s c (n + 2)) +
        C (((n : ℝ) + 2) / (n + 1)) * (1 + X) *
          (eulerianBinomial s c (n + 2) -
            generalizedEulerianStep s (n + 1) (eulerianBinomial s c (n + 1))) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eulerianBinomial_sub_step, ← sub_eq_iff_eq_add', eulerianBinomial_sub_step s c (n + 1)]
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_neg, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  push_cast
  field_simp
  ring

/-- Rows with the seeds and the third-order recurrence of a combination of Eulerian and binomial
rows split when `1 ≤ s` and `1 / 2 ≤ c`. -/
theorem splits_of_eulerianBinomial_recurrence {P : ℕ → ℝ[X]} {s c : ℝ}
    (hs : 1 ≤ s) (hc : 1 / 2 ≤ c) (hzero : P 0 = 1) (hone : P 1 = 1 + X)
    (htwo : P 2 = 1 + C (2 + 2 * c * s) * X + X ^ 2)
    (hrec : ∀ n, P (n + 3) =
      generalizedEulerianStep s (n + 2) (P (n + 2)) +
        C (((n : ℝ) + 2) / (n + 1)) * (1 + X) *
          (P (n + 2) - generalizedEulerianStep s (n + 1) (P (n + 1))))
    (n : ℕ) : (P n).Splits := by
  have heq := sequence_eq_of_same_lag_three_recurrence (Q := eulerianBinomial s c)
    (fun n p q _ ↦ generalizedEulerianStep s (n + 2) p +
      C (((n : ℝ) + 2) / (n + 1)) * (1 + X) * (p - generalizedEulerianStep s (n + 1) q))
    (by rw [hzero]; simp [eulerianBinomial, generalizedEulerian])
    (by rw [hone]; simp [eulerianBinomial, generalizedEulerian]; ring)
    (by
      rw [htwo]
      apply Polynomial.funext
      intro x
      simp [eulerianBinomial, generalizedEulerian]
      ring)
    hrec (eulerianBinomial_add_three s c)
  rw [heq n]
  exact (strictInterl_C_mul_generalizedEulerian_add hs hc n).1.2

end RealRooted
