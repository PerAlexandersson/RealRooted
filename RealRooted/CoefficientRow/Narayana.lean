module

public import RealRooted.CoefficientRow.Basic
public import RealRooted.NarayanaTransformation.Endpoints

/-!
# Binomial and Narayana coefficient rows

Normal forms of binomial coefficients used to match a coefficient formula with the generalized
Narayana polynomials `narayanaPolynomial m n` (coefficients `narayanaTransformCoeff m n k`) and
the binomial rows `(X + 1) ^ n`.

Ported from `sqrt-of-2/real-rooted-oeis-proofs`, files
`ProofsOeis/Tactic/SplitsCoefficients.lean` and `SplitsPolar.lean`.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- A binomial coefficient with a fixed offset as a rising factorial. -/
theorem cast_choose_add_left_eq_ascPochhammer (m k : ℕ) :
    (Nat.choose (m + k) k : ℝ) =
      (ascPochhammer ℝ m).eval ((k : ℝ) + 1) / (Nat.factorial m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [Nat.add_comm (m + 1) k, Nat.choose_symm_add, Nat.cast_choose_eq_ascPochhammer_div]
      have h : k + (m + 1) - (m + 1 - 1) = k + 1 := by lia
      rw [h]
      simp only [Nat.cast_add, Nat.cast_one]

/-- The descending weight `N - k` lowers the top of a binomial coefficient. -/
theorem cast_sub_mul_cast_choose (N k : ℕ) :
    ((N - k : ℕ) : ℝ) * Nat.choose N k = (N : ℝ) * Nat.choose (N - 1) k := by
  have h : (N - k) * Nat.choose N k = N * Nat.choose (N - 1) k := by
    cases N with
    | zero => simp
    | succ n =>
        simpa [Nat.succ_eq_add_one, Nat.mul_comm] using (Nat.choose_mul_succ_eq n k).symm
  exact_mod_cast h

/-- The binomial coefficient at the next index, with a descending weight. -/
theorem cast_choose_succ_right_eq_div (n k : ℕ) :
    (Nat.choose n (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * Nat.choose n k / ((k : ℝ) + 1) := by
  apply (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).2
  simpa only [mul_comm] using Nat.cast_choose_succ_right_eq (R := ℝ) n k

/-- The coefficients of the generalized Narayana polynomials at every index. -/
theorem coeff_narayanaPolynomial (m n k : ℕ) :
    (narayanaPolynomial m n).coeff k = narayanaTransformCoeff m n k := by
  by_cases hk : k ≤ n
  · exact coeff_narayanaPolynomial_of_le hk
  · rw [coeff_narayanaPolynomial_of_lt (by lia),
      narayanaTransformCoeff_eq_zero_of_lt (by lia)]

/-- The coefficients of `(X + 1) ^ n` are the binomial coefficients. -/
theorem coeff_X_add_one_pow_real (n k : ℕ) :
    ((X + 1 : ℝ[X]) ^ n).coeff k = (Nat.choose n k : ℝ) :=
  Polynomial.coeff_X_add_one_pow ℝ n k

end RealRooted
