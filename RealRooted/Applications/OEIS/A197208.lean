module

public import RealRooted.PFPolynomial
import Mathlib.Tactic
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.Hadamard.Consequences
import RealRooted.Hadamard.Grace
import RealRooted.Hadamard.Product
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Recurrence.ReciprocalFactorial
import RealRooted.Recurrence.RowModel
import RealRooted.WagnerX.AffineFactors

/-!
# Products of three binomial coefficients on a hexagon (OEIS A197208)

Row `n` is `∑ k, (n + 1).choose k * (n + 2).choose (k + 2) * (n + 3).choose (k + 1) * X ^ k`.
Multiplied by `X ^ 2` it is the Hadamard product of `X ^ 2 * (1 + X) ^ (n + 1)`, `(1 + X) ^ (n + 2)`
and `X * (1 + X) ^ (n + 3)`, so it is a Pólya frequency polynomial.  The recurrence of A197208 is
checked with reciprocal factorials, which makes all shifts multiples of one common factor, also at
the ends of the support.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A197208

/-- The recurrence operator of A197208. -/
@[expose] def nextRow (n : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  C ((26 + 5 * (n : ℝ) - (n : ℝ) ^ 2) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * p
    + C ((28 + 8 * (n : ℝ)) / (6 + (n : ℝ))) * X * p
    + C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * X * p.derivative
    - C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * X ^ 2 * p.derivative
    + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * q
    + C ((16 + 4 * (n : ℝ)) / (6 + (n : ℝ))) * X * q
    + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * X ^ 2 * q

/-- The polynomial with coefficients
`(n + 1).choose k * (n + 2).choose (k + 2) * (n + 3).choose (k + 1)`. -/
def hexagonPolynomial (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 2),
    monomial k (((n + 1).choose k : ℝ) * (n + 2).choose (k + 2) * (n + 3).choose (k + 1))

/-- The coefficients of the hexagon polynomial. -/
theorem coeff_hexagonPolynomial (n k : ℕ) :
    (hexagonPolynomial n).coeff k =
      ((n + 1).choose k : ℝ) * (n + 2).choose (k + 2) * (n + 3).choose (k + 1) := by
  rw [hexagonPolynomial, Polynomial.coeff_sum_range_monomial
    (fun k => ((n + 1).choose k : ℝ) * (n + 2).choose (k + 2) * (n + 3).choose (k + 1))]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by lia : n + 1 < k), Nat.cast_zero, zero_mul, zero_mul]

/-- Every hexagon polynomial is a PF polynomial. -/
theorem hexagonPolynomial_isPFPolynomial (n : ℕ) : IsPFPolynomial (hexagonPolynomial n) := by
  have hpower (r : ℕ) : IsPFPolynomial ((1 + X : ℝ[X]) ^ r) := by
    simpa only [add_comm] using isPFPolynomial_X_add_one.pow r
  have h : X * (X * hexagonPolynomial n) =
      hadamardProduct (hadamardProduct (X * (X * (1 + X) ^ (n + 1))) ((1 + X) ^ (n + 2)))
        (X * (1 + X) ^ (n + 3)) := by
    ext k
    rw [coeff_hadamardProduct, coeff_hadamardProduct]
    rcases k with _ | _ | k
    · simp
    · simp [coeff_X_mul]
    · simp only [coeff_X_mul, coeff_one_add_X_pow, coeff_hexagonPolynomial]
  apply isPFPolynomial_of_X_mul
  apply isPFPolynomial_of_X_mul
  rw [h]
  exact ((hpower _).X_mul.X_mul.hadamardProduct (hpower _)).hadamardProduct (hpower _).X_mul

/-- Every hexagon polynomial has only real roots. -/
theorem hexagonPolynomial_splits (n : ℕ) : (hexagonPolynomial n).Splits :=
  (hexagonPolynomial_isPFPolynomial n).splits

/-- The coefficients, extended by zero to integer exponents. -/
private def coefficientValue (n : ℕ) (k : ℤ) : ℚ :=
  ((n + 1).factorial * (n + 2).factorial * (n + 3).factorial : ℚ) *
    (reciprocalFactorial k * reciprocalFactorial (k + 1) * reciprocalFactorial (k + 2)) *
    (reciprocalFactorial (n - k) * reciprocalFactorial (n + 1 - k) *
      reciprocalFactorial (n + 2 - k))

private lemma coeff_eq_coefficientValue (n k : ℕ) :
    (hexagonPolynomial n).coeff k = ((coefficientValue n k : ℚ) : ℝ) := by
  have h (m j : ℕ) : (m.choose j : ℚ) =
      m.factorial * reciprocalFactorial j * reciprocalFactorial ((m : ℤ) - j) := by
    rw [← extendedChoose_eq_factorial_mul_reciprocalFactorial]
    simp [extendedChoose]
  have hq : ((n + 1).choose k * (n + 2).choose (k + 2) * (n + 3).choose (k + 1) : ℚ) =
      coefficientValue n k := by
    rw [h, h, h, coefficientValue]
    push_cast
    rw [show ((n : ℤ) + 2 - (k + 2)) = n - k by ring,
      show ((n : ℤ) + 3 - (k + 1)) = n + 2 - k by ring]
    ring
  rw [coeff_hexagonPolynomial, ← hq]
  push_cast
  ring

private lemma reciprocalFactorial_eq (a : ℤ) :
    reciprocalFactorial a = ((a : ℚ) + 1) * reciprocalFactorial (a + 1) := by
  have h := reciprocalFactorial_sub_nat (a + 1) 1
  simpa using h

private lemma coefficientValue_recurrence (n : ℕ) (k : ℤ) :
    coefficientValue (n + 2) k =
      (26 + 5 * (n : ℚ) - (n : ℚ) ^ 2) / (12 + 8 * (n : ℚ) + (n : ℚ) ^ 2) *
          coefficientValue (n + 1) k
        + (28 + 8 * (n : ℚ)) / (6 + (n : ℚ)) * coefficientValue (n + 1) (k - 1)
        + (30 + 9 * (n : ℚ)) / (12 + 8 * (n : ℚ) + (n : ℚ) ^ 2) *
          (k * coefficientValue (n + 1) k)
        - (30 + 9 * (n : ℚ)) / (12 + 8 * (n : ℚ) + (n : ℚ) ^ 2) *
          ((k - 1) * coefficientValue (n + 1) (k - 1))
        + (8 + 2 * (n : ℚ)) / (6 + (n : ℚ)) * coefficientValue n k
        + (16 + 4 * (n : ℚ)) / (6 + (n : ℚ)) * coefficientValue n (k - 1)
        + (8 + 2 * (n : ℚ)) / (6 + (n : ℚ)) * coefficientValue n (k - 2) := by
  have hD : (12 + 8 * (n : ℚ) + (n : ℚ) ^ 2) ≠ 0 := by positivity
  have h6 : (6 + (n : ℚ)) ≠ 0 := by positivity
  have r1 : reciprocalFactorial (k + 1) = (k + 2) * reciprocalFactorial (k + 2) := by
    rw [reciprocalFactorial_eq (k + 1), show k + 1 + 1 = k + 2 by ring]
    push_cast
    ring
  have r0 : reciprocalFactorial k = (k + 1) * ((k + 2) * reciprocalFactorial (k + 2)) := by
    rw [reciprocalFactorial_eq k, r1]
  have rm1 : reciprocalFactorial (k - 1) =
      k * ((k + 1) * ((k + 2) * reciprocalFactorial (k + 2))) := by
    rw [reciprocalFactorial_eq (k - 1), show k - 1 + 1 = k by ring, r0]
    push_cast
    ring
  have rm2 : reciprocalFactorial (k - 2) =
      (k - 1) * (k * ((k + 1) * ((k + 2) * reciprocalFactorial (k + 2)))) := by
    rw [reciprocalFactorial_eq (k - 2), show k - 2 + 1 = k - 1 by ring, rm1]
    push_cast
    ring
  have s3 : reciprocalFactorial ((n : ℤ) + 3 - k) =
      (n + 4 - k) * reciprocalFactorial ((n : ℤ) + 4 - k) := by
    rw [reciprocalFactorial_eq, show (n : ℤ) + 3 - k + 1 = n + 4 - k by ring]
    push_cast
    ring
  have s2 : reciprocalFactorial ((n : ℤ) + 2 - k) =
      (n + 3 - k) * ((n + 4 - k) * reciprocalFactorial ((n : ℤ) + 4 - k)) := by
    rw [reciprocalFactorial_eq, show (n : ℤ) + 2 - k + 1 = n + 3 - k by ring, s3]
    push_cast
    ring
  have s1 : reciprocalFactorial ((n : ℤ) + 1 - k) =
      (n + 2 - k) * ((n + 3 - k) * ((n + 4 - k) * reciprocalFactorial ((n : ℤ) + 4 - k))) := by
    rw [reciprocalFactorial_eq, show (n : ℤ) + 1 - k + 1 = n + 2 - k by ring, s2]
    push_cast
    ring
  have s0 : reciprocalFactorial ((n : ℤ) - k) = (n + 1 - k) * ((n + 2 - k) *
      ((n + 3 - k) * ((n + 4 - k) * reciprocalFactorial ((n : ℤ) + 4 - k)))) := by
    rw [reciprocalFactorial_eq, show (n : ℤ) - k + 1 = n + 1 - k by ring, s1]
    push_cast
    ring
  simp only [coefficientValue, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  simp only [show k - 1 + 1 = k by ring, show k - 1 + 2 = k + 1 by ring,
    show k - 2 + 1 = k - 1 by ring, show k - 2 + 2 = k by ring,
    show (n : ℤ) + 2 + 1 - k = n + 3 - k by ring, show (n : ℤ) + 2 + 2 - k = n + 4 - k by ring,
    show (n : ℤ) + 1 + 1 - k = n + 2 - k by ring, show (n : ℤ) + 1 + 2 - k = n + 3 - k by ring,
    show (n : ℤ) + 1 - (k - 1) = n + 2 - k by ring,
    show (n : ℤ) + 1 + 1 - (k - 1) = n + 3 - k by ring,
    show (n : ℤ) + 1 + 2 - (k - 1) = n + 4 - k by ring,
    show (n : ℤ) - (k - 1) = n + 1 - k by ring, show (n : ℤ) + 2 - (k - 1) = n + 3 - k by ring,
    show (n : ℤ) - (k - 2) = n + 2 - k by ring, show (n : ℤ) + 1 - (k - 2) = n + 3 - k by ring,
    show (n : ℤ) + 2 - (k - 2) = n + 4 - k by ring]
  rw [rm2, rm1, r0, r1, s0, s1, s2, s3]
  field_simp
  ring

private lemma coefficientValue_neg_one (n : ℕ) : coefficientValue n (-1) = 0 := by
  simp [coefficientValue]

private lemma coefficientValue_neg_two (n : ℕ) : coefficientValue n (-2) = 0 := by
  simp [coefficientValue]

private lemma coeff_X_mul_hexagonPolynomial (n k : ℕ) :
    (X * hexagonPolynomial n).coeff k = ((coefficientValue n (k - 1) : ℚ) : ℝ) := by
  rcases k with _ | k
  · simp [coefficientValue_neg_one]
  · rw [coeff_X_mul, coeff_eq_coefficientValue]
    push_cast
    rw [add_sub_cancel_right]

private lemma coeff_X_mul_X_mul_hexagonPolynomial (n k : ℕ) :
    (X * (X * hexagonPolynomial n)).coeff k = ((coefficientValue n (k - 2) : ℚ) : ℝ) := by
  rcases k with _ | k
  · simp [coefficientValue_neg_two]
  · rw [coeff_X_mul, coeff_X_mul_hexagonPolynomial]
    push_cast
    rw [show ((k : ℤ) + 1 - 2) = k - 1 by ring]

private lemma coeff_X_mul_X_mul_derivative (n k : ℕ) :
    (X * (X * (hexagonPolynomial n).derivative)).coeff k =
      ((k : ℝ) - 1) * ((coefficientValue n (k - 1) : ℚ) : ℝ) := by
  rcases k with _ | k
  · simp [coefficientValue_neg_one]
  · rw [coeff_X_mul, Polynomial.coeff_X_mul_derivative, coeff_eq_coefficientValue]
    push_cast
    rw [add_sub_cancel_right, add_sub_cancel_right]

private lemma hexagonPolynomial_step (n : ℕ) :
    hexagonPolynomial (n + 2) = nextRow n (hexagonPolynomial (n + 1)) (hexagonPolynomial n) := by
  have h (p q : ℝ[X]) : nextRow n p q =
      C ((26 + 5 * (n : ℝ) - (n : ℝ) ^ 2) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * p
        + C ((28 + 8 * (n : ℝ)) / (6 + (n : ℝ))) * (X * p)
        + C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * (X * p.derivative)
        - C ((30 + 9 * (n : ℝ)) / (12 + 8 * (n : ℝ) + (n : ℝ) ^ 2)) * (X * (X * p.derivative))
        + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * q
        + C ((16 + 4 * (n : ℝ)) / (6 + (n : ℝ))) * (X * q)
        + C ((8 + 2 * (n : ℝ)) / (6 + (n : ℝ))) * (X * (X * q)) := by
    rw [nextRow]
    ring
  ext k
  rw [h]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_X_mul_derivative,
    Polynomial.coeff_X_mul_derivative, coeff_X_mul_X_mul_hexagonPolynomial,
    coeff_X_mul_hexagonPolynomial, coeff_eq_coefficientValue]
  rw [coefficientValue_recurrence]
  push_cast
  ring

/-- A sequence with the initial rows and recurrence of A197208 has split rows. -/
@[rr_row_model]
theorem splits_of_recurrence {P : ℕ → ℝ[X]} (hzero : P 0 = 3) (hone : P 1 = 12 + 12 * X)
    (hrec : ∀ n : ℕ, P (n + 2) = nextRow n (P (n + 1)) (P n)) (n : ℕ) : (P n).Splits := by
  have h0 : hexagonPolynomial 0 = 3 := by
    simp only [hexagonPolynomial, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    rfl
  have h1 : hexagonPolynomial 1 = 12 + 12 * X := by
    simp only [hexagonPolynomial, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, ← C_mul_X_eq_monomial]
    simp only [map_ofNat]
  have hmodel : P n = hexagonPolynomial n := by
    induction n using Nat.twoStepInduction with
    | zero => rw [hzero, h0]
    | one => rw [hone, h1]
    | more n ih0 ih1 => rw [hrec, ih0, ih1, hexagonPolynomial_step]
  rw [hmodel]
  exact hexagonPolynomial_splits n

end RealRooted.Applications.OEIS.A197208
