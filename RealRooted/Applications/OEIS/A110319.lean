module

public import RealRooted.CombinatorialExamples.MatchingProduct
public import Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Recurrence.ReciprocalFactorial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Tactic

/-!
# A110319: the reflected slope-one Narayana diagonal

We prove the literal four-lag recurrence, its four seeds, and real-rootedness.
`row_splits_of_recurrence` lets a downstream recurrence definition use this result directly.
The nonzero roots are reciprocals of the negative roots of the diagonal, as corrected
in the referee report for the unpublished short proof of A110319.
The recurrence certificate reuses the uniform reciprocal-factorial identity of issue #2212.
-/

@[expose] public noncomputable section

open Polynomial RealRooted

namespace RealRooted.OEIS.A110319

/-- The native A110319 row: reflection at ambient degree `n` of the slope-one diagonal. -/
def row (n : ℕ) : ℝ[X] := (narayanaDiagonal 1 n).reflect n

private def closedCoeff (n k : ℕ) : ℝ :=
  if k ≤ n then
    ((k + 1).choose (n - k) : ℝ) * ((k + 1).choose (n - k + 1) : ℝ) / (k + 1)
  else 0

private theorem coeff_row_eq (n k : ℕ) : (row n).coeff k = closedCoeff n k := by
  rw [row, coeff_reflect, closedCoeff]
  by_cases hk : k ≤ n
  · rw [revAt_le hk, coeff_narayanaDiagonal, ite_eq_left hk]
    simp only [one_mul]
    rw [show n - (n - k) = k by lia,
      show n + 1 - (n - k) = k + 1 by lia]
    have hb : ((k : ℝ) + 1) * (k.choose (n - k) : ℝ) =
        ((k + 1).choose (n - k + 1) : ℝ) * ((n - k : ℕ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq k (n - k)
    have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
    have hn' : (n - k : ℕ) + (1 : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination ((k + 1).choose (n - k) : ℝ) * hb
  · rw [revAt_eq_self_of_lt (by lia), coeff_narayanaDiagonal, ite_eq_right hk]
    simp only [one_mul]
    rw [Nat.sub_eq_zero_of_le (by lia : n ≤ k),
      Nat.choose_eq_zero_of_lt (by lia : 0 < k)]
    simp

private def factorialCoeff (k : ℕ) (u v : ℤ) : ℚ :=
  k.factorial * (k + 1).factorial * reciprocalFactorial (u - 1) * reciprocalFactorial u *
    reciprocalFactorial (v - 1) * reciprocalFactorial v

private theorem closedCoeff_eq_factorialCoeff (n k : ℕ) :
    closedCoeff n k = (factorialCoeff k (n - k + 1) (2 * k - n + 1) : ℝ) := by
  rw [closedCoeff]
  split_ifs with hkn
  · have h1 := extendedChoose_eq_factorial_mul_reciprocalFactorial (k + 1) (n - k : ℕ)
    have h2 := extendedChoose_eq_factorial_mul_reciprocalFactorial (k + 1) (n - k + 1 : ℕ)
    simp only [extendedChoose, Nat.cast_nonneg, ite_true, Int.toNat_natCast] at h1 h2
    push_cast [hkn] at h1 h2
    have hq : ((k + 1).choose (n - k) * (k + 1).choose (n - k + 1) / (k + 1) : ℚ) =
        factorialCoeff k (n - k + 1) (2 * k - n + 1) := by
      rw [factorialCoeff, h1, h2, Nat.factorial_succ, add_sub_cancel_right]
      rw [show (k : ℤ) + 1 - (n - k) = 2 * k - n + 1 by ring,
        show (k : ℤ) + 1 - (n - k + 1) = 2 * k - n + 1 - 1 by ring]
      push_cast
      field_simp
    rw [← hq]
    push_cast
    ring
  · simp [factorialCoeff, reciprocalFactorial_of_neg (by lia : (n : ℤ) - k < 0)]

private theorem factorialCoeff_recurrence (n j : ℕ) :
    (n + 7 : ℚ) * factorialCoeff (j + 2) (n + 3 - j) (2 * j - n + 1) =
      (2 * n + 11) * factorialCoeff (j + 1) (n + 3 - j) (2 * j - n + 1 - 1) +
      (2 * n + 8) * factorialCoeff (j + 1) (n + 3 - j - 1) (2 * j - n + 1) -
      (n + 4) * factorialCoeff j (n + 3 - j) (2 * j - n + 1 - 2) +
      (2 * n + 5) * factorialCoeff j (n + 3 - j - 1) (2 * j - n + 1 - 1) -
      (n + 1) * factorialCoeff j (n + 3 - j - 2) (2 * j - n + 1) := by
  generalize hx : (n : ℤ) + 3 - j = x
  generalize hy : 2 * (j : ℤ) - n + 1 = y
  have hR (z : ℤ) (d : ℕ) := reciprocalFactorial_sub_nat z d
  have h1 (z : ℤ) : reciprocalFactorial (z - 1) = z * reciprocalFactorial z := by
    simpa using hR z 1
  have h2 (z : ℤ) : reciprocalFactorial (z - 2) = z * (z - 1) * reciprocalFactorial z := by
    simpa [descPochhammer_succ_right, mul_assoc] using hR z 2
  have h3 (z : ℤ) :
      reciprocalFactorial (z - 3) = z * (z - 1) * (z - 2) * reciprocalFactorial z := by
    simpa [descPochhammer_succ_right, mul_assoc] using hR z 3
  simp only [factorialCoeff, sub_sub]
  norm_num only [h1, h2, h3, Nat.factorial_succ]
  have hxq : (x : ℚ) = n + 3 - j := by rw [← hx]; push_cast; ring
  have hyq : (y : ℚ) = 2 * j - n + 1 := by rw [← hy]; push_cast; ring
  push_cast
  rw [hxq, hyq]
  ring

/-- The coefficient formula in the native orientation, including support boundaries. -/
theorem coeff_row (n k : ℕ) :
    (row n).coeff k = if k ≤ n then
      ((k + 1).choose (n - k) : ℝ) * ((k + 1).choose (n - k + 1) : ℝ) / (k + 1)
    else 0 := coeff_row_eq n k

/-- The four initial rows of the literal recurrence. -/
theorem row_initial :
    row 0 = 1 ∧ row 1 = X ∧ row 2 = X + X ^ 2 ∧ row 3 = 3 * X ^ 2 + X ^ 3 := by
  have h (n : ℕ) (hn : n ≤ 3) : row n =
      match n with
      | 0 => 1
      | 1 => X
      | 2 => X + X ^ 2
      | _ => 3 * X ^ 2 + X ^ 3 := by
    ext k
    rw [coeff_row]
    by_cases hk : k ≤ n
    · interval_cases n <;> interval_cases k <;>
        norm_num [coeff_add, coeff_mul, coeff_X, coeff_X_pow, Nat.choose]
    · rw [ite_eq_right hk]
      interval_cases n <;>
        simp only [coeff_add, coeff_ofNat_mul, coeff_X, coeff_X_pow, coeff_one] <;>
        split_ifs <;> simp_all; lia
  exact ⟨h 0 (by lia), h 1 (by lia), h 2 (by lia), h 3 (by lia)⟩

/-- The native four-lag recurrence after clearing its positive denominator. -/
theorem row_recurrence (n : ℕ) :
    C (n + 7 : ℝ) * row (n + 4) =
      C (2 * n + 11 : ℝ) * X * row (n + 3) +
      (C (2 * n + 8 : ℝ) * X - C (n + 4 : ℝ) * X ^ 2) * row (n + 2) +
      C (2 * n + 5 : ℝ) * X ^ 2 * row (n + 1) -
      C (n + 1 : ℝ) * X ^ 2 * row n := by
  ext k
  simp only [sub_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
  rcases k with _ | _ | j
  · simp [coeff_row_eq, closedCoeff,
      Nat.choose_eq_zero_of_lt (by lia : 1 < n + 4 + 1)]
  · simp [coeff_row_eq, closedCoeff,
      Nat.choose_eq_zero_of_lt (by lia : 1 < n + 3),
      Nat.choose_eq_zero_of_lt (by lia : 1 < n + 2),
      Nat.choose_eq_zero_of_lt (by lia : 2 < n + 3)]
  · simp only [coeff_X_mul, ite_eq_left (by lia : 2 ≤ j + 2),
      show j + 2 - 2 = j by lia, coeff_row_eq, closedCoeff_eq_factorialCoeff]
    have h := congrArg (fun q : ℚ => (q : ℝ)) (factorialCoeff_recurrence n j)
    push_cast at h ⊢
    ring_nf at h ⊢
    exact h

/-- Every literal A110319 row is real-rooted. -/
theorem row_splits (n : ℕ) : (row n).Splits := by
  apply (narayanaDiagonal_splits 1 n).reflect
  rw [natDegree_narayanaDiagonal]
  exact Nat.div_le_self _ _

/-- The factor at the origin and the reciprocal polynomial are explicit. -/
theorem row_eq_X_pow_mul_reverse (n : ℕ) :
    row n = X ^ (n - n / 2) * (narayanaDiagonal 1 n).reverse := by
  rw [row, reflect_eq_X_pow_mul_reverse _ (by
    rw [natDegree_narayanaDiagonal]
    exact Nat.div_le_self _ _), natDegree_narayanaDiagonal]

/-- The multiplicity at the origin is `⌈n / 2⌉`, including zero at row zero. -/
theorem rootMultiplicity_zero_row (n : ℕ) : (row n).rootMultiplicity 0 = n - n / 2 := by
  have hne : narayanaDiagonal 1 n ≠ 0 := by
    intro h
    have := coeff_zero_narayanaDiagonal 1 n
    rw [h, coeff_zero] at this
    norm_num at this
  rw [row_eq_X_pow_mul_reverse, rootMultiplicity_eq_natTrailingDegree',
    natTrailingDegree_mul (pow_ne_zero _ (X_ne_zero (R := ℝ))) (reverse_eq_zero.not.mpr hne),
    natTrailingDegree_X_pow, natTrailingDegree_reverse, add_zero]

/-- The complete root multiset consists of `⌈n / 2⌉` zeros and the reciprocals
of the negative diagonal roots, with multiplicity. -/
theorem roots_row (n : ℕ) :
    (row n).roots = Multiset.replicate (n - n / 2) 0 +
      (narayanaDiagonal 1 n).roots.map (fun x => x⁻¹) := by
  have hne : narayanaDiagonal 1 n ≠ 0 := by
    intro h
    have := coeff_zero_narayanaDiagonal 1 n
    rw [h, coeff_zero] at this
    norm_num at this
  rw [row_eq_X_pow_mul_reverse,
    roots_mul (mul_ne_zero (pow_ne_zero _ (X_ne_zero (R := ℝ))) (reverse_eq_zero.not.mpr hne)),
    roots_X_pow, Multiset.nsmul_singleton,
    roots_reverse_eq_map_inv (narayanaDiagonal_splits 1 n) (by simp)]

/-- A row family with the four seeds and cleared recurrence of A110319 equals `row`.
This accepts the literal downstream definition after clearing its denominator. -/
theorem eq_row_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = X) (h2 : P 2 = X + X ^ 2)
    (h3 : P 3 = 3 * X ^ 2 + X ^ 3)
    (hrec : ∀ n : ℕ, C (n + 7 : ℝ) * P (n + 4) =
      C (2 * n + 11 : ℝ) * X * P (n + 3) +
      (C (2 * n + 8 : ℝ) * X - C (n + 4 : ℝ) * X ^ 2) * P (n + 2) +
      C (2 * n + 5 : ℝ) * X ^ 2 * P (n + 1) -
      C (n + 1 : ℝ) * X ^ 2 * P n) (n : ℕ) : P n = row n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | n
    · exact h0.trans row_initial.1.symm
    · exact h1.trans row_initial.2.1.symm
    · exact h2.trans row_initial.2.2.1.symm
    · exact h3.trans row_initial.2.2.2.symm
    · apply mul_left_cancel₀ (C_ne_zero.mpr (by positivity : (n + 7 : ℝ) ≠ 0))
      rw [hrec, row_recurrence, ih n (by lia), ih (n + 1) (by lia),
        ih (n + 2) (by lia), ih (n + 3) (by lia)]

/-- Caller-facing splitting theorem for the literal four-lag A110319 recurrence. -/
theorem row_splits_of_recurrence (P : ℕ → ℝ[X])
    (h0 : P 0 = 1) (h1 : P 1 = X) (h2 : P 2 = X + X ^ 2)
    (h3 : P 3 = 3 * X ^ 2 + X ^ 3)
    (hrec : ∀ n : ℕ, C (n + 7 : ℝ) * P (n + 4) =
      C (2 * n + 11 : ℝ) * X * P (n + 3) +
      (C (2 * n + 8 : ℝ) * X - C (n + 4 : ℝ) * X ^ 2) * P (n + 2) +
      C (2 * n + 5 : ℝ) * X ^ 2 * P (n + 1) -
      C (n + 1 : ℝ) * X ^ 2 * P n) (n : ℕ) : (P n).Splits := by
  rw [eq_row_of_recurrence P h0 h1 h2 h3 hrec]
  exact row_splits n

end RealRooted.OEIS.A110319
