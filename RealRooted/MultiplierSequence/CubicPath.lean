module

public import RealRooted.MultiplierSequence.Cubic
public import RealRooted.CombinatorialExamples.PathPowerClique
public import RealRooted.Recurrence.ReciprocalFactorial
import RealRooted.Mathlib.Algebra.Polynomial.Splits
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import RealRooted.Recurrence.Telescoping
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Cubic multipliers applied to path polynomials

For a real parameter `w` let `R_n^w` be the cubic finite multiplier sequence
`cubicMultiplier n w` applied to the path polynomial `pathPowerCliquePolynomial 2 n`.
Its coefficients are

```text
[x^k] R_n^w = C(n-k, k) * sum_j C(k, j) C(n-2k, j) w^j / (j+1),
```

and the rows are PF, hence real-rooted, for `w ≥ 0`, as is every scalar multiple of an affine
substitution.  Writing the coefficient as a finite sum of reciprocal-factorial terms, a
forward-difference certificate (Zeilberger's method) gives a coefficient recurrence for every
rational `w`, including `w = 0`, which assembles into a mixed derivative recurrence of the rows
(`CubicPath.row_recurrence`).  The case `w = 1` is OEIS A089732 shifted by one, and A273717
is the case `w = 1/2` after the rescaling of `CubicPath.image_splits`.

## Main results

* `CubicPath.row_isPFPolynomial`, `CubicPath.row_splits`, `CubicPath.image_splits`.
* `CubicPath.coeff_row`: the complete coefficient formula.
* `CubicPathFactorial.finite_recurrence`, `CubicPathFactorial.coefficient_recurrence`: the
  telescoped coefficient recurrence.
* `CubicPath.row_recurrence`: the three-term mixed derivative recurrence of the rows.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowCubicPathRecurrence.lean`, together
with the helper files `RowCubicPath.lean` and `RowCubicPathFactorial.lean`).
-/

@[expose] public section

noncomputable section
open Polynomial

namespace RealRooted.CubicPath

/-- Cubic finite multipliers applied to the path polynomial at each rank. -/
def row (w : ℝ) (n : ℕ) : ℝ[X] :=
  diagonalOperator (cubicMultiplier n w) (pathPowerCliquePolynomial 2 n)

/-- The path polynomial at rank `n` has degree at most `n / 2`. -/
theorem path_degree_bound (n : ℕ) :
    (pathPowerCliquePolynomial 2 n).natDegree ≤ n / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_pathPowerCliquePolynomial]
  norm_num only [Nat.reduceSub, one_mul]
  rw [Nat.choose_eq_zero_of_lt (by lia : n - k < k)]
  norm_num

/-- For `w ≥ 0` every cubic path row is PF. -/
theorem row_isPFPolynomial (w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    IsPFPolynomial (row w n) :=
  (isPFPolynomial_pathPowerCliquePolynomial 2 n).diagonalOperator_cubicMultiplier n
    (path_degree_bound n) hw

/-- For `w ≥ 0` every cubic path row is real-rooted. -/
theorem row_splits (w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    (row w n).Splits :=
  (row_isPFPolynomial w hw n).splits

/-- Arbitrary row scaling and affine variable changes retain splitting. -/
theorem image_splits (w scalar geometric : ℝ) (q : ℝ[X])
    (hw : 0 ≤ w) (hq : q.natDegree ≤ 1) (n : ℕ) :
    (C (scalar * geometric ^ n) * (row w n).comp q).Splits :=
  ((row_splits w hw n).comp_of_natDegree_le_one hq).C_mul _

/-- The entire coefficient formula, including the upper support boundary. -/
theorem coeff_row (w : ℝ) (n k : ℕ) :
    (row w n).coeff k = ((n - k).choose k : ℝ) *
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((n - 2 * k).choose j : ℝ) * w ^ j / (j + 1) := by
  simp only [row, coeff_diagonalOperator, coeff_pathPowerCliquePolynomial,
    Nat.reduceSub, one_mul, cubicMultiplier]
  ring

/-- Every cubic path row has degree at most `n / 2`. -/
theorem degree_bound (w : ℝ) (n : ℕ) : (row w n).natDegree ≤ n / 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_row, Nat.choose_eq_zero_of_lt (by lia : n - k < k)]
  simp

end RealRooted.CubicPath

namespace RealRooted.CubicPathFactorial

/-- Integer factorial with zero outside its natural support. -/
def factorial (z : ℤ) : ℚ :=
  if 0 ≤ z then (z.toNat.factorial : ℚ) else 0

/-- The factorial summand of a cubic-multiplier path row. -/
def term (w : ℚ) (m k : ℤ) (j : ℕ) : ℚ :=
  factorial (m - k) * w ^ j * reciprocalFactorial (j : ℤ) *
    reciprocalFactorial ((j : ℤ) + 1) * reciprocalFactorial (k - j) *
    reciprocalFactorial (m - 2 * k - j)

/-- The forward-difference certificate retains both support endpoints. -/
def certificate (w : ℚ) (m k : ℤ) (j : ℕ) : ℚ :=
  -6 * ((m : ℚ) + 1 - k) * factorial (m - k) * w ^ j *
    reciprocalFactorial ((j : ℤ) - 1) * reciprocalFactorial (j : ℤ) *
    reciprocalFactorial (k - j) * reciprocalFactorial (m - 2 * k - j + 2)

private theorem factorial_shift (z : ℤ) (hz : 0 ≤ z) :
    factorial (z + 1) = ((z : ℚ) + 1) * factorial z := by
  have h1 : (z + 1).toNat = z.toNat + 1 := by lia
  have hc : (z.toNat : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hz
  rw [factorial, factorial, ite_eq_left hz, ite_eq_left (by lia : 0 ≤ z + 1), h1,
    Nat.factorial_succ]
  push_cast
  rw [hc]

private theorem rf_of_eq_sub_one {a b : ℤ} (h : a = b - 1) :
    reciprocalFactorial a = (b : ℚ) * reciprocalFactorial b := by
  subst h
  simpa using reciprocalFactorial_sub_nat b 1

private theorem rf_of_eq_sub_two {a b : ℤ} (h : a = b - 2) :
    reciprocalFactorial a = (b : ℚ) * ((b : ℚ) - 1) * reciprocalFactorial b := by
  subst h
  simpa [descPochhammer_succ_right, mul_assoc] using reciprocalFactorial_sub_nat b 2

private theorem rf_natCast (j : ℕ) :
    reciprocalFactorial (j : ℤ) = ((j : ℤ) + 1 : ℤ) * reciprocalFactorial ((j : ℤ) + 1) :=
  rf_of_eq_sub_one (by ring)

private def atom (w : ℚ) (m k : ℤ) (j : ℕ) : ℚ :=
  factorial (m - k) * w ^ j * reciprocalFactorial ((j : ℤ) + 1) ^ 2 *
    reciprocalFactorial (k - j) * reciprocalFactorial (m - 2 * k - j + 2)

private theorem expand_zero (w : ℚ) (m k : ℤ) (j : ℕ) :
    term w m k j =
      ((j : ℚ) + 1) * ((m : ℚ) + 1 - 2 * k - j) *
        ((m : ℚ) + 2 - 2 * k - j) * atom w m k j := by
  unfold term atom
  rw [rf_natCast j,
    rf_of_eq_sub_two (a := m - 2 * k - j) (b := m - 2 * k - j + 2) (by ring)]
  push_cast
  ring

private theorem expand_one (w : ℚ) (m k : ℤ) (j : ℕ) (hkm : k ≤ m) :
    term w (m + 1) k j =
      ((m : ℚ) + 1 - k) * ((j : ℚ) + 1) *
        ((m : ℚ) + 2 - 2 * k - j) * atom w m k j := by
  unfold term atom
  rw [show m + 1 - k = m - k + 1 by ring,
    factorial_shift (m - k) (by lia), rf_natCast j,
    rf_of_eq_sub_one (a := m + 1 - 2 * k - j) (b := m - 2 * k - j + 2) (by ring)]
  push_cast
  ring

private theorem expand_two (w : ℚ) (m k : ℤ) (j : ℕ) (hkm : k ≤ m) :
    term w (m + 2) k j =
      ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 - k) *
        ((j : ℚ) + 1) * atom w m k j := by
  unfold term atom
  rw [show m + 2 - k = m - k + 1 + 1 by ring,
    factorial_shift (m - k + 1) (by lia), factorial_shift (m - k) (by lia), rf_natCast j,
    show m + 2 - 2 * k - j = m - 2 * k - j + 2 by ring]
  push_cast
  ring

private theorem expand_previous (w : ℚ) (m k : ℤ) (j : ℕ) (hkm : k ≤ m) :
    term w m (k - 1) j =
      ((m : ℚ) + 1 - k) * ((j : ℚ) + 1) *
        ((k : ℚ) - j) * atom w m k j := by
  unfold term atom
  rw [show m - (k - 1) = m - k + 1 by ring,
    factorial_shift (m - k) (by lia), rf_natCast j,
    rf_of_eq_sub_one (a := k - 1 - j) (b := k - j) (by ring),
    show m - 2 * (k - 1) - j = m - 2 * k - j + 2 by ring]
  push_cast
  ring

private theorem expand_certificate (w : ℚ) (m k : ℤ) (j : ℕ) :
    certificate w m k j = -6 * ((m : ℚ) + 1 - k) * (j : ℚ) *
      ((j : ℚ) + 1) ^ 2 * atom w m k j := by
  unfold certificate atom
  rw [rf_of_eq_sub_two (a := (j : ℤ) - 1) (b := (j : ℤ) + 1) (by ring), rf_natCast j]
  push_cast
  ring

private theorem expand_certificate_succ (w : ℚ) (m k : ℤ) (j : ℕ) :
    certificate w m k (j + 1) = -6 * w * ((m : ℚ) + 1 - k) *
      ((j : ℚ) + 1) * ((k : ℚ) - j) *
        ((m : ℚ) + 2 - 2 * k - j) * atom w m k j := by
  unfold certificate atom
  rw [pow_succ]
  push_cast
  rw [show (j : ℤ) + 1 - 1 = j by ring, rf_natCast j,
    rf_of_eq_sub_one (a := k - (j + 1)) (b := k - j) (by ring),
    rf_of_eq_sub_one (a := m - 2 * k - (j + 1) + 2) (b := m - 2 * k - j + 2) (by ring)]
  push_cast
  ring

/-- The complete telescoping identity holds for every multiplier parameter,
including zero, without cancelling any factorial or power. -/
theorem step (w : ℚ) (m k : ℤ) (j : ℕ) (hkm : k ≤ m) :
    ((m : ℚ) + 5) * term w (m + 2) k j -
      ((7 - 6 * w) * m + (18 * w - 16) * k + 11 - 6 * w) *
        term w (m + 1) k j -
      6 * (w - 1) * ((m : ℚ) + 1 - k) * term w m k j -
      (5 * (m : ℚ) - 8 * k + 13) * term w m (k - 1) j =
    certificate w m k (j + 1) - certificate w m k j := by
  rw [expand_two w m k j hkm, expand_one w m k j hkm,
    expand_previous w m k j hkm, expand_zero, expand_certificate_succ,
    expand_certificate]
  ring

/-- The certificate vanishes at the lower end of the summation. -/
theorem certificate_zero (w : ℚ) (m k : ℤ) : certificate w m k 0 = 0 := by
  simp [certificate]

/-- The certificate vanishes beyond the support of `k - j`. -/
theorem certificate_end (w : ℚ) (m k : ℤ) (N : ℕ) (h : k < N) :
    certificate w m k N = 0 := by
  simp [certificate, reciprocalFactorial_of_neg (by lia : k - N < 0)]

/-- Summing the checked forward difference proves a whole coefficient relation. -/
theorem finite_recurrence (w : ℚ) (m k : ℤ) (N : ℕ)
    (hkm : k ≤ m) (hkN : k < N) :
    ((m : ℚ) + 5) * (∑ j ∈ Finset.range N, term w (m + 2) k j) =
      ((7 - 6 * w) * m + (18 * w - 16) * k + 11 - 6 * w) *
        (∑ j ∈ Finset.range N, term w (m + 1) k j) +
      6 * (w - 1) * ((m : ℚ) + 1 - k) *
        (∑ j ∈ Finset.range N, term w m k j) +
      (5 * (m : ℚ) - 8 * k + 13) *
        (∑ j ∈ Finset.range N, term w m (k - 1) j) := by
  have h := sum_range_eq_zero_of_certificate
    (fun j => ((m : ℚ) + 5) * term w (m + 2) k j -
      ((7 - 6 * w) * m + (18 * w - 16) * k + 11 - 6 * w) *
        term w (m + 1) k j -
      6 * (w - 1) * ((m : ℚ) + 1 - k) * term w m k j -
      (5 * (m : ℚ) - 8 * k + 13) * term w m (k - 1) j)
    (certificate w m k) N (fun j _ => step w m k j hkm)
    (certificate_zero w m k) (certificate_end w m k N hkN)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linear_combination h

/-- The complete finite factorial coefficient sum. -/
def coefficient (w : ℚ) (m : ℕ) (k : ℤ) : ℚ :=
  ∑ j ∈ Finset.range (m + 2), term w m k j

/-- The summand vanishes for `k < j` and for `m < k`. -/
theorem term_zero_of_large_summation (w : ℚ) (m k : ℤ) (j : ℕ)
    (h : k < j ∨ m < k) : term w m k j = 0 := by
  rcases h with h | h
  · simp [term, reciprocalFactorial_of_neg (by lia : k - j < 0)]
  · rw [term, factorial, ite_eq_right (by lia : ¬ 0 ≤ m - k)]
    ring

/-- The summand vanishes above the matching support `m < 2 k`. -/
theorem term_zero_above_support (w : ℚ) (m k : ℤ) (j : ℕ)
    (h : m < 2 * k) : term w m k j = 0 := by
  simp [term, reciprocalFactorial_of_neg (by lia : m - 2 * k - j < 0)]

/-- The coefficient vanishes above the matching support `m < 2 k`. -/
theorem coefficient_zero_above_support (w : ℚ) (m : ℕ) (k : ℤ)
    (h : (m : ℤ) < 2 * k) : coefficient w m k = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact term_zero_above_support w m k j h

/-- The coefficient sum may be taken over any range containing `m + 2` terms. -/
theorem coefficient_eq_sum_range (w : ℚ) (m : ℕ) (k : ℤ)
    (N : ℕ) (hN : m + 2 ≤ N) :
    coefficient w m k = ∑ j ∈ Finset.range N, term w m k j := by
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j _ hj
  have hjm : m + 2 ≤ j := by simpa using hj
  apply term_zero_of_large_summation
  lia

private theorem factorial_nat (n : ℕ) : factorial n = (n.factorial : ℚ) := by
  simp [factorial]

/-- The factorial summand is the path coefficient times one cubic weight. -/
theorem term_eq_binomial (w : ℚ) (m k j : ℕ) (hk : 2 * k ≤ m) (hj : j ≤ k) :
    term w m k j = ((m - k).choose k : ℚ) *
      ((k.choose j : ℚ) * ((m - 2 * k).choose j : ℚ) * w ^ j / (j + 1)) := by
  by_cases hjm : j ≤ m - 2 * k
  · have hmk : (m : ℤ) - k = (m - k : ℕ) := by lia
    have hkj : (k : ℤ) - j = (k - j : ℕ) := by lia
    have hmj : (m : ℤ) - 2 * k - j = (m - 2 * k - j : ℕ) := by lia
    have hj1 : (j : ℤ) + 1 = (j + 1 : ℕ) := by lia
    rw [term, hmk, hkj, hmj, hj1, factorial_nat,
      reciprocalFactorial_natCast, reciprocalFactorial_natCast,
      reciprocalFactorial_natCast, reciprocalFactorial_natCast,
      Nat.cast_choose ℚ (by lia : k ≤ m - k),
      Nat.cast_choose ℚ hj, Nat.cast_choose ℚ hjm,
      show m - k - k = m - 2 * k by lia,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by lia : m - 2 * k < j)]
    simp [term, reciprocalFactorial_of_neg
      (by lia : (m : ℤ) - 2 * k - j < 0)]

/-- On its support the coefficient is the path coefficient times the cubic multiplier. -/
theorem coefficient_eq_binomial (w : ℚ) (m k : ℕ) (hk : 2 * k ≤ m) :
    coefficient w m k = ((m - k).choose k : ℚ) *
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℚ) * ((m - 2 * k).choose j : ℚ) * w ^ j / (j + 1) := by
  rw [coefficient, Finset.mul_sum]
  symm
  calc
    _ = ∑ j ∈ Finset.range (k + 1), term w m k j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (term_eq_binomial w m k j hk
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by lia : k + 1 ≤ m + 2))
      intro j _ hj
      apply term_zero_of_large_summation
      left
      have : k + 1 ≤ j := by simpa using hj
      lia

/-- The factorial expression agrees with every coefficient, not only its support. -/
theorem coeff_row (w : ℚ) (m k : ℕ) :
    (CubicPath.row (w : ℝ) m).coeff k = (coefficient w m k : ℝ) := by
  by_cases hk : 2 * k ≤ m
  · rw [CubicPath.coeff_row, coefficient_eq_binomial w m k hk]
    push_cast
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt
      ((CubicPath.degree_bound (w : ℝ) m).trans_lt (by lia)),
      coefficient_zero_above_support w m k (by lia)]
    norm_num

/-- The coefficient recurrence, for every rational parameter and every `k ≤ m`. -/
theorem coefficient_recurrence (w : ℚ) (m : ℕ) (k : ℤ) (hkm : k ≤ m) :
    ((m : ℚ) + 5) * coefficient w (m + 2) k =
      ((7 - 6 * w) * m + (18 * w - 16) * k + 11 - 6 * w) *
        coefficient w (m + 1) k +
      6 * (w - 1) * ((m : ℚ) + 1 - k) * coefficient w m k +
      (5 * (m : ℚ) - 8 * k + 13) * coefficient w m (k - 1) := by
  rw [coefficient_eq_sum_range w (m + 2) k (m + 4) (by lia),
    coefficient_eq_sum_range w (m + 1) k (m + 4) (by lia),
    coefficient_eq_sum_range w m k (m + 4) (by lia),
    coefficient_eq_sum_range w m (k - 1) (m + 4) (by lia)]
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_natCast] using
    finite_recurrence w (m : ℤ) k (m + 4) hkm (by lia)

end RealRooted.CubicPathFactorial

namespace RealRooted.CubicPath

/-- Every cubic path row has constant coefficient one. -/
theorem coeff_zero (w : ℝ) (n : ℕ) : (row w n).coeff 0 = 1 := by
  simp [coeff_row]

/-- The row at rank zero. -/
theorem row_zero (w : ℝ) : row w 0 = 1 := by
  simpa only [coeff_zero, C_1] using
    eq_C_of_natDegree_le_zero (degree_bound w 0)

/-- The row at rank one. -/
theorem row_one (w : ℝ) : row w 1 = 1 := by
  simpa only [coeff_zero, C_1] using
    eq_C_of_natDegree_le_zero (degree_bound w 1)

/-- The row at rank two. -/
theorem row_two (w : ℝ) : row w 2 = 1 + X := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_zero]
  · norm_num [coeff_row, Finset.sum_range_succ, Polynomial.coeff_one]
  · rw [coeff_eq_zero_of_natDegree_lt ((degree_bound w 2).trans_lt (by lia))]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- The row at rank three. -/
theorem row_three (w : ℝ) : row w 3 = 1 + C (2 + w) * X := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_zero]
  · norm_num [coeff_row, Finset.sum_range_succ, Polynomial.coeff_one]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt ((degree_bound w 3).trans_lt (by lia))]
    simp [Polynomial.coeff_one]

/-- The complete mixed derivative recurrence of the parameterized source. -/
theorem row_recurrence (w : ℚ) (n : ℕ) :
    C ((n : ℝ) + 5) * row (w : ℝ) (n + 2) =
      C ((7 - 6 * (w : ℝ)) * n + 11 - 6 * w) * row (w : ℝ) (n + 1) +
      C (18 * (w : ℝ) - 16) * X * (row (w : ℝ) (n + 1)).derivative +
      C (6 * ((w : ℝ) - 1) * (n + 1)) * row (w : ℝ) n +
      (C (6 * (1 - (w : ℝ))) * X - C 8 * X ^ 2) * (row (w : ℝ) n).derivative +
      C (5 * ((n : ℝ) + 1)) * X * row (w : ℝ) n := by
  by_cases hn : n = 0
  · subst n
    rw [row_zero, row_one, row_two]
    simp only [derivative_one, mul_zero, add_zero, Nat.cast_zero, mul_one,
      zero_add]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_add, eval_C, eval_X, eval_one]
    ring
  · ext k
    rcases k with _ | k
    · simp only [sub_mul, pow_two, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_mul_zero, coeff_zero]
      ring
    · simp only [sub_mul, pow_two, mul_assoc, coeff_add, coeff_sub, coeff_C_mul,
        coeff_X_mul, coeff_X_mul_derivative, coeff_derivative]
      by_cases hk : k + 1 ≤ n
      · have h := CubicPathFactorial.coefficient_recurrence w n ((k + 1 : ℕ) : ℤ)
          (by exact_mod_cast hk)
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by lia] at h
        have hr := congrArg (fun z : ℚ => (z : ℝ)) h
        push_cast at hr
        have hcoeff (m : ℕ) : (row (w : ℝ) m).coeff (k + 1) =
            (CubicPathFactorial.coefficient w m ((k : ℤ) + 1) : ℝ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            CubicPathFactorial.coeff_row w m (k + 1)
        rw [← hcoeff (n + 2), ← hcoeff (n + 1), ← hcoeff n,
          ← CubicPathFactorial.coeff_row w n k] at hr
        linear_combination hr
      · have h0 : (row (w : ℝ) n).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((degree_bound (w : ℝ) n).trans_lt (by lia))
        have h1 : (row (w : ℝ) (n + 1)).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((degree_bound (w : ℝ) (n + 1)).trans_lt (by lia))
        have h2 : (row (w : ℝ) (n + 2)).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((degree_bound (w : ℝ) (n + 2)).trans_lt (by lia))
        have hp : (row (w : ℝ) n).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt ((degree_bound (w : ℝ) n).trans_lt (by lia))
        simp [h0, h1, h2, hp]

end RealRooted.CubicPath
