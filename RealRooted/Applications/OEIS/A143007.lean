module

public import RealRooted.BorceaBranden.Applications.CubicStableCoefficient
public import RealRooted.BinaryRunTransformation.Anchor
public import RealRooted.Hadamard.Product
public import RealRooted.PFPolynomial
public import RealRooted.NarayanaTransformation.Coefficients
import Mathlib.Algebra.Polynomial.Coeff
import RealRooted.Hadamard.Basic
import RealRooted.GarloffWagner.SchurProductPF

/-!
# Negative real roots of A143007

The antidiagonal row counts ordered pairs of equal-length Delannoy paths.
Its structural formula is a mixture of shifted binomial-square Narayana
polynomials, weighted by squares of path-matching coefficients.
Theorem 1 and the application in the unpublished manuscript
`short-proofs/A143007/REPORT.md` supply the coefficient-extraction proof.
We also allow every positive integral power of the path-matching weights.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.Applications.OEIS.A143007

/-- The `(r+1)`st coefficientwise power of the path-matching polynomial. -/
def weightPolynomial (n : ℕ) : ℕ → ℝ[X]
  | 0 => pathMatchingPolynomial n
  | r + 1 => hadamardProduct (weightPolynomial n r) (pathMatchingPolynomial n)

/-- The weights are positive integral powers of `choose(n-j,j)`. -/
theorem coeff_weightPolynomial (n r j : ℕ) :
    (weightPolynomial n r).coeff j = (Nat.choose (n - j) j : ℝ) ^ (r + 1) := by
  induction r with
  | zero => simp only [weightPolynomial, coeff_pathMatchingPolynomial, Nat.zero_add, pow_one]
  | succ r ih =>
      rw [weightPolynomial, coeff_hadamardProduct, ih, coeff_pathMatchingPolynomial]
      exact (pow_succ _ (r + 1)).symm

/-- Positive coefficientwise powers of the path-matching weights are PF. -/
theorem weightPolynomial_isPF (n r : ℕ) : IsPFPolynomial (weightPolynomial n r) := by
  induction r with
  | zero => exact isPFPolynomial_pathMatchingPolynomial n
  | succ r ih => exact ih.hadamardProduct (isPFPolynomial_pathMatchingPolynomial n)

/-- The path-matching weights are supported in degrees at most `n/2`. -/
theorem natDegree_weightPolynomial_le (n r : ℕ) :
    (weightPolynomial n r).natDegree ≤ n / 2 := by
  induction r with
  | zero => exact natDegree_pathMatchingPolynomial_le n
  | succ r ih => exact (natDegree_hadamardProduct_le_left _ _).trans ih

/-- Every path-matching weight polynomial has constant term one. -/
theorem coeff_zero_weightPolynomial (n r : ℕ) : (weightPolynomial n r).coeff 0 = 1 := by
  rw [coeff_weightPolynomial, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_pow]

/-- Mixtures with any positive integral power of the path-matching weights split. -/
theorem weightPolynomial_transform_splits (n r : ℕ) :
    (binomialSquareTransform n (weightPolynomial n r)).Splits := by
  exact binomialSquareTransform_splits (weightPolynomial_isPF n r).splits
    (weightPolynomial_isPF n r).2.2 (by rw [coeff_zero_weightPolynomial]; exact one_ne_zero)
    (natDegree_weightPolynomial_le n r)

/-- Every mixture with positive integral power weights has exactly `n` negative
real roots, counted with multiplicity, and is monic of degree `n`. -/
theorem weightPolynomial_transform_roots (n r : ℕ) :
    (binomialSquareTransform n (weightPolynomial n r)).Splits ∧
      (binomialSquareTransform n (weightPolynomial n r)).natDegree = n ∧
      (binomialSquareTransform n (weightPolynomial n r)).leadingCoeff = 1 ∧
      (binomialSquareTransform n (weightPolynomial n r)).roots.card = n ∧
      ∀ x ∈ (binomialSquareTransform n (weightPolynomial n r)).roots, x < 0 := by
  have hw := weightPolynomial_isPF n r
  have hzero : (weightPolynomial n r).coeff 0 ≠ 0 := by
    rw [coeff_zero_weightPolynomial]
    exact one_ne_zero
  have hneg : ∀ x ∈ (weightPolynomial n r).roots, x < 0 := by
    intro x hx
    apply lt_of_le_of_ne (hw.2.2 x hx)
    intro he
    have heval := (mem_roots (ne_zero_of_mem_roots hx)).mp hx
    rw [IsRoot, he, ← coeff_zero_eq_eval_zero] at heval
    exact hzero heval
  simpa only [coeff_zero_weightPolynomial] using binomialSquareTransform_roots
    (n := n) hw.splits hneg (by rw [coeff_zero_weightPolynomial]; exact zero_lt_one)
    (by have hd := natDegree_weightPolynomial_le n r; lia)

/-- The `n`th antidiagonal row of A143007, with the initial row indexed by zero. -/
def polynomial (n : ℕ) : ℝ[X] := binomialSquareTransform n (weightPolynomial n 1)

/-- The structural binomial-square mixture for the A143007 row. -/
theorem polynomial_eq_sum (n : ℕ) :
    polynomial n = ∑ j ∈ range (n + 1),
      C ((Nat.choose (n - j) j : ℝ) ^ 2) * (X ^ j * narayanaPolynomial 0 (n - 2 * j)) := by
  rw [polynomial, binomialSquareTransform]
  simp_rw [coeff_weightPolynomial]
  apply sum_subset (range_subset_range.mpr (by lia))
  intro j hj hjout
  have hlt : n - j < j := by simp only [mem_range, not_lt] at hjout; lia
  rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), C_0,
    zero_mul]

/-- Every A143007 row splits over the reals. -/
theorem polynomial_splits (n : ℕ) : (polynomial n).Splits :=
  weightPolynomial_transform_splits n 1

/-- Every A143007 row is monic of degree `n` and has `n` negative real roots,
counted with multiplicity. -/
theorem polynomial_roots (n : ℕ) :
    (polynomial n).Splits ∧ (polynomial n).natDegree = n ∧
      (polynomial n).leadingCoeff = 1 ∧ (polynomial n).roots.card = n ∧
      ∀ x ∈ (polynomial n).roots, x < 0 :=
  weightPolynomial_transform_roots n 1

/-- Direct downstream interface for the retained `model_eq_sum_narayana` identity. -/
theorem sum_narayana_splits (n : ℕ) :
    (∑ j ∈ range (n + 1), C ((Nat.choose (n - j) j : ℝ) ^ 2) *
      (X ^ j * narayanaPolynomial 0 (n - 2 * j))).Splits := by
  rw [← polynomial_eq_sum]
  exact polynomial_splits n

end RealRooted.Applications.OEIS.A143007
