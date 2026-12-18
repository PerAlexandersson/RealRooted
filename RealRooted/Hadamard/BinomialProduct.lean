module

public import Mathlib.Data.Nat.Choose.Basic
public import RealRooted.Hadamard.Product
public import RealRooted.PFPolynomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import RealRooted.GarloffWagner.SchurProductPF
import RealRooted.Hadamard.Consequences
import RealRooted.Hadamard.Grace
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import RealRooted.WagnerX.AffineFactors

/-!
# Products of two binomial coefficients

For all `n`, `M` and `d`, the polynomial `∑ k, n.choose (k + d) * M.choose k * X ^ k` is a
Pólya-frequency polynomial: multiplied by `X ^ d` it is the Hadamard product of `(1 + X) ^ n`
and `X ^ d * (1 + X) ^ M`.

The case `d = 1`, `M = m * n` gives the Fuss--Narayana polynomials
`∑ k, n.choose (k + 1) * (m * n).choose k / n * X ^ k`, which are the `h`-polynomials of the
generalized associahedra of type A.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The polynomial whose coefficient of `X ^ k` is `n.choose (k + d) * M.choose k`. -/
def binomialProductPolynomial (n M d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (M + 1), monomial k ((n.choose (k + d) : ℝ) * M.choose k)

/-- The coefficients of the binomial product polynomial. -/
theorem coeff_binomialProductPolynomial (n M d k : ℕ) :
    (binomialProductPolynomial n M d).coeff k = (n.choose (k + d) : ℝ) * M.choose k := by
  rw [binomialProductPolynomial,
    Polynomial.coeff_sum_range_monomial (fun k => (n.choose (k + d) : ℝ) * M.choose k)]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by lia : M < k), Nat.cast_zero, mul_zero]

/-- Multiplied by `X ^ d`, the binomial product polynomial is a Hadamard product. -/
theorem X_pow_mul_binomialProductPolynomial (n M d : ℕ) :
    X ^ d * binomialProductPolynomial n M d =
      hadamardProduct ((1 + X) ^ n) (X ^ d * (1 + X) ^ M) := by
  ext k
  rw [coeff_hadamardProduct, coeff_X_pow_mul', coeff_X_pow_mul', coeff_one_add_X_pow]
  split_ifs with h
  · rw [coeff_binomialProductPolynomial, coeff_one_add_X_pow, Nat.sub_add_cancel h]
  · rw [mul_zero]

/-- Every binomial product polynomial is a Pólya-frequency polynomial. -/
theorem binomialProductPolynomial_isPFPolynomial (n M d : ℕ) :
    IsPFPolynomial (binomialProductPolynomial n M d) := by
  have hpower (r : ℕ) : IsPFPolynomial ((1 + X : ℝ[X]) ^ r) := by
    simpa only [add_comm] using isPFPolynomial_X_add_one.pow r
  have hshift : ∀ (e : ℕ) {p : ℝ[X]}, IsPFPolynomial p → IsPFPolynomial (X ^ e * p) := by
    intro e p hp
    induction e with
    | zero => simpa using hp
    | succ e ih => simpa only [pow_succ', mul_assoc] using ih.X_mul
  have hcancel : ∀ (e : ℕ) {p : ℝ[X]}, IsPFPolynomial (X ^ e * p) → IsPFPolynomial p := by
    intro e p hp
    induction e with
    | zero => simpa using hp
    | succ e ih =>
      apply ih
      apply isPFPolynomial_of_X_mul
      simpa only [pow_succ', mul_assoc] using hp
  apply hcancel d
  rw [X_pow_mul_binomialProductPolynomial]
  exact (hpower n).hadamardProduct (hshift d (hpower M))

/-- Every binomial product polynomial splits over the reals. -/
theorem binomialProductPolynomial_splits (n M d : ℕ) :
    (binomialProductPolynomial n M d).Splits :=
  (binomialProductPolynomial_isPFPolynomial n M d).splits

end RealRooted
