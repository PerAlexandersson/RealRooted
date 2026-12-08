module

public import RealRooted.Jacobi.CoefficientFamily
import RealRooted.Jacobi.NegativeIntegerEndpoint

/-!
# The differential equation of the Jacobi coefficient family

The terminating coefficient family solves its hypergeometric equation for arbitrary second
parameter. When the first parameter exceeds `-1`, every polynomial solution is a scalar
multiple of that family, without any degree or splitting assumption on the solution.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Binomial-product anchors are the first-parameter-zero Jacobi coefficient family.
There is no restriction on the relation between the two natural parameters. -/
theorem coeff_jacobiCoefficientPolynomial_zero_nat_sub (d m k : ℕ) :
    (jacobiCoefficientPolynomial d 0 ((m : ℝ) - d)).coeff k =
      (d.choose k : ℝ) * (m.choose k : ℝ) := by
  rw [coeff_jacobiCoefficientPolynomial]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk, jacobiCoefficient]
    rw [show (d : ℝ) + ((m : ℝ) - d) = m by ring]
    simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, div_one]
  · rw [ite_eq_right hk, Nat.choose_eq_zero_of_lt (by lia : d < k)]
    simp only [Nat.cast_zero, zero_mul]

/-- The hypergeometric differential operator for the positive-coefficient Jacobi family. -/
@[expose]
def jacobiCoefficientOperator (n : ℕ) (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * (1 - X) * p.derivative.derivative +
    (C (a + 1) + C (2 * n + b - 1) * X) * p.derivative - C (n * (n + b)) * p

/-- Coefficients of the Jacobi coefficient differential operator. -/
theorem coeff_jacobiCoefficientOperator (n k : ℕ) (a b : ℝ) (p : ℝ[X]) :
    (jacobiCoefficientOperator n a b p).coeff k =
      (k + 1 : ℝ) * (a + k + 1) * p.coeff (k + 1) -
        (n - k : ℝ) * (n + b - k) * p.coeff k := by
  have h := coeff_quadratic_second_order_operator 1 (-1) (a + 1)
    (2 * n + b - 1) (-(n * (n + b))) p k
  simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg] at h
  rw [jacobiCoefficientOperator, h]
  ring

/-- The Jacobi coefficient differential operator commutes with scalar multiplication. -/
theorem jacobiCoefficientOperator_C_mul (n : ℕ) (a b s : ℝ) (p : ℝ[X]) :
    jacobiCoefficientOperator n a b (C s * p) =
      C s * jacobiCoefficientOperator n a b p := by
  simp only [jacobiCoefficientOperator, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

/-- The Jacobi coefficient family solves its second-order differential equation.
Only the first parameter is restricted: the second may cause a drop in degree. -/
theorem jacobiCoefficientOperator_jacobiCoefficientPolynomial (n : ℕ) {a b : ℝ}
    (ha : -1 < a) :
    jacobiCoefficientOperator n a b (jacobiCoefficientPolynomial n a b) = 0 := by
  ext k
  rw [coeff_jacobiCoefficientOperator, coeff_zero,
    jacobiCoefficientPolynomial_coeff_succ n k ha, sub_self]

/-- Polynomial solutions of the Jacobi coefficient equation are exactly scalar multiples
of its normalized coefficient family; no degree bound on the solution is required. -/
theorem jacobiCoefficientOperator_eq_zero_iff (n : ℕ) {a b : ℝ}
    (ha : -1 < a) (p : ℝ[X]) :
    jacobiCoefficientOperator n a b p = 0 ↔
      p = C (p.coeff 0) * jacobiCoefficientPolynomial n a b := by
  constructor
  · intro hp
    apply eq_of_quadratic_second_order_operator_eq_zero 1 (-1) (a + 1)
      (2 * n + b - 1) (-(n * (n + b)))
    · intro k
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · rw [coeff_C_mul, jacobiCoefficientPolynomial_coeff_zero, mul_one]
    · simpa only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg,
        jacobiCoefficientOperator] using hp
    · have h : jacobiCoefficientOperator n a b
          (C (p.coeff 0) * jacobiCoefficientPolynomial n a b) = 0 := by
        rw [jacobiCoefficientOperator_C_mul,
          jacobiCoefficientOperator_jacobiCoefficientPolynomial n ha, mul_zero]
      simpa only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg,
        jacobiCoefficientOperator] using h
  · intro hp
    rw [hp, jacobiCoefficientOperator_C_mul,
      jacobiCoefficientOperator_jacobiCoefficientPolynomial n ha, mul_zero]

end RealRooted
