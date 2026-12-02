module

public import RealRooted.CombinatorialExamples.QuadraticLah
public import RealRooted.BasisTransform.NewtonBasisPreservers

/-!
# Quadratic Lah connection coefficients

The coefficient rows for `X + c n² + d θ²` connect the two Newton bases with
nodes `-c j²` and `d j²`. Substitution by `X²` gives the quadratic-basis identity
used in the unpublished proof in RealRooted #2065, comment 7303709226, and #2684.
We reuse the library's Newton polynomials and basis transform.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticLah

private theorem theta_monomial (n : ℕ) (a : ℝ) :
    theta (monomial n a) = monomial n ((n : ℝ) * a) := by
  ext k
  by_cases h : n = k
  · subst k
    simp only [coeff_theta, coeff_monomial_same]
  · simp [coeff_theta, coeff_monomial, Ne.symm h]

/-- The negative-square Newton transform intertwines the double Euler term with
multiplication by the basis variable. -/
theorem basisTransform_X_mul_add_theta (d : ℝ) (p : ℝ[X]) :
    basisTransform (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2)) (X * p) +
      C d * basisTransform (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2))
        (theta (theta p)) =
      X * basisTransform (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [mul_add, theta_add, basisTransform_add]
      linear_combination hp + hq
  | monomial n a =>
      rw [X_mul_monomial, basisTransform_monomial, theta_monomial, theta_monomial,
        basisTransform_monomial, basisTransform_monomial, newtonBasisPolynomial_succ]
      simp only [C_mul, C_neg, map_pow]
      ring

/-- Exact Newton-basis connection identity for every row and both real parameters. -/
theorem basisTransform_polynomial (c d : ℝ) (n : ℕ) :
    basisTransform (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2))
      (polynomial c d n) = newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) n := by
  induction n with
  | zero =>
      change basisTransform _ (C 1) = _
      rw [basisTransform_C, newtonBasisPolynomial_zero, newtonBasisPolynomial_zero,
        C_1, one_mul]
  | succ n ih =>
      rw [polynomial, basisTransform_add, basisTransform_add,
        show C (c * (n : ℝ) ^ 2) * polynomial c d n =
          (c * (n : ℝ) ^ 2) • polynomial c d n by rw [smul_eq_C_mul],
        basisTransform_smul,
        show C d * theta (theta (polynomial c d n)) =
          d • theta (theta (polynomial c d n)) by rw [smul_eq_C_mul],
        basisTransform_smul, newtonBasisPolynomial_succ]
      have h := basisTransform_X_mul_add_theta d (polynomial c d n)
      rw [← ih]
      linear_combination h

/-- In the quadratic variable, the Lah coefficients expand the positive-square product
in the negative-square basis. -/
theorem quadratic_basis_connection (c d : ℝ) (n : ℕ) :
    (newtonBasisPolynomial (fun j => c * (j : ℝ) ^ 2) n).comp (X ^ 2) =
      (polynomial c d n).sum (fun k a =>
        C a * (newtonBasisPolynomial (fun j => -d * (j : ℝ) ^ 2) k).comp (X ^ 2)) := by
  rw [← basisTransform_polynomial c d n, basisTransform, Polynomial.sum_def,
    Polynomial.sum_comp]
  simp only [Polynomial.sum_def, mul_comp, C_comp]

end RealRooted.QuadraticLah
