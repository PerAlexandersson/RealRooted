module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Operator
public import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform

/-!
# Linearity of Taylor differential operators in the input

Taylor differential sums may be truncated at any common degree bound. This
gives input linearity and identifies each such operator with the basis
transform specified by its images of powers of the variable.
-/

public section

open Polynomial Complex

namespace RealRooted

/-- Taylor differential operators are additive in their polynomial input. -/
theorem taylorDifferentialOperator_add_input (f : ℂ → ℂ) (p q : ℝ[X]) :
    taylorDifferentialOperator f (p + q) =
      taylorDifferentialOperator f p + taylorDifferentialOperator f q := by
  let N := max p.natDegree q.natDegree
  rw [taylorDifferentialOperator_eq_sum (p + q) (natDegree_add_le p q),
    taylorDifferentialOperator_eq_sum p (N := N) (le_max_left _ _),
    taylorDifferentialOperator_eq_sum q (N := N) (le_max_right _ _)]
  simp only [← pow_apply_eq_iterate, map_add, mul_add, Finset.sum_add_distrib, N]

/-- Taylor differential operators commute with multiplication of the input by a constant. -/
theorem taylorDifferentialOperator_C_mul_input (f : ℂ → ℂ) (a : ℝ) (p : ℝ[X]) :
    taylorDifferentialOperator f (C a * p) = C a * taylorDifferentialOperator f p := by
  rw [taylorDifferentialOperator_eq_sum (C a * p) (natDegree_C_mul_le a p),
    taylorDifferentialOperator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [iterate_derivative_C_mul]
  ring

/-- A Taylor differential operator is the basis transform given by its monomial images. -/
theorem taylorDifferentialOperator_eq_basisTransform (f : ℂ → ℂ) (p : ℝ[X]) :
    taylorDifferentialOperator f p =
      basisTransform (fun n => taylorDifferentialOperator f (X ^ n)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [taylorDifferentialOperator_add_input, basisTransform_add, hp, hq]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, taylorDifferentialOperator_C_mul_input,
        basisTransform_C_mul_X_pow]

end RealRooted
