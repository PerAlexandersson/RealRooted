module

import RealRooted.BorceaBranden.Applications.HarmonicSubstitution.BFJOutput.Product
import RealRooted.Mathlib.Algebra.Polynomial.Eval.ShiftedChoose
import RealRooted.PolynomialValueEulerNumerator.PF
public import RealRooted.PolynomialValueEulerNumerator
public import RealRooted.BorceaBranden.Applications.HarmonicSubstitution.BFJOutput
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Products of polynomial-value Euler numerators

This file identifies the BFJ product construction with the canonical Euler
numerator of a pointwise product of polynomial-value sequences.
-/

public section

open Polynomial

namespace RealRooted

noncomputable section

/-- The BFJ output of the canonical Euler numerators is the canonical Euler
numerator of the polynomial product. -/
theorem bfjOutput_homogenize_polynomialValueEulerNumerator_eq
    (f g : ℝ[X]) :
    MvPolynomial.bfjOutput
        ((polynomialValueEulerNumerator f).homogenize f.natDegree)
        ((polynomialValueEulerNumerator g).homogenize g.natDegree)
        g.natDegree =
      polynomialValueEulerNumerator (f * g) := by
  by_cases hf : f = 0
  · subst f
    simp [MvPolynomial.bfjOutput, MvPolynomial.bfjCoefficient,
      MvPolynomial.bfjAuxiliary, MvPolynomial.addAuxiliary]
  by_cases hg : g = 0
  · subst g
    simp [MvPolynomial.bfjOutput, MvPolynomial.bfjCoefficient,
      MvPolynomial.bfjAuxiliary, MvPolynomial.harmonicClear]
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree :=
    Polynomial.natDegree_mul hf hg
  refine Polynomial.eq_of_sum_coeff_mul_shifted_choose_eq (d := (f * g).natDegree)
    (hdeg ▸ MvPolynomial.natDegree_bfjOutput_le (Polynomial.isHomogeneous_homogenize _)
      (Polynomial.isHomogeneous_homogenize _))
    (natDegree_polynomialValueEulerNumerator_le (f * g)) fun t _ => ?_
  have h := MvPolynomial.sum_coeff_mul_shifted_choose_bfjOutput_homogenize
    (p := polynomialValueEulerNumerator f) (q := polynomialValueEulerNumerator g)
    (a := f.natDegree) (b := g.natDegree)
    (natDegree_polynomialValueEulerNumerator_le f)
    (natDegree_polynomialValueEulerNumerator_le g) t
  rw [← eval_nat_eq_sum_eulerNumerator_coeff_mul_choose f t,
    ← eval_nat_eq_sum_eulerNumerator_coeff_mul_choose g t] at h
  rw [← eval_nat_eq_sum_eulerNumerator_coeff_mul_choose (f * g) t, eval_mul, hdeg]
  simpa only [Nat.add_assoc] using h

end

end RealRooted
