module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import RealRooted.PolynomialValueEulerNumerator
public import RealRooted.PFPolynomial
import Mathlib.Tactic
import RealRooted.AissenSchoenbergWhitney
import RealRooted.PolyaFrequencyConvolution.InverseOneSubPow
import RealRooted.PolynomialValueEulerNumerator.PF.Causal
import RealRooted.PolynomialValueEulerNumerator.Product.Brenti
import RealRooted.PolynomialValueEulerNumerator.Product.PF

/-!
# Euler numerators with a binomial factor

Let `p` be a real polynomial with nonnegative leading coefficient and all roots in `[-1, 0]`.  The
numerator of `∑ m, (m + 1) (m + 2) ⋯ (m + r) * p(m) * t ^ m` is a Pólya frequency polynomial.  The
roots `-1, ..., -r` of the first factor are outside the interval of Brenti's theorem, but its value
sequence `r! * (m + r).choose r` is a Pólya frequency sequence, and Wagner's product theorem applies
to the two factors.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The polynomial `(X + 1) (X + 2) ⋯ (X + r)` takes the values `r! * (m + r).choose r`. -/
theorem eval_natCast_ascPochhammer_comp_X_add_one (r m : ℕ) :
    ((ascPochhammer ℝ r).comp (X + 1)).eval (m : ℝ) =
      (r.factorial : ℝ) * ((m + r).choose r : ℝ) := by
  have h : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [eval_comp, eval_add, eval_X, eval_one, h, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  ring

/-- The numerator of `∑ m, (m + 1) ⋯ (m + r) * t ^ m` is a PF polynomial. -/
theorem isPFPolynomial_polynomialValueEulerNumerator_ascPochhammer (r : ℕ) :
    IsPFPolynomial (polynomialValueEulerNumerator ((ascPochhammer ℝ r).comp (X + 1))) := by
  apply isPFPolynomial_polynomialValueEulerNumerator_of_polyaFreqSeq
  have h : polynomialValueSeq ((ascPochhammer ℝ r).comp (X + 1)) =
      fun m => (r.factorial : ℝ) * invOneSubPowCoeff r m := by
    funext m
    rw [polynomialValueSeq_apply, eval_natCast_ascPochhammer_comp_X_add_one, invOneSubPowCoeff,
      Nat.add_comm]
  rw [h]
  exact (invOneSubPowCoeff_isPolyaFreqSeq r).const_mul_sequence _ (by positivity)

/-- Brenti's theorem with the additional factor `(X + 1) (X + 2) ⋯ (X + r)`. -/
theorem IsPFPolynomial.polynomialValueEulerNumerator_ascPochhammer_mul (r : ℕ) {p : ℝ[X]}
    (hs : p.Splits) (hlc : 0 ≤ p.leadingCoeff) (hroots : ∀ r ∈ p.roots, -1 ≤ r ∧ r ≤ 0) :
    IsPFPolynomial (polynomialValueEulerNumerator ((ascPochhammer ℝ r).comp (X + 1) * p)) :=
  (isPFPolynomial_polynomialValueEulerNumerator_ascPochhammer r).polynomialValueEulerNumerator_mul
    (.polynomialValueEulerNumerator_of_roots_mem_Icc hs hlc hroots)

end RealRooted
