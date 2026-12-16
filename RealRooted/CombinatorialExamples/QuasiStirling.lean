module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import RealRooted.PolynomialValueEulerNumerator.Product.Binomial
import Mathlib.Tactic
import RealRooted.PolynomialValueEulerNumerator.Interlacing

/-!
# Quasi-Stirling polynomials

The quasi-Stirling polynomial of rank `n` is the descent polynomial of the quasi-Stirling
permutations of `{1, 1, 2, 2, ..., n, n}`, the permutations that avoid `1212` and `2121`; they are
in bijection with labelled plane trees.  By a theorem of Elizalde it is the numerator of

`∑ m, m ^ n / (n + 1) * (m + n).choose n * t ^ m = Q n / (1 - t) ^ (2 * n + 1)`.

We take this identity as the definition and prove that `Q n` is a Pólya frequency polynomial, so it
has only real roots.  Divided by `X`, the polynomials `Q n` with `n ≥ 1` are the rows of OEIS
A331998.

## Reference

* S. Elizalde, *Descents on quasi-Stirling permutations*, J. Combin. Theory Ser. A 180 (2021),
  arXiv:2002.00985.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The polynomial with values `m ^ n / (n + 1) * (m + n).choose n`. -/
def quasiStirlingValuePolynomial (n : ℕ) : ℝ[X] :=
  C (((n : ℝ) + 1) * n.factorial)⁻¹ * ((ascPochhammer ℝ n).comp (X + 1) * X ^ n)

/-- The quasi-Stirling polynomial of rank `n`. -/
def quasiStirlingPolynomial (n : ℕ) : ℝ[X] :=
  polynomialValueEulerNumerator (quasiStirlingValuePolynomial n)

/-- The values of `quasiStirlingValuePolynomial`. -/
theorem eval_natCast_quasiStirlingValuePolynomial (n m : ℕ) :
    (quasiStirlingValuePolynomial n).eval (m : ℝ) =
      (m : ℝ) ^ n / (n + 1) * (m + n).choose n := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [quasiStirlingValuePolynomial, eval_mul, eval_mul, eval_C,
    eval_natCast_ascPochhammer_comp_X_add_one, eval_pow, eval_X]
  field_simp

/-- The value polynomial has degree `2 * n`. -/
theorem natDegree_quasiStirlingValuePolynomial (n : ℕ) :
    (quasiStirlingValuePolynomial n).natDegree = 2 * n := by
  have hdegree : (X + 1 : ℝ[X]).natDegree = 1 := natDegree_X_add_C 1
  have hmonic : ((ascPochhammer ℝ n).comp (X + 1)).Monic :=
    (monic_ascPochhammer ℝ n).comp (monic_X_add_C 1) (by rw [hdegree]; exact one_ne_zero)
  rw [quasiStirlingValuePolynomial, natDegree_C_mul (by positivity),
    hmonic.natDegree_mul (monic_X_pow n), natDegree_comp, ascPochhammer_natDegree, natDegree_X_pow,
    hdegree]
  ring

/-- Elizalde's generating function identity for the quasi-Stirling polynomials. -/
theorem mk_eq_quasiStirlingPolynomial_mul_invOneSubPow (n : ℕ) :
    PowerSeries.mk (fun m => (m : ℝ) ^ n / (n + 1) * (m + n).choose n) =
      (quasiStirlingPolynomial n : PowerSeries ℝ) *
        (PowerSeries.invOneSubPow ℝ (2 * n + 1)).val := by
  have h := polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow
    (quasiStirlingValuePolynomial n)
  rw [natDegree_quasiStirlingValuePolynomial] at h
  rw [quasiStirlingPolynomial, ← h]
  congr 1
  funext m
  rw [polynomialValueSeq_apply, eval_natCast_quasiStirlingValuePolynomial]

/-- Every quasi-Stirling polynomial is a PF polynomial. -/
theorem quasiStirlingPolynomial_isPFPolynomial (n : ℕ) :
    IsPFPolynomial (quasiStirlingPolynomial n) := by
  rw [quasiStirlingPolynomial, quasiStirlingValuePolynomial,
    polynomialValueEulerNumerator_C_mul (by positivity)]
  refine (IsPFPolynomial.polynomialValueEulerNumerator_ascPochhammer_mul n (Splits.X.pow n)
    (by simp) fun r hr => ?_).const_mul (by positivity)
  have hr0 : r = 0 := by
    have hroot := (mem_roots (pow_ne_zero n X_ne_zero)).mp hr
    rw [IsRoot, eval_pow, eval_X] at hroot
    exact eq_zero_of_pow_eq_zero hroot
  simp [hr0]

/-- Every quasi-Stirling polynomial has only real roots. -/
theorem quasiStirlingPolynomial_splits (n : ℕ) : (quasiStirlingPolynomial n).Splits :=
  (quasiStirlingPolynomial_isPFPolynomial n).splits

end RealRooted
