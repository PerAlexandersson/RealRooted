module

public import RealRooted.FiniteFreeAdditive
import RealRooted.FiniteFreeAdditive.Stability
import RealRooted.ObreschkoffConverse.DegreeGap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Degrees of deficient finite-free additive convolutions

We prove the exact degree and nonvanishing needed for Leake--Ryder,
*On the Further Structure of the Finite Free Convolutions*,
arXiv:1811.06382v1, Corollary 4.9. Both inputs may have deficient degree.
In particular, the strict degree-sum hypothesis in that corollary ensures
that the triple convolution and both pair convolutions are nonconstant.
-/

public section

open Polynomial

namespace RealRooted

/-- Two nonzero inputs whose degrees sum to at least the ambient degree have
nonzero convolution of degree equal to their degree sum minus the ambient degree.
No splitting or leading-sign hypothesis is needed. -/
theorem finiteFreeAdditiveConvolution_ne_zero_and_natDegree
    {n : ℕ} {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpn : p.natDegree ≤ n) (hqn : q.natDegree ≤ n)
    (hsum : n ≤ p.natDegree + q.natDegree) :
    finiteFreeAdditiveConvolution n p q ≠ 0 ∧
      (finiteFreeAdditiveConvolution n p q).natDegree =
        p.natDegree + q.natDegree - n := by
  let m := p.natDegree
  let r := p.natDegree + q.natDegree - n
  let Q := finiteFreeAdditiveDerivativeNormalization n m q
  have hQ : Q ≠ 0 := by
    dsimp [Q, finiteFreeAdditiveDerivativeNormalization]
    apply mul_ne_zero (C_ne_zero.mpr (by positivity))
    exact iterate_derivative_ne_zero_of_le_natDegree hq (by dsimp [m]; lia)
  have hQdeg : Q.natDegree = r := by
    dsimp [Q, finiteFreeAdditiveDerivativeNormalization]
    rw [natDegree_C_mul (by positivity),
      natDegree_iterate_derivative_eq_sub hq (by dsimp [m]; lia)]
    dsimp [m, r]
    lia
  have hrm : r ≤ m := by dsimp [r, m]; lia
  let P := finiteFreeAdditiveDerivativeNormalization m r p
  have hP : P ≠ 0 := finiteFreeAdditiveDerivativeNormalization_ne_zero m r hp rfl
  have hPdeg : P.natDegree = r :=
    natDegree_finiteFreeAdditiveDerivativeNormalization hrm hp rfl
  have heq : finiteFreeAdditiveConvolution n p q =
      finiteFreeAdditiveConvolution r Q P := by
    rw [finiteFreeAdditiveConvolution_eq_lowerDegree hpn le_rfl,
      finiteFreeAdditiveConvolution_comm]
    exact finiteFreeAdditiveConvolution_eq_lowerDegree hrm hQdeg.le p
  rw [heq]
  exact ⟨finiteFreeAdditiveConvolution_ne_zero_of_natDegree_eq r hQdeg hPdeg hQ hP,
    natDegree_finiteFreeAdditiveConvolution_eq r hQdeg hPdeg hQ hP⟩

/-- The degree-sum condition of Leake--Ryder, Corollary 4.9, gives a nonzero
triple convolution of the claimed degree, including deficient input degrees. -/
theorem finiteFreeAdditiveConvolution_triple_natDegree
    {n : ℕ} {p q r : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpn : p.natDegree ≤ n) (hqn : q.natDegree ≤ n) (hrn : r.natDegree ≤ n)
    (hsum : 2 * n < p.natDegree + q.natDegree + r.natDegree) :
    finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r ≠ 0 ∧
      (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r).natDegree =
        p.natDegree + q.natDegree + r.natDegree - 2 * n := by
  have hpq := finiteFreeAdditiveConvolution_ne_zero_and_natDegree hp hq hpn hqn (by lia)
  have htriple := finiteFreeAdditiveConvolution_ne_zero_and_natDegree hpq.1 hr
    (natDegree_finiteFreeAdditiveConvolution_le n p q) hrn (by rw [hpq.2]; lia)
  refine ⟨htriple.1, ?_⟩
  rw [htriple.2, hpq.2]
  lia

/-- All four polynomials whose largest roots occur in Corollary 4.9 are
nonconstant under its strict degree-sum condition. -/
theorem finiteFreeAdditiveConvolution_submodularity_nonconstant
    {n : ℕ} {p q r : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpn : p.natDegree ≤ n) (hqn : q.natDegree ≤ n) (hrn : r.natDegree ≤ n)
    (hsum : 2 * n < p.natDegree + q.natDegree + r.natDegree) :
    0 < (finiteFreeAdditiveConvolution n (finiteFreeAdditiveConvolution n p q) r).natDegree ∧
      0 < r.natDegree ∧
      0 < (finiteFreeAdditiveConvolution n p r).natDegree ∧
      0 < (finiteFreeAdditiveConvolution n q r).natDegree := by
  have htriple := finiteFreeAdditiveConvolution_triple_natDegree hp hq hr hpn hqn hrn hsum
  have hpr := finiteFreeAdditiveConvolution_ne_zero_and_natDegree hp hr hpn hrn (by lia)
  have hqr := finiteFreeAdditiveConvolution_ne_zero_and_natDegree hq hr hqn hrn (by lia)
  rw [htriple.2, hpr.2, hqr.2]
  lia

end RealRooted
