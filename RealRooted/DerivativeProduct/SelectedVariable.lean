module

import RealRooted.LiebSokalOperator
public import RealRooted.HermiteBiehler.Basic
public import RealRooted.DerivativeProduct.Basic
public import RealRooted.BorceaBranden.FiniteOrderWeylPreserver
public import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv.ToMvPolynomial
import Mathlib.Tactic

/-!
# Derivative products in a selected variable

We extend fixed-kernel derivative multiplication to complex polynomials with spectator
variables. The univariate embedding agrees with complexification of the real operator.
Source: the unpublished manuscript in RealRooted issue #2369, Theorem 2.
-/

@[expose] public section

noncomputable section

open Polynomial RealRooted.BorceaBranden

namespace RealRooted

/-- Fixed-kernel derivative multiplication in the coordinate `q`. -/
def derivProductAt {σ : Type*} (q : σ) (w : ℝ[X]) (c : ℕ → ℝ) (g : ℝ[X]) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  finiteOrderWeylOperator q g.natDegree
    (fun j : Fin (g.natDegree + 1) =>
      (complexify (C (c j) * w ^ (j : ℕ) * (derivative^[j]) g)).toMvPolynomial q)

/-- The selected-variable action depends only on the weighted derivative coefficients. -/
theorem derivProductAt_congr {σ : Type*} (q : σ) {w v : ℝ[X]} {c d : ℕ → ℝ}
    (h : ∀ k, C (c k) * w ^ k = C (d k) * v ^ k) (g : ℝ[X]) :
    derivProductAt q w c g = derivProductAt q v d g := by
  unfold derivProductAt
  congr 1
  funext j
  rw [h]

/-- Scaling the weight scales the derivative coefficients geometrically. -/
theorem derivProductAt_C_mul_weight {σ : Type*} (q : σ) (a : ℝ) (w : ℝ[X])
    (c : ℕ → ℝ) (g : ℝ[X]) :
    derivProductAt q (C a * w) c g = derivProductAt q w (fun k => a ^ k * c k) g := by
  apply derivProductAt_congr
  intro k
  rw [mul_pow, ← C_pow, C_mul]
  ring

/-- Complexification of a fixed-kernel derivative product is its finite derivative sum. -/
theorem complexificationLinearMap_derivProduct (w : ℝ[X]) (c : ℕ → ℝ)
    (g : ℝ[X]) (p : ℂ[X]) :
    complexificationLinearMap (derivProductLinearMap w c g) p =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        complexify (C (c k) * w ^ k * (derivative^[k]) g) * (derivative^[k]) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [iterate_map_add, mul_add, Finset.sum_add_distrib]
  | monomial n a =>
    rw [complexificationLinearMap_monomial, derivProductLinearMap_apply, derivProduct]
    simp only [complexify, Polynomial.map_sum, Polynomial.map_mul, ← iterate_derivative_map,
      ← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul, Finset.mul_sum,
      Polynomial.map_pow, Polynomial.map_X]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- The selected-variable derivative product agrees with the univariate complexification. -/
theorem derivProductAt_toMvPolynomial {σ : Type*} (q : σ) (w : ℝ[X]) (c : ℕ → ℝ)
    (g : ℝ[X]) (p : ℂ[X]) :
    derivProductAt q w c g (p.toMvPolynomial q) =
      (complexificationLinearMap (derivProductLinearMap w c g) p).toMvPolynomial q := by
  rw [derivProductAt, finiteOrderWeylOperator]
  change ∑ j : Fin (g.natDegree + 1),
      (complexify (C (c j) * w ^ (j : ℕ) * (derivative^[j]) g)).toMvPolynomial q *
        iteratedPDerivAt q j (p.toMvPolynomial q) = _
  rw [complexificationLinearMap_derivProduct, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (complexify (C (c k) * w ^ k * (derivative^[k]) g) *
        (derivative^[k]) p).toMvPolynomial q) (g.natDegree + 1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  congr 1
  rw [← MvPolynomial.iterate_pderiv_toMvPolynomial]
  induction (j : ℕ) with
  | zero => rfl
  | succ k ih => rw [iteratedPDerivAt, ih, Function.iterate_succ_apply']

end RealRooted
