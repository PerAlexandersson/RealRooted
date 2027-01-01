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
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | monomial n a =>
    rw [complexificationLinearMap_monomial]
    simp [derivProduct, complexify, Polynomial.map_sum, Finset.mul_sum, ← iterate_derivative_map,
      ← C_mul_X_pow_eq_monomial, mul_left_comm]

/-- The selected-variable derivative product agrees with the univariate complexification. -/
theorem derivProductAt_toMvPolynomial {σ : Type*} (q : σ) (w : ℝ[X]) (c : ℕ → ℝ)
    (g : ℝ[X]) (p : ℂ[X]) :
    derivProductAt q w c g (p.toMvPolynomial q) =
      (complexificationLinearMap (derivProductLinearMap w c g) p).toMvPolynomial q := by
  rw [derivProductAt, finiteOrderWeylOperator]
  change ∑ j : Fin (g.natDegree + 1), _ = _
  rw [complexificationLinearMap_derivProduct, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← MvPolynomial.iterate_pderiv_toMvPolynomial, ← iteratedPDerivAt_eq_pow,
    pow_apply_eq_iterate]
  rfl

/-! ### Specializing the spectator variables -/

/-- Specialization of all spectator variables: the selected variable becomes `X`. -/
def coordinateEval {σ : Type*} (q : σ) (z : σ → ℂ) :
    MvPolynomial σ ℂ →+* ℂ[X] := by
  classical
  exact MvPolynomial.eval₂Hom C (fun i => if i = q then X else C (z i))

/-- Specializing spectator variables fixes constants. -/
theorem coordinateEval_C {σ : Type*} (q : σ) (z : σ → ℂ) (a : ℂ) :
    coordinateEval q z (MvPolynomial.C a) = C a := by
  classical
  simp [coordinateEval]

/-- Specializing spectator variables sends the selected variable to `X` and every other
variable to its value. -/
theorem coordinateEval_X {σ : Type*} [DecidableEq σ] (q : σ) (z : σ → ℂ) (i : σ) :
    coordinateEval q z (MvPolynomial.X i) = if i = q then X else C (z i) := by
  classical
  simp [coordinateEval]

/-- Specializing spectator variables commutes with differentiation in the selected
variable. -/
theorem coordinateEval_pderiv {σ : Type*} (q : σ) (z : σ → ℂ)
    (p : MvPolynomial σ ℂ) :
    coordinateEval q z (MvPolynomial.pderiv q p) = (coordinateEval q z p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.pderiv_C, map_zero, coordinateEval_C, derivative_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp =>
    by_cases hi : i = q <;> simp [MvPolynomial.pderiv_X, hi, coordinateEval_X, hp] <;> ring

/-- Specializing spectator variables commutes with iterated differentiation in the selected
variable. -/
theorem coordinateEval_iteratedPDerivAt {σ : Type*} (q : σ) (z : σ → ℂ)
    (j : ℕ) (p : MvPolynomial σ ℂ) :
    coordinateEval q z (iteratedPDerivAt q j p) =
      (derivative^[j]) (coordinateEval q z p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedPDerivAt, coordinateEval_pderiv, ih, Function.iterate_succ_apply']

/-- Specializing spectator variables inverts the embedding in the selected variable. -/
theorem coordinateEval_toMvPolynomial {σ : Type*} (q : σ) (z : σ → ℂ)
    (p : ℂ[X]) : coordinateEval q z (p.toMvPolynomial q) = p := by
  classical
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X,
      coordinateEval_C, coordinateEval_X, ite_eq_left]

/-- Specializing spectator variables turns the selected-variable derivative product into the
complexified univariate one. -/
theorem coordinateEval_derivProductAt {σ : Type*} (q : σ) (z : σ → ℂ)
    (w : ℝ[X]) (c : ℕ → ℝ) (g : ℝ[X]) (p : MvPolynomial σ ℂ) :
    coordinateEval q z (derivProductAt q w c g p) =
      complexificationLinearMap (derivProductLinearMap w c g)
        (coordinateEval q z p) := by
  rw [derivProductAt, finiteOrderWeylOperator]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    coordinateEval_toMvPolynomial, coordinateEval_iteratedPDerivAt,
    complexificationLinearMap_derivProduct]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    complexify (C (c k) * w ^ k * (derivative^[k]) g) *
      (derivative^[k]) (coordinateEval q z p)) (g.natDegree + 1)

/-- Evaluating a specialization at `x` evaluates at the point updated by `x` in the selected
variable. -/
theorem eval_coordinateEval {σ : Type*} [DecidableEq σ] (q : σ) (z : σ → ℂ)
    (p : MvPolynomial σ ℂ) (x : ℂ) :
    (coordinateEval q z p).eval x = MvPolynomial.eval (Function.update z q x) p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [coordinateEval_C, eval_C, MvPolynomial.eval_C]
  | add p r hp hr => simp only [map_add, eval_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, eval_mul, hp, coordinateEval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    congr 1
    by_cases hi : i = q <;> simp [hi, Function.update]

end RealRooted
