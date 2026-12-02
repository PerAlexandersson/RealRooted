module

import RealRooted.DerivativeProduct.KernelSymbol
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import RealRooted.BorceaBranden.FiniteOrderWeylPreserver
import RealRooted.DerivativeProduct.DiamondRecurrence
public import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import RealRooted.MultiplierSequence.InvPochhammer
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv.ToMvPolynomial
import Mathlib.Tactic

/-!
# Selected-variable stability for diamond multiplication

We extend fixed-kernel diamond multiplication to complex polynomials in a selected variable.
The stable Weyl symbol proves preservation with spectator variables; injectivity excludes
zero output. This is the fixed-kernel operator, distinct from the degree-multiplying
product-power sequence map.

Source: P. Brändén, *On linear transformations preserving the Pólya frequency property*,
Theorem 3.13; Borcea–Brändén, *The Lee–Yang and Pólya–Schur programs. I*, Theorems 1.3–1.4.
-/

@[expose] public section

open Polynomial Set
open RealRooted.BorceaBranden

namespace RealRooted

noncomputable section

/-- Diamond multiplication in the coordinate `q`, with complex coefficients and spectators. -/
def diamondProductAt {σ : Type*} (q : σ) (g : ℝ[X]) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  finiteOrderWeylOperator q g.natDegree
    (fun j : Fin (g.natDegree + 1) ↦
      (complexify (C (betaCoeff 1 j) * (X * (X + 1)) ^ (j : ℕ) *
        (derivative^[j]) g)).toMvPolynomial q)

/-- The selected-variable diamond operator preserves upper-half-plane stability, with the
zero-output alternative of the general Weyl-symbol theorem. -/
theorem MvUpperHalfPlaneStable.diamondProductAt_or_zero {σ : Type*} [Finite σ]
    (q : σ) {g : ℝ[X]} (hg : IsRealRootedIn (Icc (-1) 0) g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (diamondProductAt q g p) := by
  have hcoeff : betaCoeff 1 = fun k ↦
      ((ascPochhammer ℝ k).eval 1)⁻¹ / (k.factorial : ℝ) := by
    funext k
    rw [betaCoeff, one_div, mul_inv, mul_comm, div_eq_mul_inv]
  unfold diamondProductAt
  rw [hcoeff]
  exact DerivativeProduct.finiteOrderWeylOperator_stable q
    (isPFMultiplierSequence_inv_ascPochhammer one_pos)
    (fun n ↦ inv_pos.mpr (ascPochhammer_pos n 1 one_pos))
    natDegree_X_mul_X_add_one_le (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (by rwa [setOf_eval_X_mul_X_add_one_nonpos]) hp

private theorem exists_eq_hermiteBiehlerPolynomial (p : ℂ[X]) :
    ∃ f h : ℝ[X], p = hermiteBiehlerPolynomial f h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, h, rfl⟩ := hp
    obtain ⟨u, v, rfl⟩ := hq
    refine ⟨f + u, h + v, ?_⟩
    simp only [hermiteBiehlerPolynomial, complexify, Polynomial.map_add]
    ring
  | monomial n a =>
    refine ⟨monomial n a.re, monomial n a.im, ?_⟩
    ext k
    by_cases hk : n = k
    · subst k
      simp only [hermiteBiehlerPolynomial, complexify, coeff_add, coeff_C_mul, coeff_map,
        coeff_monomial]
      apply Complex.ext <;> simp
    · simp [hermiteBiehlerPolynomial, complexify, coeff_monomial, hk]

private theorem hermiteBiehlerPolynomial_eq_zero_iff (f h : ℝ[X]) :
    hermiteBiehlerPolynomial f h = 0 ↔ f = 0 ∧ h = 0 := by
  constructor
  · intro he
    constructor <;> ext n
    · have hre := congrArg (fun p : ℂ[X] => (p.coeff n).re) he
      simpa [hermiteBiehlerPolynomial, complexify] using hre
    · have him := congrArg (fun p : ℂ[X] => (p.coeff n).im) he
      simpa [hermiteBiehlerPolynomial, complexify] using him
  · rintro ⟨rfl, rfl⟩
    simp [hermiteBiehlerPolynomial]

private theorem complexificationLinearMap_ne_zero {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : Function.Injective T) {p : ℂ[X]} (hp : p ≠ 0) :
    complexificationLinearMap T p ≠ 0 := by
  obtain ⟨f, h, rfl⟩ := exists_eq_hermiteBiehlerPolynomial p
  intro he
  have heq : complexificationLinearMap T (hermiteBiehlerPolynomial f h) =
      hermiteBiehlerPolynomial (T f) (T h) := by
    simp only [hermiteBiehlerPolynomial, ← smul_eq_C_mul, map_add, map_smul,
      complexificationLinearMap_complexify]
  rw [heq, hermiteBiehlerPolynomial_eq_zero_iff] at he
  have hf : f = 0 := hT (by rw [he.1, map_zero])
  have hh : h = 0 := hT (by rw [he.2, map_zero])
  exact hp ((hermiteBiehlerPolynomial_eq_zero_iff _ _).mpr ⟨hf, hh⟩)

/-- Complexification of fixed-kernel diamond multiplication is the same finite derivative
sum, with the kernel coefficients embedded in `ℂ`. -/
theorem complexificationLinearMap_diamond (g : ℝ[X]) (p : ℂ[X]) :
    complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g) p =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        complexify (C (betaCoeff 1 k) * (X * (X + 1)) ^ k * (derivative^[k]) g) *
          (derivative^[k]) p := by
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

private def coordinateEval {σ : Type*} (q : σ) (z : σ → ℂ) :
    MvPolynomial σ ℂ →+* ℂ[X] := by
  classical
  exact MvPolynomial.eval₂Hom C (fun i => if i = q then X else C (z i))

private theorem coordinateEval_C {σ : Type*} (q : σ) (z : σ → ℂ) (a : ℂ) :
    coordinateEval q z (MvPolynomial.C a) = C a := by
  classical
  simp [coordinateEval]

private theorem coordinateEval_X {σ : Type*} [DecidableEq σ] (q : σ) (z : σ → ℂ) (i : σ) :
    coordinateEval q z (MvPolynomial.X i) = if i = q then X else C (z i) := by
  classical
  simp [coordinateEval]

private theorem coordinateEval_pderiv {σ : Type*} (q : σ) (z : σ → ℂ)
    (p : MvPolynomial σ ℂ) :
    coordinateEval q z (MvPolynomial.pderiv q p) = (coordinateEval q z p).derivative := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.pderiv_C, map_zero, coordinateEval_C, derivative_C]
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p i hp =>
    by_cases hi : i = q
    · subst i
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one, map_add,
        map_mul, coordinateEval_X, ite_eq_left, derivative_mul, derivative_X, hp]
    · simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hi, mul_zero, add_zero,
        map_mul, coordinateEval_X, hi, ite_false, derivative_mul, derivative_C, mul_zero,
        add_zero, hp]

private theorem coordinateEval_iteratedPDerivAt {σ : Type*} (q : σ) (z : σ → ℂ)
    (j : ℕ) (p : MvPolynomial σ ℂ) :
    coordinateEval q z (iteratedPDerivAt q j p) =
      (derivative^[j]) (coordinateEval q z p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedPDerivAt, coordinateEval_pderiv, ih, Function.iterate_succ_apply']

private theorem coordinateEval_toMvPolynomial {σ : Type*} (q : σ) (z : σ → ℂ)
    (p : ℂ[X]) : coordinateEval q z (p.toMvPolynomial q) = p := by
  classical
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X,
      coordinateEval_C, coordinateEval_X, ite_eq_left]

private theorem coordinateEval_diamondProductAt {σ : Type*} (q : σ) (z : σ → ℂ)
    (g : ℝ[X]) (p : MvPolynomial σ ℂ) :
    coordinateEval q z (diamondProductAt q g p) =
      complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g)
        (coordinateEval q z p) := by
  rw [diamondProductAt, finiteOrderWeylOperator]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    coordinateEval_toMvPolynomial, coordinateEval_iteratedPDerivAt,
    complexificationLinearMap_diamond]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    complexify (C (betaCoeff 1 k) * (X * (X + 1)) ^ k * (derivative^[k]) g) *
      (derivative^[k]) (coordinateEval q z p)) (g.natDegree + 1)

private theorem eval_coordinateEval {σ : Type*} [DecidableEq σ] (q : σ) (z : σ → ℂ)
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

/-- The selected-variable diamond operator sends a stable input to a nonzero polynomial.
No bound on its degree in the selected variable is needed. -/
theorem diamondProductAt_ne_zero {σ : Type*} (q : σ) {g : ℝ[X]} (hg : g ≠ 0)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    diamondProductAt q g p ≠ 0 := by
  classical
  intro he
  let z : σ → ℂ := fun _ => Complex.I
  have hpn : coordinateEval q z p ≠ 0 := by
    intro hz
    have hv := eval_coordinateEval q z p Complex.I
    rw [hz, eval_zero] at hv
    apply hp z (fun _ => by simp [z])
    simpa only [z, Function.update_eq_self] using hv.symm
  have hT : Function.Injective
      (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g) :=
    betaProduct_one_injective hg
  have hne := complexificationLinearMap_ne_zero hT hpn
  have hv := coordinateEval_diamondProductAt q z g p
  rw [he, map_zero] at hv
  exact hne hv.symm

/-- A nonzero interval kernel preserves upper-half-plane stability in any selected variable,
with arbitrary finitely many spectator variables and a nonzero output. -/
theorem MvUpperHalfPlaneStable.diamondProductAt {σ : Type*} [Finite σ]
    (q : σ) {g : ℝ[X]} (hg : IsRealRootedIn (Icc (-1) 0) g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStable (diamondProductAt q g p) :=
  (hp.diamondProductAt_or_zero q hg).resolve_left (diamondProductAt_ne_zero q hg.ne_zero hp)

end

end RealRooted
