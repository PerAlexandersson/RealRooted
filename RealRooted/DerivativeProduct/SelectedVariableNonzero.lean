module

import RealRooted.LiebSokalOperator
public import RealRooted.MultivariateStability
public import RealRooted.DerivativeProduct.SelectedVariable
public import RealRooted.DerivativeProduct.Basic
import RealRooted.HermiteBiehler.Basic
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import Mathlib.Tactic

/-!
# Nonvanishing of selected-variable derivative products

Real injectivity passes to complexification and to specializations of spectator variables.
Thus a quadratic derivative product with nonnegative weights and unit constant weight cannot
annihilate a stable polynomial. Source: RealRooted issue #2369, Theorem 2.
-/

@[expose] public section

noncomputable section

open Polynomial RealRooted.BorceaBranden

namespace RealRooted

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

private theorem coordinateEval_derivProductAt {σ : Type*} (q : σ) (z : σ → ℂ)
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

/-- The selected-variable derivative product sends a stable input to a nonzero polynomial.
No bound on its degree in the selected variable is needed. -/
theorem derivProductAt_ne_zero {σ : Type*} (q : σ) {w : ℝ[X]} {c : ℕ → ℝ}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hc0 : c 0 = 1) (hc : ∀ k, 0 ≤ c k)
    {g : ℝ[X]} (hg : g ≠ 0)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    derivProductAt q w c g p ≠ 0 := by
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
      (derivProductLinearMap w c g) :=
    by
      intro f h he
      have hz : derivProductLinearMap w c g (f - h) = 0 := by rw [map_sub, he, sub_self]
      apply sub_eq_zero.mp
      by_contra hn
      exact derivProduct_ne_zero hw hA hc0 hc hg hn hz
  have hne := complexificationLinearMap_ne_zero hT hpn
  have hv := coordinateEval_derivProductAt q z w c g p
  rw [he, map_zero] at hv
  exact hne hv.symm

end RealRooted
