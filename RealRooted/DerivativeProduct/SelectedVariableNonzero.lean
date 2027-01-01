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

public section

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
    simp [hermiteBiehlerPolynomial, complexify, C_mul_monomial, ← map_add,
      mul_comm Complex.I]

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
  rw [show complexificationLinearMap T (hermiteBiehlerPolynomial f h) =
      hermiteBiehlerPolynomial (T f) (T h) by
    simp [hermiteBiehlerPolynomial, ← smul_eq_C_mul, complexificationLinearMap_complexify],
    hermiteBiehlerPolynomial_eq_zero_iff, map_eq_zero_iff T hT, map_eq_zero_iff T hT] at he
  exact hp ((hermiteBiehlerPolynomial_eq_zero_iff _ _).mpr he)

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
  have hpn : coordinateEval q z p ≠ 0 := fun hz ↦ by
    have hv := eval_coordinateEval q z p Complex.I
    rw [hz, eval_zero] at hv
    exact hp z (fun _ => by simp [z]) (by simpa only [z, Function.update_eq_self] using hv.symm)
  have hT : Function.Injective (derivProductLinearMap w c g) :=
    (injective_iff_map_eq_zero _).2 fun f hf ↦ by_contra fun hn ↦
      derivProduct_ne_zero hw hA hc0 hc hg hn hf
  refine complexificationLinearMap_ne_zero hT hpn ?_
  rw [← coordinateEval_derivProductAt q z w c g p, he, map_zero]

end RealRooted
