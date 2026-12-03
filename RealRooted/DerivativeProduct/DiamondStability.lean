module

public import RealRooted.MultivariateStability
public import RealRooted.HermiteBiehler.Basic
import RealRooted.DerivativeProduct.SelectedVariable
import RealRooted.DerivativeProduct.SelectedVariableNonzero
import RealRooted.DerivativeProduct.KernelStability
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
    MvUpperHalfPlaneStableOrZero (diamondProductAt q g p) :=
  hp.betaProductAt_or_zero q one_pos hg

/-- Complexification of fixed-kernel diamond multiplication is the same finite derivative
sum, with the kernel coefficients embedded in `ℂ`. -/
theorem complexificationLinearMap_diamond (g : ℝ[X]) (p : ℂ[X]) :
    complexificationLinearMap (derivProductLinearMap (X * (X + 1)) (betaCoeff 1) g) p =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        complexify (C (betaCoeff 1 k) * (X * (X + 1)) ^ k * (derivative^[k]) g) *
          (derivative^[k]) p :=
  complexificationLinearMap_derivProduct _ _ g p

/-- The selected-variable diamond operator sends a stable input to a nonzero polynomial.
No bound on its degree in the selected variable is needed. -/
theorem diamondProductAt_ne_zero {σ : Type*} (q : σ) {g : ℝ[X]} (hg : g ≠ 0)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    diamondProductAt q g p ≠ 0 :=
  derivProductAt_ne_zero q natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero 1) (betaCoeff_nonneg one_pos) hg hp

/-- A nonzero interval kernel preserves upper-half-plane stability in any selected variable,
with arbitrary finitely many spectator variables and a nonzero output. -/
theorem MvUpperHalfPlaneStable.diamondProductAt {σ : Type*} [Finite σ]
    (q : σ) {g : ℝ[X]} (hg : IsRealRootedIn (Icc (-1) 0) g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStable (diamondProductAt q g p) :=
  (hp.diamondProductAt_or_zero q hg).resolve_left (diamondProductAt_ne_zero q hg.ne_zero hp)

end

end RealRooted
