module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import RealRooted.DerivativeProduct.KernelStability
public import RealRooted.DerivativeProduct.Commuting
import RealRooted.DerivativeProduct.SelectedVariable
import RealRooted.DerivativeProduct.Associative
import RealRooted.DerivativeProduct.Basic
import RealRooted.RootLocation.Basic
public import RealRooted.MultivariateStability
import RealRooted.BorceaBranden.Applications.GeneralDegreeBoxPolarization.Derivative
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
public import RealRooted.HermiteBiehler.Basic
import RealRooted.Mathlib.Algebra.MvPolynomial.PDeriv.ToMvPolynomial
import Mathlib.Tactic

/-!
# Selected-variable stability of commuting quadratic differential operators

The nonscalar normal form `c h + x(x+1) (v *_2 h')` preserves complex upper-half-plane
stability with arbitrary finitely many spectators exactly when `c = 0` and the nonzero
kernel has all roots in `[-1,0]`. Together with `normalForm_tfae`, this supplies the fourth
equivalent condition in RealRooted issue #2377, Theorem 3, from the unpublished manuscript.
-/

@[expose] public section

noncomputable section

open Polynomial Set RealRooted.BorceaBranden

namespace RealRooted.QuadraticDifferential

/-- The selected-variable extension of the unique commuting normal form. -/
def normalFormAt {σ : Type*} (q : σ) (c : ℝ) (v : ℝ[X]) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  (c : ℂ) • LinearMap.id +
    (LinearMap.mulLeft ℂ ((complexify (X * (X + 1))).toMvPolynomial q)) ∘ₗ
      betaProductAt q 2 v ∘ₗ (MvPolynomial.pderiv q).toLinearMap

/-- The normal form acts by differentiation, fixed-kernel multiplication, and multiplication
by the quadratic weight. -/
theorem normalFormAt_apply {σ : Type*} (q : σ) (c : ℝ) (v : ℝ[X])
    (p : MvPolynomial σ ℂ) :
    normalFormAt q c v p = (c : ℂ) • p +
      (complexify (X * (X + 1))).toMvPolynomial q *
        betaProductAt q 2 v (MvPolynomial.pderiv q p) := rfl

/-- The selected-variable normal form restricts to the given real univariate operator. -/
theorem normalFormAt_complexify {σ : Type*} (q : σ) (c : ℝ) (v p : ℝ[X]) :
    normalFormAt q c v ((complexify p).toMvPolynomial q) =
      (complexify (normalForm c v p)).toMvPolynomial q := by
  rw [normalFormAt_apply, MvPolynomial.pderiv_toMvPolynomial, betaProductAt,
    derivProductAt_toMvPolynomial, show (complexify p).derivative = complexify p.derivative from
      (complexify_iterate_derivative 1 p).symm,
    complexificationLinearMap_complexify, normalForm_apply]
  simp only [derivProductLinearMap_apply, betaProduct, complexify, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, map_add, map_mul, Polynomial.toMvPolynomial_C,
    MvPolynomial.smul_eq_C_mul]
  rfl

/-- A passing nonzero normal form preserves stability in any selected variable, allowing
zero outputs and arbitrarily many spectator variables. -/
theorem normalFormAt_stable_or_zero {σ : Type*} [Finite σ] (q : σ) {v : ℝ[X]}
    (hv : IsRealRootedIn (Icc (-1) 0) v) {p : MvPolynomial σ ℂ}
    (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (normalFormAt q 0 v p) := by
  have hw : MvUpperHalfPlaneStable ((complexify (X * (X + 1))).toMvPolynomial q) := by
    intro z hz
    rw [MvPolynomial.eval_toMvPolynomial]
    exact isUpperHalfPlaneStable_complexify_of_splits
      (Splits.X.mul (Splits.of_natDegree_le_one (by compute_degree)))
      (mul_ne_zero X_ne_zero (by simpa only [C_1] using (monic_X_add_C (1 : ℝ)).ne_zero))
      (z q) (hz q)
  rw [normalFormAt_apply, Complex.ofReal_zero, zero_smul, zero_add]
  rcases hp.pderiv_zero_or_of_finite q with hd | hs
  · rw [hd, map_zero, mul_zero]
    exact Or.inl rfl
  · exact MvUpperHalfPlaneStableOrZero.mul (Or.inr hw)
      (hs.betaProductAt_or_zero q (by norm_num) hv)

/-- Preservation of selected-variable stability implies preservation of real-rooted inputs
in every degree. Only the single-variable specialization is needed for this implication. -/
theorem mapsRealRootedIn_of_normalFormAt_stable {c : ℝ} {v : ℝ[X]}
    (h : ∀ (σ : Type) [Finite σ] (q : σ) (p : MvPolynomial σ ℂ),
      MvUpperHalfPlaneStable p → MvUpperHalfPlaneStableOrZero (normalFormAt q c v p))
    (n : ℕ) : MapsRealRootedIn (normalForm c v) n univ univ := by
  intro p _ hp
  have hs : MvUpperHalfPlaneStable ((complexify p).toMvPolynomial ()) := by
    intro z hz
    rw [MvPolynomial.eval_toMvPolynomial]
    exact isUpperHalfPlaneStable_complexify_of_splits hp.splits hp.ne_zero (z ()) (hz ())
  have hout := h Unit () _ hs
  rw [normalFormAt_complexify] at hout
  rcases hout with hz | hs
  · left
    have he : complexify (normalForm c v p) = 0 :=
      Polynomial.toMvPolynomial_injective () (by rw [hz, map_zero])
    exact (Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp he
  · right
    apply IsRealRootedIn.univ_iff.mpr
    have hstable : IsUpperHalfPlaneStable (complexify (normalForm c v p)) := by
      intro z hz
      simpa only [MvPolynomial.eval_toMvPolynomial] using hs (fun _ => z) (fun _ => hz)
    refine ⟨?_, hstable.splits_complexify⟩
    intro he
    have hz := hstable Complex.I (by simp)
    simp only [he, complexify, Polynomial.map_zero, eval_zero, ne_eq, not_true_eq_false] at hz

/-- For nonscalar normal forms, selected-variable complex stability with arbitrary
spectators is equivalent to the vanishing scalar part and the interval kernel criterion. -/
theorem normalFormAt_stable_iff {c : ℝ} {v : ℝ[X]} (hv : v ≠ 0) :
    (∀ (σ : Type) [Finite σ] (q : σ) (p : MvPolynomial σ ℂ),
      MvUpperHalfPlaneStable p → MvUpperHalfPlaneStableOrZero (normalFormAt q c v p)) ↔
      c = 0 ∧ IsRealRootedIn (Icc (-1) 0) v := by
  constructor
  · intro h
    exact ((normalForm_tfae hv).out 1 3).mp (mapsRealRootedIn_of_normalFormAt_stable h)
  · rintro ⟨rfl, hr⟩ σ _ q p hp
    exact normalFormAt_stable_or_zero q hr hp

/-- The four equivalent preservation conditions for every nonscalar commuting normal form. -/
theorem normalForm_stability_tfae {c : ℝ} {v : ℝ[X]} (hv : v ≠ 0) :
    List.TFAE [∀ n, MapsRealRootedIn (normalForm c v) n univ univ,
      MapsRealRootedIn (normalForm c v) 2 univ univ,
      c = 0 ∧ IsRealRootedIn (Icc (-1) 0) v,
      ∀ (σ : Type) [Finite σ] (q : σ) (p : MvPolynomial σ ℂ),
        MvUpperHalfPlaneStable p → MvUpperHalfPlaneStableOrZero (normalFormAt q c v p)] := by
  tfae_have 1 → 2 := fun h => h 2
  tfae_have 2 → 3 := ((normalForm_tfae hv).out 2 3).mp
  tfae_have 3 → 1 := ((normalForm_tfae hv).out 3 1).mp
  tfae_have 3 ↔ 4 := (normalFormAt_stable_iff hv).symm
  tfae_finish

/-- Scalar normal forms, including zero, preserve selected-variable stability. -/
theorem normalFormAt_zero_kernel_stable {σ : Type*} (q : σ) (c : ℝ)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (normalFormAt q c 0 p) := by
  have hz : betaProductAt q 2 0 = 0 := by
    apply LinearMap.ext
    intro P
    simp only [betaProductAt, derivProductAt, finiteOrderWeylOperator,
      LinearMap.coe_mk, AddHom.coe_mk, natDegree_zero, iterate_derivative_zero,
      mul_zero, complexify, Polynomial.map_zero, map_zero,
      zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]
  rw [normalFormAt_apply, hz, LinearMap.zero_apply, mul_zero, add_zero,
    MvPolynomial.smul_eq_C_mul]
  exact MvUpperHalfPlaneStableOrZero.C_mul (Or.inr hp) (c : ℂ)

end RealRooted.QuadraticDifferential
