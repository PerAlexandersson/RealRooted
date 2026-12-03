module

public import RealRooted.MultivariateStability
public import RealRooted.DerivativeProduct.SelectedVariable
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.RootLocation.Basic
public import RealRooted.MultiplierSequence.Infinite
import RealRooted.DerivativeProduct.SelectedVariableNonzero
import RealRooted.DerivativeProduct.KernelSymbol
import RealRooted.DerivativeProduct.KernelSufficiency
import RealRooted.MultiplierSequence.InvPochhammer
import Mathlib.Tactic

/-!
# Fixed-kernel stability with spectator variables

Every associative quadratic derivative product with nonnegative quadratic coefficient
preserves upper-half-plane stability in a selected variable. The proof uses the stable Weyl
symbol and includes linear and constant weights without approximation.
Source: the unpublished manuscript in RealRooted issue #2369, Theorem 2; Brändén,
*On linear transformations preserving the Pólya frequency property*, Theorem 3.11.
-/

@[expose] public section

noncomputable section

open Polynomial Set

namespace RealRooted

/-- The generalized diamond product in a selected variable, with a fixed real kernel. -/
def betaProductAt {σ : Type*} (q : σ) (β : ℝ) (g : ℝ[X]) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  derivProductAt q (X * (X + 1)) (betaCoeff β) g

/-- The associative derivative product in a selected variable, with a fixed real kernel. -/
def assocProductAt {σ : Type*} (q : σ) (a : ℝ) (w g : ℝ[X]) :
    MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ :=
  derivProductAt q w (assocCoeff a (w.coeff 2)) g

/-- Positive PF multiplier weights and an admissible quadratic kernel preserve stability
with arbitrary finitely many spectator variables. -/
theorem MvUpperHalfPlaneStable.derivProductAt_or_zero {σ : Type*} [Finite σ] (q : σ)
    {γ : ℕ → ℝ} (hγ : IsPFMultiplierSequence γ) (hγpos : ∀ n, 0 < γ n)
    {w : ℝ[X]} (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) {g : ℝ[X]}
    (hg : IsRealRootedIn {r | w.eval r ≤ 0} g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero
      (derivProductAt q w (fun k => γ k / (k.factorial : ℝ)) g p) :=
  DerivativeProduct.finiteOrderWeylOperator_stable q hγ hγpos hw hA hg hp

/-- Every positive generalized-diamond parameter preserves selected-variable stability. -/
theorem MvUpperHalfPlaneStable.betaProductAt_or_zero {σ : Type*} [Finite σ]
    (q : σ) {β : ℝ} (hβ : 0 < β) {g : ℝ[X]}
    (hg : IsRealRootedIn (Icc (-1) 0) g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (betaProductAt q β g p) := by
  have hcoeff : betaCoeff β = fun k =>
      ((ascPochhammer ℝ k).eval β)⁻¹ / (k.factorial : ℝ) := by
    funext k
    rw [betaCoeff, one_div, mul_inv, mul_comm, div_eq_mul_inv]
  rw [betaProductAt, hcoeff]
  exact hp.derivProductAt_or_zero q (isPFMultiplierSequence_inv_ascPochhammer hβ)
    (fun n => inv_pos.mpr (ascPochhammer_pos n β hβ)) natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (by rwa [setOf_eval_X_mul_X_add_one_nonpos])

/-- Every admissible fixed kernel of an associative quadratic derivative product preserves
selected-variable stability, including linear and constant weights. -/
theorem MvUpperHalfPlaneStable.assocProductAt_or_zero {σ : Type*} [Finite σ]
    (q : σ) {a : ℝ} (ha : 0 < a) {w : ℝ[X]} (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) {g : ℝ[X]} (hg : IsRealRootedIn {r | w.eval r ≤ 0} g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStableOrZero (assocProductAt q a w g p) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hcoeff : assocCoeff a (w.coeff 2) =
        fun k => a ^ k * ((1 : ℝ) / (k.factorial : ℝ)) := by
      funext k
      simp [assocCoeff, ← hA0, div_eq_mul_inv]
    rw [assocProductAt, hcoeff, ← derivProductAt_C_mul_weight]
    refine hp.derivProductAt_or_zero q isPFMultiplierSequence_one_sequence
      (fun _ => one_pos) ((natDegree_C_mul_le _ _).trans hw)
      (by rw [coeff_C_mul, ← hA0, mul_zero]) ?_
    refine hg.mono fun r hr => ?_
    simp only [mem_ofPred_eq, eval_mul, eval_C] at hr ⊢
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hr
  · have hAne : w.coeff 2 ≠ 0 := hApos.ne'
    have hβ : 0 < (a * w.coeff 2)⁻¹ := inv_pos.mpr (mul_pos ha hApos)
    have hcoeff : assocCoeff a (w.coeff 2) = fun k => (w.coeff 2)⁻¹ ^ k *
        (((ascPochhammer ℝ k).eval (a * w.coeff 2)⁻¹)⁻¹ / (k.factorial : ℝ)) := by
      funext k
      have h1 := pow_mul_assocCoeff a (w.coeff 2) k
      rw [assocCoeff_one_eq_betaCoeff (mul_pos ha hApos), betaCoeff] at h1
      have hk : w.coeff 2 ^ k ≠ 0 := pow_ne_zero _ hAne
      have h2 : assocCoeff a (w.coeff 2) k =
          (w.coeff 2 ^ k)⁻¹ * (w.coeff 2 ^ k * assocCoeff a (w.coeff 2) k) := by field_simp
      rw [h2, h1, inv_pow, one_div, mul_inv, div_eq_mul_inv,
        mul_comm ((k.factorial : ℝ)⁻¹)]
    rw [assocProductAt, hcoeff, ← derivProductAt_C_mul_weight]
    refine hp.derivProductAt_or_zero q (isPFMultiplierSequence_inv_ascPochhammer hβ)
      (fun n => inv_pos.mpr (ascPochhammer_pos n _ hβ))
      ((natDegree_C_mul_le _ _).trans hw)
      (by rw [coeff_C_mul, inv_mul_cancel₀ hAne]; exact zero_le_one) ?_
    refine hg.mono fun r hr => ?_
    simp only [mem_ofPred_eq, eval_mul, eval_C] at hr ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hApos.le) hr

/-- A nonzero interval kernel sends a stable polynomial to a nonzero stable polynomial
for every positive generalized-diamond parameter. -/
theorem MvUpperHalfPlaneStable.betaProductAt {σ : Type*} [Finite σ]
    (q : σ) {β : ℝ} (hβ : 0 < β) {g : ℝ[X]} (hg : IsRealRootedIn (Icc (-1) 0) g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStable (RealRooted.betaProductAt q β g p) := by
  apply (hp.betaProductAt_or_zero q hβ hg).resolve_left
  exact derivProductAt_ne_zero q natDegree_X_mul_X_add_one_le
    (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one)
    (betaCoeff_zero β) (betaCoeff_nonneg hβ) hg.ne_zero hp

/-- An admissible associative fixed kernel preserves selected-variable stability with a
nonzero output, including constant and linear weights. -/
theorem MvUpperHalfPlaneStable.assocProductAt {σ : Type*} [Finite σ]
    (q : σ) {a : ℝ} (ha : 0 < a) {w : ℝ[X]} (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) {g : ℝ[X]} (hg : IsRealRootedIn {r | w.eval r ≤ 0} g)
    {p : MvPolynomial σ ℂ} (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStable (RealRooted.assocProductAt q a w g p) :=
  (hp.assocProductAt_or_zero q ha hw hA hg).resolve_left
    (derivProductAt_ne_zero q hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA)
      hg.ne_zero hp)

end RealRooted
