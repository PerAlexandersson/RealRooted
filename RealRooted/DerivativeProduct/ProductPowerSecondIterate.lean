module

public import RealRooted.MultivariateStability
public import RealRooted.DerivativeProduct.KernelStability
public import RealRooted.DerivativeProduct.Associative
public import RealRooted.Basic.ProperPosition
public import RealRooted.RootLocation.Basic
import RealRooted.LiebSokalOperator
import RealRooted.DerivativeProduct.ProductPowerCriteria
import RealRooted.DerivativeProduct.KernelInterlacing
import RealRooted.DerivativeProduct.SelectedVariable
import RealRooted.BorceaBranden.Applications.RealUnivariateSymbol
import RealRooted.HermiteBiehler.Basic
import Mathlib.Tactic

/-!
# Stability and interlacing for the second iterate of a product

Let `⋆ = assocProduct a w` be an associative derivative product with `a > 0`, a quadratic weight
`w` with `A = w.coeff 2 ≥ 0`, and let `L_q p = q ⋆ p`.  Theorem 2 of issue #2371 says that, for
`q ≠ 0`, the following are equivalent:

1. `q ⋆ q` is real-rooted;
2. `L_q ^ 2` preserves real-rootedness;
3. `L_q ^ 2` preserves multivariate stability in a selected variable.

Item 2 is `assocProduct_self_splits_iff` in `RealRooted.DerivativeProduct.ProductPowerCriteria`.
Here we add item 3 and the interlacing statements.

* **Associativity in a selected variable** (`assocProductAt_assocProductAt`).  The
  selected-variable operators satisfy `L_f ∘ L_g = L_{f ⋆ g}` on `MvPolynomial σ ℂ`.  Both sides
  agree after specializing the spectator variables, and there they are complexifications of the
  univariate operators.
* **Stability** (`assocProduct_self_splits_iff_stableAt`).  `q ⋆ q` is real-rooted if and only if
  `L_q ^ 2` sends every upper-half-plane stable polynomial, with any finite set of spectator
  variables, to a stable polynomial.  The forward direction uses `L_q ^ 2 = L_{q ⋆ q}` and the
  roots of `q ⋆ q` in `W = {x | w x ≤ 0}`; the converse applies the operator to `1`.
* **Interlacing** (`StrictInterl.assocProduct_sq`, `Interl.assocProduct_sq`,
  `Interl.iterate_assocProduct_sq`).  If `q ⋆ q` is real-rooted, then every power `L_q ^ (2 n)`
  preserves directed weak interlacing, including common and repeated roots.
* **Five equivalent conditions** (`assocProduct_self_splits_tfae`) collecting the above, and the
  parity-subsequence statement for the two-step recurrence `F_{n+2} = L_q ^ 2 F_n`
  (`isRealRootedIn_iterate_assocProduct_sq`).
-/

public section

noncomputable section

open Polynomial Set RealRooted.BorceaBranden

namespace RealRooted

/-! ### Associativity in a selected variable -/

/-- Specialization of all spectator variables: the selected variable becomes `X`. -/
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
    by_cases hi : i = q <;> simp [MvPolynomial.pderiv_X, hi, coordinateEval_X, hp] <;> ring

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

/-- A polynomial is determined by its specializations of the spectator variables. -/
private theorem eq_of_forall_coordinateEval_eq {σ : Type*} (q : σ) {P Q : MvPolynomial σ ℂ}
    (h : ∀ z, coordinateEval q z P = coordinateEval q z Q) : P = Q := by
  classical
  refine MvPolynomial.funext fun z => ?_
  have hz := congrArg (eval (z q)) (h z)
  rwa [eval_coordinateEval, eval_coordinateEval, Function.update_eq_self] at hz

/-- Complexification is compatible with composition. -/
private theorem complexificationLinearMap_apply_apply (T U : ℝ[X] →ₗ[ℝ] ℝ[X]) (p : ℂ[X]) :
    complexificationLinearMap T (complexificationLinearMap U p) =
      complexificationLinearMap (T ∘ₗ U) p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr]
  | monomial n a =>
    simp only [complexificationLinearMap_monomial, ← smul_eq_C_mul, map_smul,
      complexificationLinearMap_complexify, LinearMap.comp_apply]

/-- **Associativity in a selected variable.**  Left multiplication by `f` after left
multiplication by `g` in the coordinate `i` is left multiplication by `f ⋆ g`, with arbitrary
spectator variables. -/
theorem assocProductAt_assocProductAt {σ : Type*} (i : σ) {a : ℝ} (ha : 0 ≤ a) {w : ℝ[X]}
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (f g : ℝ[X]) (p : MvPolynomial σ ℂ) :
    assocProductAt i a w f (assocProductAt i a w g p) =
      assocProductAt i a w (assocProduct a w f g) p := by
  have hL : derivProductLinearMap w (assocCoeff a (w.coeff 2)) f ∘ₗ
      derivProductLinearMap w (assocCoeff a (w.coeff 2)) g =
        derivProductLinearMap w (assocCoeff a (w.coeff 2)) (assocProduct a w f g) :=
    LinearMap.ext fun h => by
      simp only [LinearMap.comp_apply, derivProductLinearMap_apply]
      exact (assocProduct_assoc ha hw hA f g h).symm
  refine eq_of_forall_coordinateEval_eq i fun z => ?_
  simp only [assocProductAt, coordinateEval_derivProductAt, complexificationLinearMap_apply_apply,
    hL]

/-! ### Stability of the second iterate -/

variable {a : ℝ} {w q : ℝ[X]}

/-- If `q ⋆ q` is real-rooted, the second iterate of left multiplication by `q` in a selected
variable preserves upper-half-plane stability, with any finite set of spectator variables. -/
theorem MvUpperHalfPlaneStable.assocProductAt_sq {σ : Type*} [Finite σ] (i : σ) (ha : 0 < a)
    (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2) (hq : q ≠ 0)
    (hs : (assocProduct a w q q).Splits) {p : MvPolynomial σ ℂ}
    (hp : MvUpperHalfPlaneStable p) :
    MvUpperHalfPlaneStable
      (RealRooted.assocProductAt i a w q (RealRooted.assocProductAt i a w q p)) := by
  rw [assocProductAt_assocProductAt i ha.le hw hA]
  exact hp.assocProductAt i ha hw hA (isRealRootedIn_of_splits_assocProduct_self ha hw hA hq hs)

/-- **Theorem 2, (1) iff (3), of issue #2371.**  For `q ≠ 0`, the product `q ⋆ q` is real-rooted if
and only if the second iterate of left multiplication by `q` in a selected variable preserves
upper-half-plane stability for every finite set of spectator variables. -/
theorem assocProduct_self_splits_iff_stableAt (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hq : q ≠ 0) :
    (assocProduct a w q q).Splits ↔
      ∀ (σ : Type) [Finite σ] (i : σ) (p : MvPolynomial σ ℂ), MvUpperHalfPlaneStable p →
        MvUpperHalfPlaneStable (assocProductAt i a w q (assocProductAt i a w q p)) := by
  refine ⟨fun hs σ _ i p hp => hp.assocProductAt_sq i ha hw hA hq hs, fun h => ?_⟩
  have h1 : MvUpperHalfPlaneStable ((complexify 1).toMvPolynomial ()) := by
    simpa [complexify] using (MvUpperHalfPlaneStable.one : MvUpperHalfPlaneStable
      (1 : MvPolynomial Unit ℂ))
  have hout := h Unit () _ h1
  rw [assocProductAt_assocProductAt () ha.le hw hA, assocProductAt, derivProductAt_toMvPolynomial,
    complexificationLinearMap_complexify, derivProductLinearMap_apply,
    derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _)] at hout
  refine IsUpperHalfPlaneStable.splits_complexify fun z hz => ?_
  simpa only [MvPolynomial.eval_toMvPolynomial] using hout (fun _ => z) fun _ => hz

/-! ### Interlacing for even powers -/

/-- If `q ⋆ q` is real-rooted, the second iterate of left multiplication by `q` preserves
directed interlacing. -/
theorem StrictInterl.assocProduct_sq (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hq : q ≠ 0) (hs : (assocProduct a w q q).Splits) {f h : ℝ[X]} (hfh : StrictInterl f h) :
    StrictInterl (assocProduct a w q (assocProduct a w q f))
      (assocProduct a w q (assocProduct a w q h)) := by
  rw [← assocProduct_assoc ha.le hw hA, ← assocProduct_assoc ha.le hw hA]
  exact hfh.assocProduct ha hw hA (isRealRootedIn_of_splits_assocProduct_self ha hw hA hq hs)

/-- If `q ⋆ q` is real-rooted, the second iterate of left multiplication by `q` preserves
zero-aware directed interlacing. -/
theorem Interl.assocProduct_sq (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hq : q ≠ 0) (hs : (assocProduct a w q q).Splits) {f h : ℝ[X]} (hfh : Interl f h) :
    Interl (assocProduct a w q (assocProduct a w q f))
      (assocProduct a w q (assocProduct a w q h)) := by
  rw [← assocProduct_assoc ha.le hw hA, ← assocProduct_assoc ha.le hw hA]
  exact hfh.assocProduct ha hw hA (isRealRootedIn_of_splits_assocProduct_self ha hw hA hq hs)

/-- If `q ⋆ q` is real-rooted, every even power `L_q ^ (2 n)` of left multiplication by `q`
preserves zero-aware directed interlacing. -/
theorem Interl.iterate_assocProduct_sq (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hq : q ≠ 0) (hs : (assocProduct a w q q).Splits) {f h : ℝ[X]}
    (hfh : Interl f h) (n : ℕ) :
    Interl ((fun p => assocProduct a w q (assocProduct a w q p))^[n] f)
      ((fun p => assocProduct a w q (assocProduct a w q p))^[n] h) := by
  induction n with
  | zero => exact hfh
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.assocProduct_sq ha hw hA hq hs

/-- **Parity subsequences of the two-step recurrence.**  If `q ⋆ q` is real-rooted, the
recurrence `F_{n+2} = L_q ^ 2 F_n` keeps every real-rooted initial polynomial real-rooted. -/
theorem isRealRootedIn_iterate_assocProduct_sq (ha : 0 < a) (hw : w.natDegree ≤ 2)
    (hA : 0 ≤ w.coeff 2) (hq : q ≠ 0) (hs : (assocProduct a w q q).Splits) {F : ℝ[X]}
    (hF : IsRealRootedIn univ F) (n : ℕ) :
    IsRealRootedIn univ ((fun p => assocProduct a w q (assocProduct a w q p))^[n] F) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (assocProduct_self_splits_iff ha hw hA hq).mp hs _ ih

/-- **Theorem 2 of issue #2371, five equivalent conditions.**  For `q ≠ 0`, the following are
equivalent: `q ⋆ q` is real-rooted; `L_q ^ 2` preserves real-rootedness; `L_q ^ 2` preserves
selected-variable stability with any finite set of spectators; `L_q ^ 2` preserves directed
interlacing; `L_q ^ 2` preserves zero-aware directed interlacing. -/
theorem assocProduct_self_splits_tfae (ha : 0 < a) (hw : w.natDegree ≤ 2) (hA : 0 ≤ w.coeff 2)
    (hq : q ≠ 0) :
    List.TFAE [(assocProduct a w q q).Splits,
      ∀ p : ℝ[X], IsRealRootedIn univ p →
        IsRealRootedIn univ (assocProduct a w q (assocProduct a w q p)),
      ∀ (σ : Type) [Finite σ] (i : σ) (p : MvPolynomial σ ℂ), MvUpperHalfPlaneStable p →
        MvUpperHalfPlaneStable (assocProductAt i a w q (assocProductAt i a w q p)),
      ∀ f h : ℝ[X], StrictInterl f h → StrictInterl (assocProduct a w q (assocProduct a w q f))
        (assocProduct a w q (assocProduct a w q h)),
      ∀ f h : ℝ[X], Interl f h → Interl (assocProduct a w q (assocProduct a w q f))
        (assocProduct a w q (assocProduct a w q h))] := by
  have h1 : assocProduct a w q 1 = q :=
    derivProduct_one_right_of_zero_eq_one (assocCoeff_zero _ _) q
  have hne : assocProduct a w q q ≠ 0 :=
    derivProduct_ne_zero hw hA (assocCoeff_zero _ _) (assocCoeff_nonneg ha.le hA) hq hq
  tfae_have 1 ↔ 2 := assocProduct_self_splits_iff ha hw hA hq
  tfae_have 1 ↔ 3 := assocProduct_self_splits_iff_stableAt ha hw hA hq
  tfae_have 1 → 4 := fun hs f h hfh => hfh.assocProduct_sq ha hw hA hq hs
  tfae_have 4 → 1 := fun h4 => by
    simpa only [h1] using (h4 1 1 (StrictInterl.refl one_ne_zero Splits.one)).1.2
  tfae_have 1 → 5 := fun hs f h hfh => hfh.assocProduct_sq ha hw hA hq hs
  tfae_have 5 → 1 := fun h5 => by
    have hI := h5 1 1 (Or.inr (Or.inr (StrictInterl.refl one_ne_zero Splits.one)))
    simp only [h1] at hI
    rcases hI with h0 | h0 | hI
    · exact absurd h0 hne
    · exact absurd h0 hne
    · exact hI.1.2
  tfae_finish

end RealRooted
