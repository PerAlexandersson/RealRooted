module

public import RealRooted.FiniteFreeAdditive.Stability
public import RealRooted.HermiteBiehler.StablePencil
public import RealRooted.RootLocation.Basic

import Mathlib.Algebra.Polynomial.Derivation
import RealRooted.BorceaBranden.RealFiniteSymbolSufficiency
import RealRooted.FiniteFreeAdditive.RootWindow
import RealRooted.DerivativeRecurrence.RootWindow
import RealRooted.Gurvits
import RealRooted.Linear
import RealRooted.LiebSokalPointwise
import RealRooted.MultivariateStability.Specialization
import RealRooted.SamePhaseInterlacing

/-!
# Joint stability for finite-free additive convolution

A polynomial `F = ∑ j, F_j(x) y ^ j` in `ℝ[X][X]` is realized as a bivariate polynomial by
`bivariateRealization`. The coefficientwise convolution
`bivariateFiniteFreeAdditiveConvolution D F G = ∑ (F_j ⊞_D G_k) y ^ (j + k)` preserves real
stability (`MvRealStable.bivariateFiniteFreeAdditiveConvolution`). The proof applies the
Borcea--Branden symbol criterion to convolution in `x` by the kernel `G(z, w)`, whose symbol
is `G(x + s, w)` times the spectator factors, and then identifies the two spectators `y` and
`w`. This is the joint-symbol argument of Leake--Ryder, arXiv:1811.06382, Proposition 3.4,
with the library normalization of `⊞_D`.

Consequences, all from issue #2359:

* `MvRealStable.finiteFreeAdditiveJointPencil`: for `f ≼ h` and `p ≼ q`, the joint convolution
  `H₀ + y H₁ + y ^ 2 H₂` of the pencils `h + y f` and `q + y p` is real stable, where
  `H₀ = h ⊞ q`, `H₁ = f ⊞ q + h ⊞ p` and `H₂ = f ⊞ p`.
* `MvRealStable.strictInterl_coeff_succ`: adjacent coefficients of a real stable polynomial
  interlace, `F_{j+1} ≼ F_j`, under positive-leading hypotheses.
* `MvRealStable.four_mul_eval_mul_le_sq` and `finiteFreeAdditiveJointPencil_discrim`: the
  discriminant inequality `4 H₀(x) H₂(x) ≤ H₁(x) ^ 2` for real `x`.
* `finiteFreeAdditiveJointPencil_strictInterl`: `H₂ ≼ H₁` and `H₁ ≼ H₀`.
* `finiteFreeAdditivePencilProduct_strictInterl`: for `r` pencils, the coefficients of the
  joint convolution form a chain `C_{k+1} ≼ C_k`.
* `finiteFreeAdditivePencilProduct_isRealRootedIn`: if both members of the `i`th pair are
  rooted in `[a_i, b_i]`, every `C_k` is rooted in `[∑ a_i, ∑ b_i]`.

Here `f ≼ h` is the library predicate `StrictInterl f h`, whose root inequalities are weak.
-/

@[expose] public section

open Polynomial

namespace RealRooted

noncomputable section

/-- The bivariate realization of `F = ∑ j, F_j(x) y ^ j`, with `x = X 0` and `y = X 1`. -/
def bivariateRealization : ℝ[X][X] →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)).toRingHom
    (MvPolynomial.X 1)

/-- Convolution in the coordinate `q` by the kernel `G(z, w) = ∑ k, G_k(z) w ^ k`, whose
second variable is placed in the coordinate `w`. -/
def finiteFreeAdditiveKernelConvolutionAt {σ : Type*} (D : ℕ) (G : ℝ[X][X]) (q w : σ)
    (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  G.sum fun k g => finiteFreeAdditiveConvolutionAt D g q P * MvPolynomial.X w ^ k

private def kernelDegreeBox {σ : Type*} (D : ℕ) (G : ℝ[X][X]) (q w : σ) (κ : σ → ℕ) :
    MvPolynomial.degreeOfLE σ ℝ κ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ∑ k ∈ G.support, LinearMap.mulRight ℝ (MvPolynomial.X w ^ k) ∘ₗ
    finiteFreeAdditiveConvolutionDegreeBox D (G.coeff k) q κ

private theorem kernelDegreeBox_apply {σ : Type*} (D : ℕ) (G : ℝ[X][X]) (q w : σ)
    (κ : σ → ℕ) (p : MvPolynomial.degreeOfLE σ ℝ κ) :
    kernelDegreeBox D G q w κ p = finiteFreeAdditiveKernelConvolutionAt D G q w p.1 := by
  simp [kernelDegreeBox, finiteFreeAdditiveKernelConvolutionAt, Polynomial.sum_def,
    finiteFreeAdditiveConvolutionDegreeBox]

private theorem algebraicSymbol_mulRight_comp {σ τ : Type*} [Fintype σ] (κ : σ → ℕ)
    (c : MvPolynomial τ ℝ) (T : MvPolynomial.degreeOfLE σ ℝ κ →ₗ[ℝ] MvPolynomial τ ℝ) :
    MvPolynomial.algebraicSymbol κ (LinearMap.mulRight ℝ c ∘ₗ T) =
      MvPolynomial.algebraicSymbol κ T * MvPolynomial.rename Sum.inl c := by
  simp only [MvPolynomial.algebraicSymbol_eq_sum, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulRight_apply, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem algebraicSymbol_finset_sum {σ τ ι : Type*} [Fintype σ] (κ : σ → ℕ)
    (s : Finset ι) (T : ι → MvPolynomial.degreeOfLE σ ℝ κ →ₗ[ℝ] MvPolynomial τ ℝ) :
    MvPolynomial.algebraicSymbol κ (∑ i ∈ s, T i) =
      ∑ i ∈ s, MvPolynomial.algebraicSymbol κ (T i) :=
  map_sum (AddMonoidHom.mk' (MvPolynomial.algebraicSymbol κ)
    (MvPolynomial.algebraicSymbol_add κ)) T s

/-- The kernel factor `G(x_q + y_q, x_w)` of the algebraic symbol. -/
private def kernelSymbolFactor {σ : Type*} (G : ℝ[X][X]) (q w : σ) :
    MvPolynomial (σ ⊕ σ) ℝ :=
  MvPolynomial.aeval
    ![MvPolynomial.X (Sum.inl q) + MvPolynomial.X (Sum.inr q), MvPolynomial.X (Sum.inl w)]
    (bivariateRealization G)

private theorem kernelSymbolFactor_eq_sum {σ : Type*} (G : ℝ[X][X]) (q w : σ) :
    kernelSymbolFactor G q w =
      ∑ k ∈ G.support, finiteFreeAdditiveConvolutionSymbol (G.coeff k) q *
        MvPolynomial.X (Sum.inl w) ^ k := by
  rw [kernelSymbolFactor, bivariateRealization, Polynomial.coe_eval₂RingHom]
  erw [Polynomial.hom_eval₂]
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  change MvPolynomial.aeval _ (Polynomial.aeval _ (G.coeff k)) * MvPolynomial.aeval _ _ ^ k = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp [finiteFreeAdditiveConvolutionSymbol, Polynomial.aeval_def]

private theorem kernelSymbolFactor_realStable {σ : Type*} {G : ℝ[X][X]}
    (hG : MvRealStable (bivariateRealization G)) (q w : σ) :
    MvRealStable (kernelSymbolFactor G q w) := by
  intro z hz
  have h := hG (fun i => MvPolynomial.eval z (complexifyMv
    (![MvPolynomial.X (Sum.inl q) + MvPolynomial.X (Sum.inr q),
      MvPolynomial.X (Sum.inl w)] i))) (by
    intro i
    fin_cases i
    · simpa [complexifyMv] using add_pos (hz (Sum.inl q)) (hz (Sum.inr q))
    · simpa [complexifyMv] using hz (Sum.inl w))
  rw [kernelSymbolFactor, complexifyMv, MvPolynomial.eval_map, MvPolynomial.aeval_eq_bind₁,
    ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁]
  simpa [complexifyMv, MvPolynomial.eval_map] using h

private theorem algebraicSymbol_kernelDegreeBox {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q w : σ) (D : ℕ) {G : ℝ[X][X]} (hG : ∀ k, (G.coeff k).natDegree ≤ D)
    (κ : σ → ℕ) (hκ : κ q = D) :
    MvPolynomial.algebraicSymbol κ (kernelDegreeBox D G q w κ) =
      kernelSymbolFactor G q w * ∏ i ∈ Finset.univ.erase q,
          (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)) ^ κ i := by
  rw [kernelDegreeBox, algebraicSymbol_finset_sum, kernelSymbolFactor_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [algebraicSymbol_mulRight_comp,
    algebraicSymbol_finiteFreeAdditiveConvolutionDegreeBox q D (hG k) κ hκ]
  simp only [map_pow, MvPolynomial.rename_X]
  ring

private theorem mvRealStable_pow {σ : Type*} {P : MvPolynomial σ ℝ}
    (hP : MvRealStable P) (n : ℕ) : MvRealStable (P ^ n) := by
  induction n with
  | zero => simpa using (MvRealStable.one (sigma := σ))
  | succ n ih =>
      rw [pow_succ]
      exact ih.mul hP

/-- Convolution in a selected coordinate by a kernel `G(z, w)` that is real stable as a
bivariate polynomial preserves real stability. The kernel variable `w` is placed in another
coordinate; spectator degrees are unrestricted and the output may be zero. -/
theorem finiteFreeAdditiveKernelConvolutionAt_realStableOrZero
    {σ : Type*} [Finite σ] (q w : σ) (D : ℕ) {G : ℝ[X][X]}
    (hG : MvRealStable (bivariateRealization G)) (hGdeg : ∀ k, (G.coeff k).natDegree ≤ D)
    {P : MvPolynomial σ ℝ} (hPq : P.degreeOf q ≤ D) (hP : MvRealStable P) :
    MvRealStableOrZero (finiteFreeAdditiveKernelConvolutionAt D G q w P) := by
  classical
  let _ := Fintype.ofFinite σ
  let κ : σ → ℕ := fun i => if i = q then D else P.degreeOf i
  have hbox : P ∈ MvPolynomial.degreeOfLE σ ℝ κ := by
    rw [MvPolynomial.mem_degreeOfLE_iff_degreeOf]
    intro i
    by_cases hi : i = q <;> simp_all [κ]
  have hpres : BorceaBranden.PreservesRealStabilityOnDegreeBox κ
      (kernelDegreeBox D G q w κ) := by
    apply BorceaBranden.preservesRealStabilityOnDegreeBox_of_algebraicSymbol_realStable
    rw [algebraicSymbol_kernelDegreeBox q w D hGdeg κ (by simp [κ])]
    exact (kernelSymbolFactor_realStable hG q w).mul (MvRealStable.finset_prod _ _ fun i _ =>
      mvRealStable_pow (MvRealStable.X_add_X _ _) _)
  have h := hpres ⟨P, hbox⟩ hP
  rwa [kernelDegreeBox_apply] at h

/-! ### Coefficientwise convolution of bivariate polynomials -/

/-- Coefficientwise finite-free additive convolution of `F = ∑ j, F_j(x) y ^ j` and
`G = ∑ k, G_k(x) y ^ k`: the coefficient of `y ^ n` is `∑_{j + k = n} F_j ⊞_D G_k`. -/
def bivariateFiniteFreeAdditiveConvolution (D : ℕ) (F G : ℝ[X][X]) : ℝ[X][X] :=
  F.sum fun j a => G.sum fun k b => monomial (j + k) (finiteFreeAdditiveConvolution D a b)

private theorem iteratedPDerivAt_aeval_X {σ : Type*} (q : σ) (n : ℕ) (a : ℝ[X]) :
    iteratedPDerivAt q n (Polynomial.aeval (MvPolynomial.X q : MvPolynomial σ ℝ) a) =
      Polynomial.aeval (MvPolynomial.X q) (derivative^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedPDerivAt, ih, Function.iterate_succ_apply', Derivation.comp_aeval_eq,
      MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one]

private theorem pderiv_aeval_X_of_ne {σ : Type*} {i q : σ} (h : i ≠ q) (a : ℝ[X]) :
    MvPolynomial.pderiv i (Polynomial.aeval (MvPolynomial.X q : MvPolynomial σ ℝ) a) = 0 := by
  rw [Derivation.comp_aeval_eq, MvPolynomial.pderiv_X_of_ne h.symm, smul_zero]

private theorem finiteFreeAdditiveConvolutionAt_aeval_mul {σ : Type*} (D : ℕ) (g : ℝ[X])
    (q : σ) {a : ℝ[X]} (ha : a.natDegree ≤ D) {R : MvPolynomial σ ℝ}
    (hR : MvPolynomial.pderiv q R = 0) :
    finiteFreeAdditiveConvolutionAt D g q (Polynomial.aeval (MvPolynomial.X q) a * R) =
      Polynomial.aeval (MvPolynomial.X q) (finiteFreeAdditiveConvolution D a g) * R := by
  rw [finiteFreeAdditiveConvolution_comm,
    finiteFreeAdditiveConvolution_eq_sum_iterate_derivative D g ha, map_sum, Finset.sum_mul,
    finiteFreeAdditiveConvolutionAt, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedPDerivAt_mul_of_pderiv_zero _ _ _ _ hR, iteratedPDerivAt_aeval_X]
  simp [MvPolynomial.algebraMap_eq, mul_assoc]

private theorem finiteFreeAdditiveConvolutionAt_sum {σ ι : Type*} (D : ℕ) (g : ℝ[X]) (q : σ)
    (s : Finset ι) (P : ι → MvPolynomial σ ℝ) :
    finiteFreeAdditiveConvolutionAt D g q (∑ i ∈ s, P i) =
      ∑ i ∈ s, finiteFreeAdditiveConvolutionAt D g q (P i) := by
  simp only [finiteFreeAdditiveConvolutionAt, ← iteratedPDerivAt_eq_pow, map_sum,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem bivariateRealization_eq_sum (F : ℝ[X][X]) :
    bivariateRealization F = ∑ j ∈ F.support,
      Polynomial.aeval (MvPolynomial.X 0) (F.coeff j) * MvPolynomial.X 1 ^ j := by
  rw [bivariateRealization, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def]
  rfl

private theorem rename_aeval_X {σ τ : Type*} (f : σ → τ) (i : σ) (a : ℝ[X]) :
    MvPolynomial.rename f (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ ℝ) a) =
      Polynomial.aeval (MvPolynomial.X (f i)) a := by
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]

private theorem rename_kernelConvolution_eq {D : ℕ} {F : ℝ[X][X]}
    (hF : ∀ j, (F.coeff j).natDegree ≤ D) (G : ℝ[X][X]) :
    MvPolynomial.rename (fun o : Option (Fin 2) => o.elim 1 id)
        (finiteFreeAdditiveKernelConvolutionAt D G (some 0) none
          (MvPolynomial.rename some (bivariateRealization F))) =
      bivariateRealization (bivariateFiniteFreeAdditiveConvolution D F G) := by
  have hR (j : ℕ) : MvPolynomial.pderiv (some 0)
      (MvPolynomial.X (some 1) ^ j : MvPolynomial (Option (Fin 2)) ℝ) = 0 := by
    simp [MvPolynomial.pderiv_X_of_ne (show (some 1 : Option (Fin 2)) ≠ some 0 by decide)]
  rw [bivariateRealization_eq_sum, map_sum, finiteFreeAdditiveKernelConvolutionAt,
    Polynomial.sum_def, bivariateFiniteFreeAdditiveConvolution, Polynomial.sum_def, map_sum]
  simp only [Polynomial.sum_def, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.rename_X, rename_aeval_X,
    finiteFreeAdditiveConvolutionAt_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finiteFreeAdditiveConvolutionAt_aeval_mul D _ _ (hF j) (hR j)]
  simp [bivariateRealization, pow_add, mul_assoc]

private theorem degreeOf_aeval_X_le (a : ℝ[X]) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) a).degreeOf 0 ≤
      a.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans
    ((MvPolynomial.degreeOf_pow_le _ _ _).trans ?_)
  rw [MvPolynomial.degreeOf_X]
  simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

/-- The `x`-degree of a bivariate realization is bounded by the degrees of its coefficients. -/
theorem degreeOf_bivariateRealization_le {D : ℕ} {F : ℝ[X][X]}
    (hF : ∀ j, (F.coeff j).natDegree ≤ D) :
    (bivariateRealization F).degreeOf 0 ≤ D := by
  rw [bivariateRealization_eq_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_X_pow_of_ne _ (by decide), add_zero]
  exact (degreeOf_aeval_X_le _).trans (hF j)

/-- **Joint stability of finite-free additive convolution.** If `F(x, y)` and `G(x, y)` are
real stable and all their `y`-coefficients have degree at most `D`, then the coefficientwise
convolution `∑ (F_j ⊞_D G_k) y ^ (j + k)` is real stable or zero. This is the joint symbol
argument of Leake--Ryder, arXiv:1811.06382, Proposition 3.4, with the spectator `y` shared. -/
theorem MvRealStable.bivariateFiniteFreeAdditiveConvolution {D : ℕ} {F G : ℝ[X][X]}
    (hF : MvRealStable (bivariateRealization F)) (hG : MvRealStable (bivariateRealization G))
    (hFdeg : ∀ j, (F.coeff j).natDegree ≤ D) (hGdeg : ∀ k, (G.coeff k).natDegree ≤ D) :
    MvRealStableOrZero
      (bivariateRealization (bivariateFiniteFreeAdditiveConvolution D F G)) := by
  rw [← rename_kernelConvolution_eq hFdeg G]
  refine (finiteFreeAdditiveKernelConvolutionAt_realStableOrZero (some 0) none D hG hGdeg
    ?_ (hF.rename some)).rename _
  rw [MvPolynomial.degreeOf_rename_of_injective (Option.some_injective _)]
  exact degreeOf_bivariateRealization_le hFdeg

/-! ### Bilinearity and the two-pencil expansion -/

private theorem conv_zero_left (D : ℕ) (b : ℝ[X]) :
    finiteFreeAdditiveConvolution D 0 b = 0 := by
  simpa using finiteFreeAdditiveConvolution_C_left D 0 b

private theorem conv_zero_right (D : ℕ) (a : ℝ[X]) :
    finiteFreeAdditiveConvolution D a 0 = 0 := by
  rw [finiteFreeAdditiveConvolution_comm, conv_zero_left]

private theorem conv_add_right (D : ℕ) (a b c : ℝ[X]) :
    finiteFreeAdditiveConvolution D a (b + c) =
      finiteFreeAdditiveConvolution D a b + finiteFreeAdditiveConvolution D a c := by
  rw [finiteFreeAdditiveConvolution_comm, finiteFreeAdditiveConvolution_add_left,
    finiteFreeAdditiveConvolution_comm D b, finiteFreeAdditiveConvolution_comm D c]

/-- The coefficientwise convolution is additive in its first argument. -/
theorem bivariateFiniteFreeAdditiveConvolution_add_left (D : ℕ) (F₁ F₂ G : ℝ[X][X]) :
    bivariateFiniteFreeAdditiveConvolution D (F₁ + F₂) G =
      bivariateFiniteFreeAdditiveConvolution D F₁ G +
        bivariateFiniteFreeAdditiveConvolution D F₂ G := by
  refine Polynomial.sum_add_index _ _ _ (fun j => by simp [conv_zero_left, Polynomial.sum_def])
    fun j a b => ?_
  simp only [finiteFreeAdditiveConvolution_add_left, map_add, Polynomial.sum_add]

/-- The coefficientwise convolution is additive in its second argument. -/
theorem bivariateFiniteFreeAdditiveConvolution_add_right (D : ℕ) (F G₁ G₂ : ℝ[X][X]) :
    bivariateFiniteFreeAdditiveConvolution D F (G₁ + G₂) =
      bivariateFiniteFreeAdditiveConvolution D F G₁ +
        bivariateFiniteFreeAdditiveConvolution D F G₂ := by
  unfold bivariateFiniteFreeAdditiveConvolution
  rw [← Polynomial.sum_add]
  congr 1
  funext j a
  exact Polynomial.sum_add_index _ _ _ (fun k => by simp [conv_zero_right])
    fun k b c => by simp only [conv_add_right, map_add]

/-- Coefficientwise convolution of two monomials in `y`. -/
theorem bivariateFiniteFreeAdditiveConvolution_monomial (D i j : ℕ) (a b : ℝ[X]) :
    bivariateFiniteFreeAdditiveConvolution D (monomial i a) (monomial j b) =
      monomial (i + j) (finiteFreeAdditiveConvolution D a b) := by
  unfold bivariateFiniteFreeAdditiveConvolution
  rw [Polynomial.sum_monomial_index _ _ (by simp [conv_zero_left, Polynomial.sum_def]),
    Polynomial.sum_monomial_index _ _ (by simp [conv_zero_right])]

/-- The joint convolution of the pencils `h + y f` and `q + y p` is
`H₀ + y H₁ + y ^ 2 H₂` with `H₀ = h ⊞ q`, `H₁ = f ⊞ q + h ⊞ p` and `H₂ = f ⊞ p`. -/
theorem bivariateFiniteFreeAdditiveConvolution_pencil (D : ℕ) (h f q p : ℝ[X]) :
    bivariateFiniteFreeAdditiveConvolution D (C h + C f * X) (C q + C p * X) =
      C (finiteFreeAdditiveConvolution D h q) +
        C (finiteFreeAdditiveConvolution D f q + finiteFreeAdditiveConvolution D h p) * X +
          C (finiteFreeAdditiveConvolution D f p) * X ^ 2 := by
  have e (a b : ℝ[X]) : C a + C b * X = monomial 0 a + monomial 1 b := by
    rw [monomial_zero_left, C_mul_X_eq_monomial]
  rw [e, e, bivariateFiniteFreeAdditiveConvolution_add_left,
    bivariateFiniteFreeAdditiveConvolution_add_right,
    bivariateFiniteFreeAdditiveConvolution_add_right]
  rw [bivariateFiniteFreeAdditiveConvolution_monomial,
    bivariateFiniteFreeAdditiveConvolution_monomial,
    bivariateFiniteFreeAdditiveConvolution_monomial,
    bivariateFiniteFreeAdditiveConvolution_monomial]
  simp only [← C_mul_X_pow_eq_monomial, map_add]
  ring

/-! ### Evaluation of bivariate realizations -/

/-- Complex evaluation of a bivariate realization. -/
theorem eval_complexifyMv_bivariateRealization (F : ℝ[X][X]) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (complexifyMv (bivariateRealization F)) =
      F.eval₂ (Polynomial.aeval (z 0)).toRingHom (z 1) := by
  rw [complexifyMv, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, bivariateRealization,
    Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  · refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [Polynomial.aeval_def]
  · simp

/-- Real evaluation of a bivariate realization. -/
theorem eval_bivariateRealization (F : ℝ[X][X]) (z : Fin 2 → ℝ) :
    MvPolynomial.eval z (bivariateRealization F) =
      F.eval₂ (Polynomial.evalRingHom (z 0)) (z 1) := by
  rw [bivariateRealization, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  · refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp [Polynomial.aeval_def]
  · simp

/-- The bivariate realization is injective. -/
theorem bivariateRealization_injective : Function.Injective bivariateRealization := by
  refine (injective_iff_map_eq_zero _).mpr fun F hF => ?_
  have hj (j : ℕ) : F.coeff j = 0 := Polynomial.funext fun x => by
    have hmap : F.map (Polynomial.evalRingHom x) = 0 := Polynomial.funext fun y => by
      simpa [eval_bivariateRealization, Polynomial.eval_map] using
        congrArg (MvPolynomial.eval ![x, y]) hF
    simpa using congrArg (fun G => G.coeff j) hmap
  ext j n
  simp [hj]

private theorem complexify_eval_eq_aeval (p : ℝ[X]) (z : ℂ) :
    (complexify p).eval z = Polynomial.aeval z p := by
  simp only [complexify, Polynomial.eval_map, Polynomial.aeval_def]
  rfl

/-- The bivariate realization of the pencil `h + y f` is real stable exactly when the pencil is
upper-half-plane stable. -/
theorem mvRealStable_bivariateRealization_pencil_iff {h f : ℝ[X]} :
    MvRealStable (bivariateRealization (C h + C f * X)) ↔ IsUpperHalfPlaneStablePencil h f := by
  constructor
  · intro hs z w hz hw
    have := hs ![z, w] (by
      intro i
      fin_cases i
      · simpa using hz
      · simpa using hw)
    rw [eval_complexifyMv_bivariateRealization] at this
    simpa [complexify_eval_eq_aeval, mul_comm w] using this
  · intro hs z hz
    rw [eval_complexifyMv_bivariateRealization]
    simpa [complexify_eval_eq_aeval, mul_comm (z 1)] using hs (z 0) (z 1) (hz 0) (hz 1)

/-! ### The joint stable pencil -/

private theorem natDegree_coeff_pencil_le {D : ℕ} {h f : ℝ[X]} (hh : h.natDegree ≤ D)
    (hf : f.natDegree ≤ D) (j : ℕ) : ((C h + C f * X).coeff j).natDegree ≤ D := by
  rcases j with _ | _ | j <;> simp [coeff_C, hh, hf]

private theorem mvRealStable_pencil {h f : ℝ[X]} (hfh : StrictInterl f h)
    (hh : HasPosLeadingCoeff h) (hf : HasPosLeadingCoeff f) :
    MvRealStable (bivariateRealization (C h + C f * X)) :=
  mvRealStable_bivariateRealization_pencil_iff.mpr
    (isUpperHalfPlaneStablePencil_of_strictInterl hh hf hfh)

/-- **Joint stable pencil** (issue #2359). Let `f ≼ h` and `p ≼ q` be pairs of
positive-leading polynomials of degree at most `D`, with `deg q = D`. Then
`H₀ + y H₁ + y ^ 2 H₂` is real stable, where `H₀ = h ⊞_D q`, `H₁ = f ⊞_D q + h ⊞_D p` and
`H₂ = f ⊞_D p`. It is the joint convolution of the stable pencils `h + y f` and `q + y p`. -/
theorem MvRealStable.finiteFreeAdditiveJointPencil {D : ℕ} {f h p q : ℝ[X]}
    (hfh : StrictInterl f h) (hpq : StrictInterl p q)
    (hf : HasPosLeadingCoeff f) (hh : HasPosLeadingCoeff h)
    (hp : HasPosLeadingCoeff p) (hq : HasPosLeadingCoeff q)
    (hfdeg : f.natDegree ≤ D) (hhdeg : h.natDegree ≤ D) (hpdeg : p.natDegree ≤ D)
    (hqdeg : q.natDegree = D) :
    MvRealStable (bivariateRealization
      (C (finiteFreeAdditiveConvolution D h q) +
        C (finiteFreeAdditiveConvolution D f q + finiteFreeAdditiveConvolution D h p) *
          Polynomial.X + C (finiteFreeAdditiveConvolution D f p) * Polynomial.X ^ 2)) := by
  rw [← bivariateFiniteFreeAdditiveConvolution_pencil]
  rcases MvRealStable.bivariateFiniteFreeAdditiveConvolution (mvRealStable_pencil hfh hh hf)
      (mvRealStable_pencil hpq hq hp) (natDegree_coeff_pencil_le hhdeg hfdeg)
      (natDegree_coeff_pencil_le hqdeg.le hpdeg) with h0 | hs
  · exfalso
    have h0' := congrArg (fun F => F.coeff 0)
      ((map_eq_zero_iff _ bivariateRealization_injective).mp h0)
    simp only [bivariateFiniteFreeAdditiveConvolution_pencil, coeff_add, coeff_C_zero,
      coeff_C_mul_X, coeff_C_mul_X_pow, coeff_zero] at h0'
    exact finiteFreeAdditiveConvolution_ne_zero_right hhdeg hh.ne_zero hq.ne_zero hqdeg
      (by simpa using h0')
  · exact hs

/-! ### Adjacent coefficients of a stable polynomial -/

private theorem pderiv_one_bivariateRealization (F : ℝ[X][X]) :
    MvPolynomial.pderiv 1 (bivariateRealization F) = bivariateRealization (derivative F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [map_add, map_add, hF, hG, derivative_add, map_add]
  | monomial n a =>
    rw [derivative_monomial]
    simp [bivariateRealization, pderiv_aeval_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring

private theorem mvRealStableOrZero_iterate_derivative {F : ℝ[X][X]}
    (hF : MvRealStableOrZero (bivariateRealization F)) (j : ℕ) :
    MvRealStableOrZero (bivariateRealization (derivative^[j] F)) := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← pderiv_one_bivariateRealization]
    exact ih.pderiv_of_finite 1

private theorem eval_map_bivariateRealization (F : ℝ[X][X]) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom (bivariateRealization F)) =
      F.eval₂ (Polynomial.aeval (z 0)).toRingHom (z 1) :=
  eval_complexifyMv_bivariateRealization F z

private theorem eval_specializedPencil (E : ℝ[X][X]) (v : Option (Fin 2) → ℂ) :
    MvPolynomial.eval v (complexifyMv (MvPolynomial.specializeAt (some 1) 0
      (MvPolynomial.rename some (bivariateRealization E) + MvPolynomial.X none *
        MvPolynomial.rename some
          (directionalPDeriv (Pi.single 1 1) (bivariateRealization E))))) =
      Polynomial.aeval (v (some 0)) (E.coeff 0) +
        v none * Polynomial.aeval (v (some 0)) (E.coeff 1) := by
  have hdir : directionalPDeriv (Pi.single 1 1) (bivariateRealization E) =
      bivariateRealization (derivative E) := by
    simp [directionalPDeriv, Fin.sum_univ_two, pderiv_one_bivariateRealization]
  rw [hdir, complexifyMv_specializeAt, MvPolynomial.eval_specializeAt]
  simp only [complexifyMv, map_add, map_mul, MvPolynomial.map_rename, MvPolynomial.map_X,
    MvPolynomial.eval_X, MvPolynomial.eval_rename, eval_map_bivariateRealization]
  simp [Polynomial.eval₂_at_zero, coeff_derivative]

/-- **Adjacent coefficients of a stable polynomial interlace.** If `F = ∑ j, F_j(x) y ^ j` is
real stable and `F_j`, `F_{j+1}` have positive leading coefficients, then `F_{j+1} ≼ F_j`.
The proof applies the directional-derivative pencil to `∂_y^j F` and specializes `y = 0`
(compare Zhang--Zhang, arXiv:1807.00984, proof of Theorem 2.3). -/
theorem MvRealStable.strictInterl_coeff_succ {F : ℝ[X][X]}
    (hF : MvRealStable (bivariateRealization F)) (j : ℕ)
    (hj : HasPosLeadingCoeff (F.coeff j)) (hj1 : HasPosLeadingCoeff (F.coeff (j + 1))) :
    StrictInterl (F.coeff (j + 1)) (F.coeff j) := by
  set E := derivative^[j] F with hEdef
  have hE0 : E.coeff 0 = C (j.factorial : ℝ) * F.coeff j := by
    simp [hEdef, coeff_iterate_derivative, Nat.descFactorial_self, nsmul_eq_mul]
  have hE1 : E.coeff 1 = C ((j + 1).factorial : ℝ) * F.coeff (j + 1) := by
    have hd : (j + 1).descFactorial j = (j + 1).factorial := by
      simpa using Nat.factorial_mul_descFactorial (show j ≤ j + 1 by lia)
    simp [hEdef, coeff_iterate_derivative, nsmul_eq_mul, add_comm 1 j, hd]
  have hEs : MvRealStable (bivariateRealization E) := by
    refine (mvRealStableOrZero_iterate_derivative hF.orZero j).resolve_left fun h0 => ?_
    have h0' := congrArg (fun G => G.coeff 0)
      ((map_eq_zero_iff _ bivariateRealization_injective).mp h0)
    change E.coeff 0 = 0 at h0'
    rw [hE0] at h0'
    exact hj.ne_zero (by simpa [(Nat.factorial_pos j).ne'] using h0')
  have hspec := (hEs.directionalPDeriv_pencil (Pi.single 1 1) (fun i => by
    by_cases hi : i = 1 <;> simp [hi])).specializeAt_zero_or_general (some 1) 0
  set c : ℝ := j + 1 with hc
  have hcpos : 0 < c := by positivity
  have hcoeff (z w : ℂ) : Polynomial.aeval z (E.coeff 0) + w / (c : ℂ) *
      Polynomial.aeval z (E.coeff 1) = (j.factorial : ℂ) *
        ((complexify (F.coeff j)).eval z + w * (complexify (F.coeff (j + 1))).eval z) := by
    rw [hE0, hE1]
    simp only [map_mul, Polynomial.aeval_C, complexify_eval_eq_aeval, Nat.factorial_succ, hc]
    push_cast
    field_simp
  have hs := hspec.resolve_left fun h0 => hj.ne_zero (Polynomial.funext fun x => by
    have hv := eval_specializedPencil E (fun o => o.elim 0 fun _ => (x : ℂ))
    rw [h0] at hv
    simp only [Option.elim, complexifyMv, map_zero, zero_mul, add_zero] at hv
    rw [hE0, map_mul, Polynomial.aeval_C, show (x : ℂ) = algebraMap ℝ ℂ x from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, ← map_mul] at hv
    simpa [(Nat.factorial_pos j).ne'] using hv.symm)
  have key : IsUpperHalfPlaneStablePencil (F.coeff j) (F.coeff (j + 1)) := by
    intro z w hz hw hzero
    have hv := eval_specializedPencil E (fun o => o.elim (w / (c : ℂ)) fun _ => z)
    simp only [Option.elim] at hv
    rw [hcoeff, hzero, mul_zero] at hv
    refine hs _ (fun o => ?_) hv
    rcases o with _ | i
    · simpa [Complex.div_ofReal_im] using div_pos hw hcpos
    · simpa using hz
  exact strictInterl_of_upperHalfPlaneStable_hermiteBiehler hj hj1 key.hermiteBiehler

/-! ### The discriminant inequality -/

private theorem quadratic_root_upperHalfPlane {a b c : ℝ} (h : b ^ 2 < 4 * a * c) :
    ∃ t : ℂ, 0 < t.im ∧ (c : ℂ) + b * t + a * t ^ 2 = 0 := by
  have ha : a ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg b]
  set s := Real.sqrt (4 * a * c - b ^ 2)
  have hs : s ^ 2 = 4 * a * c - b ^ 2 := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set u := s / (2 * |a|)
  set p := -b / (2 * a)
  have hu : 0 < u := div_pos hspos (by positivity)
  have hu2 : a * u ^ 2 = (4 * a * c - b ^ 2) / (4 * a) := by
    rw [div_pow, mul_pow, sq_abs, hs]
    field_simp
    ring
  have h1 : c + b * p + a * p ^ 2 - a * u ^ 2 = 0 := by
    rw [hu2, show p = -b / (2 * a) from rfl]
    field_simp
    ring
  have h2 : b * u + 2 * a * p * u = 0 := by
    rw [show p = -b / (2 * a) from rfl]
    field_simp
    ring
  refine ⟨p + u * Complex.I, by simpa using hu, ?_⟩
  have h1' : ((c + b * p + a * p ^ 2 - a * u ^ 2 : ℝ) : ℂ) = 0 := by rw [h1]; simp
  have h2' : ((b * u + 2 * a * p * u : ℝ) : ℂ) = 0 := by rw [h2]; simp
  push_cast at h1' h2'
  linear_combination h1' + Complex.I * h2' + ((a : ℂ) * u ^ 2) * Complex.I_sq

private theorem aeval_ofReal (p : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) :=
  Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x p

/-- **Discriminant inequality.** If `A + y B + y ^ 2 E` is real stable, then
`4 A(x) E(x) ≤ B(x) ^ 2` for every real `x`: the specialization at `x` is a real-rooted quadratic
in `y`, a degree drop, or zero. -/
theorem MvRealStable.four_mul_eval_mul_le_sq {A B E : ℝ[X]}
    (hF : MvRealStable (bivariateRealization
      (C A + C B * Polynomial.X + C E * Polynomial.X ^ 2))) (x : ℝ) :
    4 * A.eval x * E.eval x ≤ B.eval x ^ 2 := by
  by_contra hlt
  push Not at hlt
  rcases hF.specializeAt_zero_or_general 0 x with h0 | hs
  · have h := congrArg (MvPolynomial.eval ![0, 0]) h0
    rw [MvPolynomial.eval_specializeAt, eval_bivariateRealization] at h
    have hA : A.eval x = 0 := by simpa using h
    rw [hA] at hlt
    nlinarith [sq_nonneg (B.eval x)]
  · obtain ⟨t, ht, hroot⟩ := quadratic_root_upperHalfPlane
      (show B.eval x ^ 2 < 4 * E.eval x * A.eval x by linarith)
    refine hs ![Complex.I, t] (fun i => by fin_cases i <;> simp [ht]) ?_
    rw [complexifyMv_specializeAt, MvPolynomial.eval_specializeAt,
      eval_complexifyMv_bivariateRealization]
    simpa [aeval_ofReal] using hroot

/-! ### Consequences for two pencils -/

/-- Convolution of a positive-leading polynomial of degree at most `D` with a
positive-leading polynomial of exact degree `D` has positive leading coefficient. -/
theorem hasPosLeadingCoeff_finiteFreeAdditiveConvolution {D : ℕ} {f g : ℝ[X]}
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree = D) (hf : HasPosLeadingCoeff f)
    (hg : HasPosLeadingCoeff g) :
    HasPosLeadingCoeff (finiteFreeAdditiveConvolution D f g) := by
  have hg0 : g.leadingCoeff ≠ 0 := hg.ne'
  have hmonic : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg.ne_zero
  have hdeg : (g * C g.leadingCoeff⁻¹).natDegree = D := by
    rw [natDegree_mul_C (inv_ne_zero hg0), hgdeg]
  have hsplit : g = C g.leadingCoeff * (g * C g.leadingCoeff⁻¹) := by
    rw [mul_comm g, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hg0, C_1, one_mul]
  rw [hsplit, finiteFreeAdditiveConvolution_C_mul_right, HasPosLeadingCoeff, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_finiteFreeAdditiveConvolution_right hfdeg hf.ne_zero hmonic
      hdeg]
  exact mul_pos hg hf

/-- **Discriminant of the joint pencil** (issue #2359). Under the hypotheses of
`MvRealStable.finiteFreeAdditiveJointPencil`, `4 H₀(x) H₂(x) ≤ H₁(x) ^ 2` for every real `x`. -/
theorem finiteFreeAdditiveJointPencil_discrim {D : ℕ} {f h p q : ℝ[X]}
    (hfh : StrictInterl f h) (hpq : StrictInterl p q)
    (hf : HasPosLeadingCoeff f) (hh : HasPosLeadingCoeff h)
    (hp : HasPosLeadingCoeff p) (hq : HasPosLeadingCoeff q)
    (hfdeg : f.natDegree ≤ D) (hhdeg : h.natDegree ≤ D) (hpdeg : p.natDegree ≤ D)
    (hqdeg : q.natDegree = D) (x : ℝ) :
    4 * (finiteFreeAdditiveConvolution D h q).eval x *
        (finiteFreeAdditiveConvolution D f p).eval x ≤
      (finiteFreeAdditiveConvolution D f q + finiteFreeAdditiveConvolution D h p).eval x ^ 2 :=
  (MvRealStable.finiteFreeAdditiveJointPencil hfh hpq hf hh hp hq hfdeg hhdeg hpdeg
    hqdeg).four_mul_eval_mul_le_sq x

/-- **Interlacing chain of the joint pencil** (issue #2359). If all four polynomials have
positive leading coefficient and degree `D`, then `H₂ ≼ H₁` and `H₁ ≼ H₀`. -/
theorem finiteFreeAdditiveJointPencil_strictInterl {D : ℕ} {f h p q : ℝ[X]}
    (hfh : StrictInterl f h) (hpq : StrictInterl p q)
    (hf : HasPosLeadingCoeff f) (hh : HasPosLeadingCoeff h)
    (hp : HasPosLeadingCoeff p) (hq : HasPosLeadingCoeff q)
    (hfdeg : f.natDegree = D) (hhdeg : h.natDegree = D) (hpdeg : p.natDegree = D)
    (hqdeg : q.natDegree = D) :
    StrictInterl (finiteFreeAdditiveConvolution D f p)
        (finiteFreeAdditiveConvolution D f q + finiteFreeAdditiveConvolution D h p) ∧
      StrictInterl
        (finiteFreeAdditiveConvolution D f q + finiteFreeAdditiveConvolution D h p)
        (finiteFreeAdditiveConvolution D h q) := by
  have hF := MvRealStable.finiteFreeAdditiveJointPencil hfh hpq hf hh hp hq hfdeg.le hhdeg.le
    hpdeg.le hqdeg
  have h0 := hasPosLeadingCoeff_finiteFreeAdditiveConvolution hhdeg.le hqdeg hh hq
  have h1 := ((hasPosLeadingCoeff_finiteFreeAdditiveConvolution hfdeg.le hqdeg hf
    hq).add_and_natDegree (hasPosLeadingCoeff_finiteFreeAdditiveConvolution hhdeg.le hpdeg hh
      hp)).1
  have h2 := hasPosLeadingCoeff_finiteFreeAdditiveConvolution hfdeg.le hpdeg hf hp
  constructor
  · simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using hF.strictInterl_coeff_succ 1
      (by simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using h1)
      (by simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using h2)
  · simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using hF.strictInterl_coeff_succ 0
      (by simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using h0)
      (by simpa [coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow] using h1)

/-! ### Several pencils -/

private def convLeft (D : ℕ) (h : ℝ[X]) (G : ℝ[X][X]) : ℝ[X][X] :=
  G.sum fun k b => monomial k (finiteFreeAdditiveConvolution D h b)

private theorem coeff_convLeft (D : ℕ) (h : ℝ[X]) (G : ℝ[X][X]) (k : ℕ) :
    (convLeft D h G).coeff k = finiteFreeAdditiveConvolution D h (G.coeff k) := by
  rw [convLeft, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [notMem_support_iff.mp hk, conv_zero_right]

private theorem pencil_conv_eq (D : ℕ) (h f : ℝ[X]) (G : ℝ[X][X]) :
    bivariateFiniteFreeAdditiveConvolution D (C h + C f * Polynomial.X) G =
      convLeft D h G + Polynomial.X * convLeft D f G := by
  rw [bivariateFiniteFreeAdditiveConvolution_add_left, ← monomial_zero_left, C_mul_X_eq_monomial]
  unfold bivariateFiniteFreeAdditiveConvolution convLeft
  rw [sum_monomial_index _ _ (by simp [conv_zero_left, Polynomial.sum_def]),
    sum_monomial_index _ _ (by simp [conv_zero_left, Polynomial.sum_def])]
  simp only [zero_add, Polynomial.sum_def, Finset.mul_sum, X_mul_monomial, add_comm 1]

private theorem coeff_pencil_conv_zero (D : ℕ) (h f : ℝ[X]) (G : ℝ[X][X]) :
    (bivariateFiniteFreeAdditiveConvolution D (C h + C f * Polynomial.X) G).coeff 0 =
      finiteFreeAdditiveConvolution D h (G.coeff 0) := by
  rw [pencil_conv_eq, coeff_add, coeff_convLeft, coeff_X_mul_zero, add_zero]

private theorem coeff_pencil_conv_succ (D : ℕ) (h f : ℝ[X]) (G : ℝ[X][X]) (k : ℕ) :
    (bivariateFiniteFreeAdditiveConvolution D (C h + C f * Polynomial.X) G).coeff (k + 1) =
      finiteFreeAdditiveConvolution D h (G.coeff (k + 1)) +
        finiteFreeAdditiveConvolution D f (G.coeff k) := by
  rw [pencil_conv_eq, coeff_add, coeff_convLeft, coeff_X_mul, coeff_convLeft]

private theorem bivariateFiniteFreeAdditiveConvolution_zero_right (D : ℕ) (F : ℝ[X][X]) :
    bivariateFiniteFreeAdditiveConvolution D F 0 = 0 := by
  simp [bivariateFiniteFreeAdditiveConvolution, Polynomial.sum_def]

private theorem natDegree_coeff_bivariateConvolution_le (D : ℕ) (F G : ℝ[X][X]) (k : ℕ) :
    ((bivariateFiniteFreeAdditiveConvolution D F G).coeff k).natDegree ≤ D := by
  simp only [bivariateFiniteFreeAdditiveConvolution, Polynomial.sum_def, finsetSum_coeff,
    coeff_monomial_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  split_ifs
  · exact natDegree_finiteFreeAdditiveConvolution_le D _ _
  · simp

/-- The joint convolution `(h₀ + y f₀) ⊞_D ((h₁ + y f₁) ⊞_D ⋯ ⊞_D x ^ D)` of `r` pencils,
as a polynomial in `y` with coefficients in `ℝ[X]`. The last factor `x ^ D` is the identity for
`⊞_D` on the degree box. By bilinearity, the `y ^ k` coefficient is the sum, over all choices of
`k` left endpoints `f_i`, of the nested convolution of the chosen polynomials. -/
def finiteFreeAdditivePencilProduct (D : ℕ) :
    (r : ℕ) → (Fin r → ℝ[X]) → (Fin r → ℝ[X]) → ℝ[X][X]
  | 0, _, _ => C (Polynomial.X ^ D)
  | r + 1, h, f => bivariateFiniteFreeAdditiveConvolution D (C (h 0) + C (f 0) * Polynomial.X)
      (finiteFreeAdditivePencilProduct D r (Fin.tail h) (Fin.tail f))

private theorem natDegree_coeff_pencilProduct_le (D r : ℕ) (h f : Fin r → ℝ[X]) (k : ℕ) :
    ((finiteFreeAdditivePencilProduct D r h f).coeff k).natDegree ≤ D := by
  rcases r with _ | r
  · rcases k with _ | k <;> simp only [finiteFreeAdditivePencilProduct, coeff_C] <;> simp
  · exact natDegree_coeff_bivariateConvolution_le D _ _ k

/-- **Joint stability of several pencils** (issue #2359). If `f_i ≼ h_i` for every `i`, with
positive leading coefficients and degrees at most `D`, then the joint convolution of the pencils
`h_i + y f_i` is real stable or zero. -/
theorem mvRealStableOrZero_finiteFreeAdditivePencilProduct (D r : ℕ) {h f : Fin r → ℝ[X]}
    (hfh : ∀ i, StrictInterl (f i) (h i)) (hh : ∀ i, HasPosLeadingCoeff (h i))
    (hf : ∀ i, HasPosLeadingCoeff (f i)) (hhdeg : ∀ i, (h i).natDegree ≤ D)
    (hfdeg : ∀ i, (f i).natDegree ≤ D) :
    MvRealStableOrZero (bivariateRealization (finiteFreeAdditivePencilProduct D r h f)) := by
  induction r with
  | zero =>
    refine Or.inr ?_
    rw [finiteFreeAdditivePencilProduct, map_pow, map_pow]
    simpa [bivariateRealization] using mvRealStable_pow (MvRealStable.X (0 : Fin 2)) D
  | succ r ih =>
    rcases ih (h := Fin.tail h) (f := Fin.tail f) (fun i => hfh i.succ) (fun i => hh i.succ)
      (fun i => hf i.succ) (fun i => hhdeg i.succ) (fun i => hfdeg i.succ) with h0 | hs
    · left
      rw [finiteFreeAdditivePencilProduct, (map_eq_zero_iff _ bivariateRealization_injective).mp h0,
        bivariateFiniteFreeAdditiveConvolution_zero_right, map_zero]
    · exact (mvRealStable_pencil (hfh 0) (hh 0) (hf 0)).bivariateFiniteFreeAdditiveConvolution hs
        (natDegree_coeff_pencil_le (hhdeg 0) (hfdeg 0)) (natDegree_coeff_pencilProduct_le D r _ _)

private theorem posD_conv {D : ℕ} {a b : ℝ[X]} (ha : HasPosLeadingCoeff a ∧ a.natDegree = D)
    (hb : HasPosLeadingCoeff b ∧ b.natDegree = D) :
    HasPosLeadingCoeff (finiteFreeAdditiveConvolution D a b) ∧
      (finiteFreeAdditiveConvolution D a b).natDegree = D :=
  ⟨hasPosLeadingCoeff_finiteFreeAdditiveConvolution ha.2.le hb.2 ha.1 hb.1,
    natDegree_finiteFreeAdditiveConvolution_eq D ha.2 hb.2 ha.1.ne_zero hb.1.ne_zero⟩

private theorem posD_add {D : ℕ} {a b : ℝ[X]} (ha : HasPosLeadingCoeff a ∧ a.natDegree = D)
    (hb : HasPosLeadingCoeff b ∧ b.natDegree = D) :
    HasPosLeadingCoeff (a + b) ∧ (a + b).natDegree = D := by
  obtain ⟨hpos, hdeg⟩ := ha.1.add_and_natDegree hb.1
  exact ⟨hpos, by rw [hdeg, ha.2, hb.2, max_self]⟩

/-- In the joint convolution of `r` full-degree positive-leading pencils, the coefficients
`C_k` with `k ≤ r` have degree `D` and positive leading coefficient, and `C_k = 0` for
`k > r`. -/
theorem finiteFreeAdditivePencilProduct_coeff (D r : ℕ) {h f : Fin r → ℝ[X]}
    (hh : ∀ i, HasPosLeadingCoeff (h i)) (hf : ∀ i, HasPosLeadingCoeff (f i))
    (hhdeg : ∀ i, (h i).natDegree = D) (hfdeg : ∀ i, (f i).natDegree = D) :
    (∀ k ≤ r, HasPosLeadingCoeff ((finiteFreeAdditivePencilProduct D r h f).coeff k) ∧
      ((finiteFreeAdditivePencilProduct D r h f).coeff k).natDegree = D) ∧
    ∀ k, r < k → (finiteFreeAdditivePencilProduct D r h f).coeff k = 0 := by
  induction r with
  | zero =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · obtain rfl : k = 0 := by lia
      simp only [finiteFreeAdditivePencilProduct, coeff_C_zero]
      exact ⟨by simp [HasPosLeadingCoeff], natDegree_X_pow D⟩
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
      simp only [finiteFreeAdditivePencilProduct, coeff_C_succ]
  | succ r ih =>
    obtain ⟨hA, hB⟩ := ih (h := Fin.tail h) (f := Fin.tail f) (fun i => hh i.succ)
      (fun i => hf i.succ) (fun i => hhdeg i.succ) (fun i => hfdeg i.succ)
    have h0 : HasPosLeadingCoeff (h 0) ∧ (h 0).natDegree = D := ⟨hh 0, hhdeg 0⟩
    have f0 : HasPosLeadingCoeff (f 0) ∧ (f 0).natDegree = D := ⟨hf 0, hfdeg 0⟩
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases k with _ | k
      · rw [finiteFreeAdditivePencilProduct, coeff_pencil_conv_zero]
        exact posD_conv h0 (hA 0 (Nat.zero_le _))
      · rw [finiteFreeAdditivePencilProduct, coeff_pencil_conv_succ]
        rcases Nat.lt_or_ge k r with hkr | hkr
        · exact posD_add (posD_conv h0 (hA (k + 1) hkr)) (posD_conv f0 (hA k hkr.le))
        · obtain rfl : k = r := by lia
          rw [hB (k + 1) (by lia), conv_zero_right, zero_add]
          exact posD_conv f0 (hA k le_rfl)
    · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by lia⟩
      rw [finiteFreeAdditivePencilProduct, coeff_pencil_conv_succ, hB (k + 1) (by lia),
        hB k (by lia), conv_zero_right, conv_zero_right, add_zero]

/-- Under full-degree hypotheses the joint convolution of `r` pencils is real stable. -/
theorem mvRealStable_finiteFreeAdditivePencilProduct (D r : ℕ) {h f : Fin r → ℝ[X]}
    (hfh : ∀ i, StrictInterl (f i) (h i)) (hh : ∀ i, HasPosLeadingCoeff (h i))
    (hf : ∀ i, HasPosLeadingCoeff (f i)) (hhdeg : ∀ i, (h i).natDegree = D)
    (hfdeg : ∀ i, (f i).natDegree = D) :
    MvRealStable (bivariateRealization (finiteFreeAdditivePencilProduct D r h f)) := by
  refine (mvRealStableOrZero_finiteFreeAdditivePencilProduct D r hfh hh hf
    (fun i => (hhdeg i).le) (fun i => (hfdeg i).le)).resolve_left fun h0 => ?_
  have h0' := congrArg (fun F => F.coeff 0)
    ((map_eq_zero_iff _ bivariateRealization_injective).mp h0)
  exact ((finiteFreeAdditivePencilProduct_coeff D r hh hf hhdeg hfdeg).1 0
    (Nat.zero_le r)).1.ne_zero h0'

/-- **Coefficient chain for several pencils** (issue #2359). If `f_i ≼ h_i` for every `i`, all
of degree `D` with positive leading coefficients, then the coefficients `C_k` of the joint
convolution of the pencils `h_i + y f_i` satisfy `C_{k+1} ≼ C_k` for every `k < r`. -/
theorem finiteFreeAdditivePencilProduct_strictInterl (D r : ℕ) {h f : Fin r → ℝ[X]}
    (hfh : ∀ i, StrictInterl (f i) (h i)) (hh : ∀ i, HasPosLeadingCoeff (h i))
    (hf : ∀ i, HasPosLeadingCoeff (f i)) (hhdeg : ∀ i, (h i).natDegree = D)
    (hfdeg : ∀ i, (f i).natDegree = D) {k : ℕ} (hk : k < r) :
    StrictInterl ((finiteFreeAdditivePencilProduct D r h f).coeff (k + 1))
      ((finiteFreeAdditivePencilProduct D r h f).coeff k) :=
  (mvRealStable_finiteFreeAdditivePencilProduct D r hfh hh hf hhdeg hfdeg).strictInterl_coeff_succ
    k ((finiteFreeAdditivePencilProduct_coeff D r hh hf hhdeg hfdeg).1 k hk.le).1
    ((finiteFreeAdditivePencilProduct_coeff D r hh hf hhdeg hfdeg).1 (k + 1) hk).1

/-! ### Multifactor root windows -/

private def windowSet (D : ℕ) (A B : ℝ) : Set ℝ[X] :=
  {p | HasPosLeadingCoeff p ∧ p.natDegree = D ∧ IsRealRootedIn (Set.Icc A B) p}

private theorem conv_mem_closure_windowSet {D : ℕ} {a₀ b₀ A B : ℝ} {p q : ℝ[X]}
    (hp : p ∈ windowSet D a₀ b₀) (hq : q ∈ AddSubmonoid.closure (windowSet D A B)) :
    finiteFreeAdditiveConvolution D p q ∈
      AddSubmonoid.closure (windowSet D (a₀ + A) (b₀ + B)) := by
  induction hq using AddSubmonoid.closure_induction with
  | mem q hq =>
    exact AddSubmonoid.subset_closure ⟨(posD_conv ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩).1,
      (posD_conv ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩).2,
      IsRealRootedIn.finiteFreeAdditiveConvolution_Icc hp.2.1 hq.2.1 hp.2.2 hq.2.2⟩
  | zero => rw [conv_zero_right]; exact zero_mem _
  | add x y _ _ hx hy => rw [conv_add_right]; exact add_mem hx hy

private theorem closure_windowSet_sign {D : ℕ} {A B : ℝ} {q : ℝ[X]}
    (hq : q ∈ AddSubmonoid.closure (windowSet D A B)) :
    q = 0 ∨ ((∀ x, B < x → 0 < q.eval x) ∧ ∀ x, x < A → 0 < (-1) ^ D * q.eval x) := by
  induction hq using AddSubmonoid.closure_induction with
  | mem p hp =>
    refine Or.inr ⟨fun x hx => eval_pos_of_roots_le hp.2.2.splits hp.1
      (fun t ht => (hp.2.2.mem_of_mem_roots ht).2) hx, fun x hx => ?_⟩
    have h := neg_one_pow_mul_eval_pos_of_roots_ge hp.2.2.splits hp.1
      (fun t ht => (hp.2.2.mem_of_mem_roots ht).1) hx
    rwa [hp.2.1] at h
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · simpa using hy
    rcases hy with rfl | hy
    · simpa using Or.inr hx
    refine Or.inr ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [eval_add]
      exact add_pos (hx.1 t ht) (hy.1 t ht)
    · rw [eval_add, mul_add]
      exact add_pos (hx.2 t ht) (hy.2 t ht)

private theorem pencilProduct_coeff_mem_closure (D r : ℕ) {h f : Fin r → ℝ[X]}
    {a b : Fin r → ℝ} (hh : ∀ i, h i ∈ windowSet D (a i) (b i))
    (hf : ∀ i, f i ∈ windowSet D (a i) (b i)) (k : ℕ) :
    (finiteFreeAdditivePencilProduct D r h f).coeff k ∈
      AddSubmonoid.closure (windowSet D (∑ i, a i) (∑ i, b i)) := by
  induction r generalizing k with
  | zero =>
    rcases k with _ | k
    · simp only [finiteFreeAdditivePencilProduct, coeff_C_zero, Finset.univ_eq_empty,
        Finset.sum_empty]
      exact AddSubmonoid.subset_closure ⟨by simp [HasPosLeadingCoeff], natDegree_X_pow D,
        (IsRealRootedIn.X (by simp)).pow D⟩
    · simp only [finiteFreeAdditivePencilProduct, coeff_C_succ]
      exact zero_mem _
  | succ r ih =>
    have ih' := fun k => ih (h := Fin.tail h) (f := Fin.tail f) (a := Fin.tail a)
      (b := Fin.tail b) (fun i => hh i.succ) (fun i => hf i.succ) k
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases k with _ | k
    · rw [finiteFreeAdditivePencilProduct, coeff_pencil_conv_zero]
      exact conv_mem_closure_windowSet (hh 0) (ih' 0)
    · rw [finiteFreeAdditivePencilProduct, coeff_pencil_conv_succ]
      exact add_mem (conv_mem_closure_windowSet (hh 0) (ih' _))
        (conv_mem_closure_windowSet (hf 0) (ih' _))

/-- **Multifactor root window** (issue #2359). Let `f_i ≼ h_i` be pairs of degree `D` with
positive leading coefficients, both rooted in `[a_i, b_i]`. Then every coefficient `C_k`,
`k ≤ r`, of the joint convolution of the pencils `h_i + y f_i` is rooted in
`[∑ a_i, ∑ b_i]`. Each summand of `C_k` has these bounds and the same sign outside the
interval, and joint stability makes the sum real-rooted. -/
theorem finiteFreeAdditivePencilProduct_isRealRootedIn (D r : ℕ) {h f : Fin r → ℝ[X]}
    {a b : Fin r → ℝ} (hfh : ∀ i, StrictInterl (f i) (h i))
    (hh : ∀ i, HasPosLeadingCoeff (h i)) (hf : ∀ i, HasPosLeadingCoeff (f i))
    (hhdeg : ∀ i, (h i).natDegree = D) (hfdeg : ∀ i, (f i).natDegree = D)
    (hhw : ∀ i, IsRealRootedIn (Set.Icc (a i) (b i)) (h i))
    (hfw : ∀ i, IsRealRootedIn (Set.Icc (a i) (b i)) (f i)) {k : ℕ} (hk : k ≤ r) :
    IsRealRootedIn (Set.Icc (∑ i, a i) (∑ i, b i))
      ((finiteFreeAdditivePencilProduct D r h f).coeff k) := by
  have hpos := (finiteFreeAdditivePencilProduct_coeff D r hh hf hhdeg hfdeg).1 k hk
  have hsplit : ((finiteFreeAdditivePencilProduct D r h f).coeff k).Splits := by
    rcases r with _ | r
    · obtain rfl : k = 0 := by lia
      simp only [finiteFreeAdditivePencilProduct, coeff_C_zero]
      exact ((IsRealRootedIn.X (S := Set.Icc (0 : ℝ) 0) (by simp)).pow D).splits
    · rcases Nat.lt_or_ge k (r + 1) with hkr | hkr
      · exact (finiteFreeAdditivePencilProduct_strictInterl D (r + 1) hfh hh hf hhdeg hfdeg
          hkr).2.1.2
      · obtain rfl : k = r + 1 := by lia
        exact (finiteFreeAdditivePencilProduct_strictInterl D (r + 1) hfh hh hf hhdeg hfdeg
          (k := r) (by lia)).1.2
  rcases closure_windowSet_sign (pencilProduct_coeff_mem_closure D r
      (fun i => ⟨hh i, hhdeg i, hhw i⟩) (fun i => ⟨hf i, hfdeg i, hfw i⟩) k) with
    h0 | ⟨hright, hleft⟩
  · exact absurd h0 hpos.1.ne_zero
  · refine ⟨hpos.1.ne_zero, hsplit, fun t ht => ?_⟩
    have hroot := isRoot_of_mem_roots ht
    rw [IsRoot.def] at hroot
    exact ⟨not_lt.mp fun htA => (hleft t htA).ne' (by rw [hroot, mul_zero]),
      not_lt.mp fun htB => (hright t htB).ne' hroot⟩

end

end RealRooted
