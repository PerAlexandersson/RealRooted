module

public import RealRooted.MultivariateStability.BinaryLorentzian.Basic
public import RealRooted.MultivariateStability.BinaryLorentzian.MixedHessians
public import RealRooted.MultivariateStability.BinaryLorentzian.ToeplitzFundamentals

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Higher Lorentzian binary forms: HodgeRiemann

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2602_09976/HodgeRiemann.lean`.
Pedro Macias Marques, Chris McDaniel, Alexandra Seceleanu,
*Corrigendum to Higher Lorentzian polynomials, higher Hessians, and the
Hodge-Riemann relations for graded oriented Artinian Gorenstein algebras
in codimension two*, arXiv:2602.09976v1.
-/

public section

namespace RealRooted.BinaryLorentzian

open MvPolynomial Finset Matrix

theorem mul_mem_apolarPiece {F : MvPolynomial (Fin 2) ℝ} {k₁ k₂ : ℕ} {α β : ApolarAlg F}
    (hα : α ∈ apolarPiece F k₁) (hβ : β ∈ apolarPiece F k₂) :
    α * β ∈ apolarPiece F (k₁ + k₂) := by
  obtain ⟨g₁, hg₁, rfl⟩ := mem_apolarPiece_iff.mp hα
  obtain ⟨g₂, hg₂, rfl⟩ := mem_apolarPiece_iff.mp hβ
  exact mem_apolarPiece_iff.mpr ⟨g₁ * g₂, hg₁.mul hg₂, map_mul (apolarMk F) g₁ g₂⟩

theorem pow_mem_apolarPiece {F : MvPolynomial (Fin 2) ℝ} {k : ℕ} {α : ApolarAlg F}
    (hα : α ∈ apolarPiece F k) (m : ℕ) : α ^ m ∈ apolarPiece F (m * k) := by
  induction m with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact mem_apolarPiece_iff.mpr ⟨1, isHomogeneous_one (Fin 2) ℝ, map_one (apolarMk F)⟩
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_apolarPiece ih hα

theorem apolarPiece_eq_bot_of_gt {d k : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hk : d < k) : apolarPiece F k = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro α hα; obtain ⟨g, hg, rfl⟩ := mem_apolarPiece_iff.mp hα
  exact apolarMk_eq_zero_iff.mpr (diffOp_eq_zero_of_lt hg hF hk)

theorem eq_zero_of_mem_apolarPiece_of_gt {d k : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hk : d < k) {α : ApolarAlg F} (hα : α ∈ apolarPiece F k) : α = 0 := by
  rwa [apolarPiece_eq_bot_of_gt hF hk, Submodule.mem_bot] at hα

theorem eq_zero_of_forall_apolarTrace_mul_eq_zero {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) {α : ApolarAlg F} (hα : α ∈ apolarPiece F j)
    (hpair : ∀ β ∈ apolarPiece F (d - j), apolarTrace F (α * β) = 0) : α = 0 := by
  obtain ⟨h, hh, rfl⟩ := mem_apolarPiece_iff.mp hα; rw [apolarMk_eq_zero_iff]
  refine MvPolynomial.eq_zero_of_forall_fischerBilin_eq_zero (isHomogeneous_diffOp hh hF hj)
    fun g hg ↦ ?_
  rw [← constantCoeff_diffOp_eq_fischerBilin, ← mul_apply_eq_comp, ← diffOp_mul, mul_comm g h,
    ← apolarTrace_apolarMk, map_mul]
  exact hpair (apolarMk F g) (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩)

theorem eq_zero_of_forall_apolarTrace_mul_eq_zero_sub {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j ≤ d) {α : ApolarAlg F} (hα : α ∈ apolarPiece F (d - j))
    (hpair : ∀ β ∈ apolarPiece F j, apolarTrace F (α * β) = 0) : α = 0 :=
  eq_zero_of_forall_apolarTrace_mul_eq_zero hF (Nat.sub_le d j) hα (by rwa [Nat.sub_sub_self hj])

theorem eq_zero_of_apolarMk_X_mul_eq_zero {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj : j < d) {α : ApolarAlg F} (hα : α ∈ apolarPiece F j)
    (h0 : apolarMk F (X 0) * α = 0) (h1 : apolarMk F (X 1) * α = 0) : α = 0 := by
  obtain ⟨h, hh, rfl⟩ := mem_apolarPiece_iff.mp hα; rw [apolarMk_eq_zero_iff]
  have hp : ∀ a : Fin 2, apolarMk F (X a) * apolarMk F h = 0 → pderiv a (diffOp h F) = 0 := by
    intro a ha; rwa [← map_mul, apolarMk_eq_zero_iff, diffOp_mul, mul_apply_eq_comp, diffOp_X] at ha
  exact eq_zero_of_pderiv_eq_zero (isHomogeneous_diffOp hh hF hj.le) (by lia) (hp 0 h0) (hp 1 h1)

private noncomputable def apolarMonomMap (F : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    (Fin (j + 1) → ℝ) →ₗ[ℝ] apolarPiece F j where
  toFun v := ⟨∑ p : Fin (j + 1), v p • apolarMk F (monomBasis j p),
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (mem_apolarPiece_iff.mpr ⟨monomBasis j p, isHomogeneous_monomBasis j p, rfl⟩)⟩
  map_add' v w := Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
  map_smul' c v := Subtype.ext (by simp [Finset.smul_sum, mul_smul])

private lemma apolarMonomMap_surjective (F : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    Function.Surjective (apolarMonomMap F j) := by
  rintro ⟨α, hα⟩; obtain ⟨g, hg, rfl⟩ := mem_apolarPiece_iff.mp hα
  refine ⟨fun p ↦ (j.choose p.1 : ℝ) * normCoeff j g p, Subtype.ext ?_⟩
  change ∑ p : Fin (j + 1), ((j.choose p.1 : ℝ) * normCoeff j g p) • apolarMk F (monomBasis j p) =
    apolarMk F g
  conv_rhs => rw [← ofNormCoeff_normCoeff hg, ofNormCoeff_def]
  rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [monomBasis_def, mul_assoc (C _), ← smul_eq_C_mul, map_smul]

local instance instFiniteApolarPiece (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    Module.Finite ℝ (apolarPiece F k) :=
  Module.Finite.of_surjective (apolarMonomMap F k) (apolarMonomMap_surjective F k)

/-- apolarMonomEquiv; adapted from `Papers.arxiv_2602_09976.HodgeRiemann`. -/
noncomputable def apolarMonomEquiv {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj_half : j ≤ d / 2) (hj_sp : j < spernerNumber d F) :
    (Fin (j + 1) → ℝ) ≃ₗ[ℝ] apolarPiece F j :=
  LinearEquiv.ofBijective (apolarMonomMap F j)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fin_fun, finrank_apolarPiece_eq_min_spernerNumber hF hj_half,
          min_eq_left (by lia)])).mpr (apolarMonomMap_surjective F j),
      apolarMonomMap_surjective F j⟩

@[simp]
theorem apolarMonomEquiv_apply_coe {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj_half : j ≤ d / 2) (hj_sp : j < spernerNumber d F)
    (v : Fin (j + 1) → ℝ) :
    (apolarMonomEquiv hF hj_half hj_sp v).1 =
      ∑ p : Fin (j + 1), v p • apolarMk F (monomBasis j p) := by rfl

theorem apolarTrace_linearProd_apolarMonomEquiv {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hj_half : j ≤ d / 2) (hj_sp : j < spernerNumber d F)
    (x y : Fin (d - 2 * j) → ℝ) (v w : Fin (j + 1) → ℝ) :
    apolarTrace F (apolarMk F (linearProd x y) * (apolarMonomEquiv hF hj_half hj_sp v).1 *
        (apolarMonomEquiv hF hj_half hj_sp w).1) =
      ∑ p : Fin (j + 1), ∑ q : Fin (j + 1), v p * mixedHessian d j F x y p q * w q := by
  rw [apolarMonomEquiv_apply_coe, apolarMonomEquiv_apply_coe, mul_assoc, Finset.sum_mul,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hs : ∀ (r : ℝ) (g : MvPolynomial (Fin 2) ℝ), r • apolarMk F g = apolarMk F (C r * g) :=
    fun r g ↦ by rw [← map_smul, smul_eq_C_mul]
  rw [hs, hs, ← map_mul, ← map_mul, show linearProd x y * ((C (v p) * monomBasis j p) *
    (C (w q) * monomBasis j q)) = (v p * w q) • (linearProd x y * monomBasis j p *
    monomBasis j q) by rw [smul_eq_C_mul, map_mul]; ring,
    map_smul (apolarMk F), LinearMap.map_smul, smul_eq_mul, apolarTrace_apolarMk,
    mixedHessian_apply]; ring

theorem apolarTrace_linearProd_apolarMonomEquiv_eq_dotProduct {d j : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hj_half : j ≤ d / 2)
    (hj_sp : j < spernerNumber d F) (x y : Fin (d - 2 * j) → ℝ) (v w : Fin (j + 1) → ℝ) :
    apolarTrace F (apolarMk F (linearProd x y) * (apolarMonomEquiv hF hj_half hj_sp v).1 *
        (apolarMonomEquiv hF hj_half hj_sp w).1) =
      dotProduct v ((mixedHessian d j F x y).mulVec w) := by
  rw [apolarTrace_linearProd_apolarMonomEquiv]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem det_permutedMixedHessian_ne_zero_of_satisfiesMixedSL {d i j : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} {K : Set (MvPolynomial (Fin 2) ℝ)}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) (hSL : SatisfiesMixedSL d i F K)
    (hj : j ≤ i) (hjs : j < spernerNumber d F) {x y : Fin (d - 2 * j) → ℝ}
    (hxy : ∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) :
    (permutedMixedHessian d j F x y).det ≠ 0 := by
  rw [satisfiesMixedSL_def] at hSL
  rw [permutedMixedHessian_def, Matrix.det_mul, Matrix.det_exchangeMatrix]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun hdet ↦ ?_
  obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let e := apolarMonomEquiv hF (hj.trans hi) hjs
  have hα_ne : (e w).1 ≠ 0 := fun h0 ↦ hw_ne (e.map_eq_zero_iff.mp (Subtype.ext h0))
  have hprod_mem : apolarMk F (linearProd x y) * (e w).1 ∈ apolarPiece F (d - j) := by
    simpa [show d - 2 * j + j = d - j by lia] using mul_mem_apolarPiece
      (mem_apolarPiece_iff.mpr ⟨linearProd x y, isHomogeneous_linearProd x y, rfl⟩) (e w).2
  have hprod_zero : apolarMk F (linearProd x y) * (e w).1 = 0 := by
    refine eq_zero_of_forall_apolarTrace_mul_eq_zero_sub hF (by lia) hprod_mem fun β hβ ↦ ?_
    have hv : (e (e.symm ⟨β, hβ⟩)).1 = β := congrArg Subtype.val (e.apply_symm_apply ⟨β, hβ⟩)
    rw [mul_right_comm, ← hv, apolarTrace_linearProd_apolarMonomEquiv_eq_dotProduct, hw_zero,
      dotProduct_zero]
  rw [linearProd_def] at hprod_zero
  exact hα_ne (hSL j hj (fun s ↦ C (x s) * X 0 + C (y s) * X 1) hxy (e w).1 (e w).2 hprod_zero)

private noncomputable def apolarMulLin {F g : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hg : g.IsHomogeneous m) (k₁ k₂ : ℕ) (hk : m + k₁ = k₂) :
    apolarPiece F k₁ →ₗ[ℝ] apolarPiece F k₂ where
  toFun z := ⟨apolarMk F g * z.1,
    hk ▸ mul_mem_apolarPiece (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩) z.2⟩
  map_add' z₁ z₂ := Subtype.ext (mul_add (apolarMk F g) z₁.1 z₂.1)
  map_smul' c z := Subtype.ext (Algebra.mul_smul_comm c (apolarMk F g) z.1)

@[simp] private lemma apolarMulLin_apply_coe {F g : MvPolynomial (Fin 2) ℝ} {m : ℕ}
    (hg : g.IsHomogeneous m) (k₁ k₂ : ℕ) (hk : m + k₁ = k₂) (z : apolarPiece F k₁) :
    (apolarMulLin hg k₁ k₂ hk z).1 = apolarMk F g * z.1 := rfl

private lemma finrank_apolarPiece_eq_spernerNumber_of_plateau {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hs1 : 1 ≤ spernerNumber d F) (hs2 : spernerNumber d F ≤ d / 2)
    (hlo : spernerNumber d F - 1 ≤ r) (hhi : r ≤ d - spernerNumber d F + 1) :
    Module.finrank ℝ (apolarPiece F r) = spernerNumber d F := by
  by_cases hr1 : r = spernerNumber d F - 1
  · subst hr1; rw [finrank_apolarPiece_eq_min_spernerNumber hF (by lia), min_eq_right (by lia)]
  · by_cases hr2 : r = d - spernerNumber d F + 1
    · rw [show r = d - (spernerNumber d F - 1) by lia, finrank_apolarPiece_symm hF (by lia),
        finrank_apolarPiece_eq_min_spernerNumber hF (by lia), min_eq_right (by lia)]
    · exact finrank_apolarPiece_eq_spernerNumber_of_ge hF (by lia) (by lia)

theorem apolarMk_mul_injective_of_satisfiesMixedSL_sperner {d k : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} {K : Set (MvPolynomial (Fin 2) ℝ)}
    (hF : F.IsHomogeneous d) (hs1 : 1 ≤ spernerNumber d F) (hs2 : spernerNumber d F ≤ d / 2)
    (hSL : SatisfiesMixedSL d (spernerNumber d F - 1) F K)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) {ℓ : MvPolynomial (Fin 2) ℝ} (hℓK : ℓ ∈ K)
    (hlo : spernerNumber d F - 1 ≤ k) (hhi : k ≤ d - spernerNumber d F)
    {α : ApolarAlg F} (hα : α ∈ apolarPiece F k) (hmul : apolarMk F ℓ * α = 0) : α = 0 := by
  set s := spernerNumber d F
  have hSL' := (satisfiesMixedSL_def d (s - 1) F K).mp hSL
  have hpow_inj : ∀ y ∈ apolarPiece F (s - 1), apolarMk F (ℓ ^ (d - 2 * (s - 1))) * y = 0 →
      y = 0 := fun y hy hy0 ↦ hSL' (s - 1) le_rfl (fun _ ↦ ℓ) (fun _ ↦ hℓK) y hy
    (by simpa [Finset.prod_const, Finset.card_fin] using hy0)
  let f₁ : apolarPiece F (s - 1) →ₗ[ℝ] apolarPiece F k :=
    apolarMulLin (by simpa using (hK_hom ℓ hℓK).pow (k - (s - 1))) (s - 1) k (by lia)
  have hf₁_inj : Function.Injective f₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, Subtype.ext_iff, apolarMulLin_apply_coe, Submodule.coe_zero] at hy
    refine Subtype.ext (hpow_inj y.1 y.2 ?_)
    rw [show d - 2 * (s - 1) = (d - 2 * (s - 1) - (k - (s - 1))) + (k - (s - 1)) by lia,
      pow_add, map_mul, mul_assoc, hy, mul_zero]
  have hfin : Module.finrank ℝ (apolarPiece F (s - 1)) = Module.finrank ℝ (apolarPiece F k) := by
    rw [finrank_apolarPiece_eq_spernerNumber_of_plateau hF hs1 hs2 le_rfl (by lia),
      finrank_apolarPiece_eq_spernerNumber_of_plateau hF hs1 hs2 hlo (by lia)]
  obtain ⟨y, hy⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf₁_inj ⟨α, hα⟩
  have hy_val : apolarMk F (ℓ ^ (k - (s - 1))) * y.1 = α := congrArg Subtype.val hy
  have hy0 : y.1 = 0 := hpow_inj y.1 y.2 (by
    rw [show d - 2 * (s - 1) = (d - 2 * (s - 1) - 1 - (k - (s - 1))) + (1 + (k - (s - 1))) by
      lia, pow_add, pow_add, pow_one, map_mul, map_mul, mul_assoc, mul_assoc, hy_val, hmul,
      mul_zero])
  rw [← hy_val, hy0, mul_zero]

private lemma list_prod_mul_eq_zero_of_plateau {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (hF : F.IsHomogeneous d)
    (hs1 : 1 ≤ spernerNumber d F) (hs2 : spernerNumber d F ≤ d / 2)
    (hSL : SatisfiesMixedSL d (spernerNumber d F - 1) F K)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (L : List (MvPolynomial (Fin 2) ℝ)) :
    (∀ ℓ ∈ L, ℓ ∈ K) → ∀ {k : ℕ} {α : ApolarAlg F},
      spernerNumber d F - 1 ≤ k → k + L.length ≤ d - spernerNumber d F + 1 →
      α ∈ apolarPiece F k → apolarMk F L.prod * α = 0 → α = 0 := by
  induction L with
  | nil => intro _ _ α _ _ _ hmul; simpa using hmul
  | cons ℓ L ih =>
    intro hL k α hlo hhi hα hmul; simp only [List.length_cons] at hhi
    have hℓK : ℓ ∈ K := hL ℓ List.mem_cons_self
    have hstep_mem : apolarMk F ℓ * α ∈ apolarPiece F (k + 1) := by
      simpa [Nat.add_comm 1 k] using mul_mem_apolarPiece
        (mem_apolarPiece_iff.mpr ⟨ℓ, hK_hom ℓ hℓK, rfl⟩) hα
    have hstep_mul : apolarMk F L.prod * (apolarMk F ℓ * α) = 0 := by
      rw [List.prod_cons, map_mul, mul_assoc] at hmul; rwa [mul_left_comm]
    exact apolarMk_mul_injective_of_satisfiesMixedSL_sperner hF hs1 hs2 hSL hK_hom hℓK hlo
      (by lia) hα (ih (fun m hm ↦ hL m (List.mem_cons_of_mem ℓ hm)) (by lia) (by lia)
        hstep_mem hstep_mul)

theorem primitive_eq_zero_of_satisfiesMixedSL_sperner {d j : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} {K : Set (MvPolynomial (Fin 2) ℝ)}
    (hF : F.IsHomogeneous d) (hs1 : 1 ≤ spernerNumber d F) (hs2 : spernerNumber d F ≤ d / 2)
    (hSL : SatisfiesMixedSL d (spernerNumber d F - 1) F K) (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1)
    (hlo : spernerNumber d F ≤ j) (hhi : j ≤ d / 2) {ℓ₀ : MvPolynomial (Fin 2) ℝ} (hℓ₀ : ℓ₀ ∈ K)
    {ℓ : Fin (d - 2 * j) → MvPolynomial (Fin 2) ℝ} (hℓ : ∀ s, ℓ s ∈ K)
    {α : ApolarAlg F} (hα : α ∈ apolarPiece F j)
    (hprim : apolarMk F (ℓ₀ * ∏ s, ℓ s) * α = 0) : α = 0 := by
  refine list_prod_mul_eq_zero_of_plateau hF hs1 hs2 hSL hK_hom (ℓ₀ :: List.ofFn ℓ) ?_
    (by lia) (by simp; lia) hα (by simpa [List.prod_ofFn] using hprim)
  intro m hm; rcases List.mem_cons.mp hm with rfl | hm'
  · exact hℓ₀
  · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hm'; exact hℓ s

theorem satisfiesMixedHRR_of_sperner_pred {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (hK_ne : K.Nonempty)
    (hHR : SatisfiesMixedHRR d (spernerNumber d F - 1) F K) : SatisfiesMixedHRR d i F K := by
  by_cases hs0 : spernerNumber d F = 0
  · rw [spernerNumber_eq_zero_iff.mp hs0]; exact satisfiesMixedHRR_zero d i K
  · have hSL := hHR.satisfiesMixedSL hK_ne
    rw [satisfiesMixedHRR_def] at hHR ⊢; intro j hj ℓ₀ ℓ hℓ₀ hℓ α hα hprim hne
    by_cases hjs : j < spernerNumber d F
    · exact hHR j (by lia) ℓ₀ ℓ hℓ₀ hℓ α hα hprim hne
    · have hs_le : spernerNumber d F ≤ j := Nat.not_lt.mp hjs
      exact absurd (primitive_eq_zero_of_satisfiesMixedSL_sperner hF (by lia)
        (hs_le.trans (hj.trans hi)) hSL hK_hom hs_le (hj.trans hi) hℓ₀ hℓ hα hprim) hne

private lemma eq_linear_of_isHomogeneous_one {ℓ : MvPolynomial (Fin 2) ℝ}
    (hℓ : ℓ.IsHomogeneous 1) : ℓ = C (normCoeff 1 ℓ 1) * X 0 + C (normCoeff 1 ℓ 0) * X 1 := by
  conv_lhs => rw [← ofNormCoeff_normCoeff hℓ, ofNormCoeff_def]
  rw [Fin.sum_univ_two]; simp [add_comm]

private lemma coords_of_linear_tuple {p : ℕ} {K : Set (MvPolynomial (Fin 2) ℝ)}
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) {ℓ : Fin p → MvPolynomial (Fin 2) ℝ}
    (hℓ : ∀ s, ℓ s ∈ K) :
    ∃ x y : Fin p → ℝ, (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) ∧ ∏ s, ℓ s = linearProd x y :=
  ⟨fun s ↦ normCoeff 1 (ℓ s) 1, fun s ↦ normCoeff 1 (ℓ s) 0,
    fun s ↦ by rw [← eq_linear_of_isHomogeneous_one (hK_hom (ℓ s) (hℓ s))]; exact hℓ s,
    by rw [linearProd_def]; exact Finset.prod_congr rfl fun s _ ↦
      eq_linear_of_isHomogeneous_one (hK_hom (ℓ s) (hℓ s))⟩

private lemma prod_neg_one_pow_fin (n : ℕ) :
    (∏ a : Fin n, (-1 : ℝ) ^ a.1) = (-1 : ℝ) ^ (n / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]; rw [ih, ← pow_add]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 + 2 * m = m + 2 * m by lia, show (2 * m + 1) / 2 = m by lia,
        pow_add, pow_mul]; norm_num
    · rw [show (2 * m + 1) / 2 + (2 * m + 1) = (m + 1) + 2 * m by lia,
        show (2 * m + 1 + 1) / 2 = m + 1 by lia, pow_add, pow_mul]; norm_num

private def prependTwo {α : Type*} {p q : ℕ} (hpq : p + 2 = q) (a₀ a₁ : α)
    (f : Fin p → α) (r : Fin q) : α := Fin.cases a₀ (Fin.cases a₁ f) ((finCongr hpq).symm r)

private lemma mem_prependTwo {α : Type*} {p q : ℕ} (hpq : p + 2 = q) {S : Set α} {a₀ a₁ : α}
    {f : Fin p → α} (h0 : a₀ ∈ S) (h1 : a₁ ∈ S) (hf : ∀ s, f s ∈ S) (r : Fin q) :
    prependTwo hpq a₀ a₁ f r ∈ S := by subst hpq; exact Fin.cases h0 (Fin.cases h1 hf) r

private lemma prod_prependTwo {M : Type*} [CommMonoid M] {p q : ℕ} (hpq : p + 2 = q)
    (a₀ a₁ : M) (f : Fin p → M) :
    (∏ r : Fin q, prependTwo hpq a₀ a₁ f r) = a₀ * (a₁ * ∏ s : Fin p, f s) := by
  subst hpq; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; rfl

private lemma linearProd_prependTwo {p q : ℕ} (hpq : p + 2 = q) (a₀ b₀ : ℝ) (x y : Fin p → ℝ) :
    linearProd (prependTwo hpq a₀ a₀ x) (prependTwo hpq b₀ b₀ y) =
      (C a₀ * X 0 + C b₀ * X 1) * ((C a₀ * X 0 + C b₀ * X 1) * linearProd x y) := by
  subst hpq; simp only [linearProd_def]; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; rfl

private lemma mem_linear_prependTwo {p q : ℕ} (hpq : p + 2 = q) {K : Set (MvPolynomial (Fin 2) ℝ)}
    {a₀ b₀ : ℝ} {x y : Fin p → ℝ} (h0 : C a₀ * X 0 + C b₀ * X 1 ∈ K)
    (hxy : ∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) (r : Fin q) :
    C (prependTwo hpq a₀ a₀ x r) * X 0 + C (prependTwo hpq b₀ b₀ y r) * X 1 ∈ K := by
  subst hpq; exact Fin.cases h0 (Fin.cases h0 hxy) r

private def IsAltOrthBasis {F : MvPolynomial (Fin 2) ℝ} (k : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (u : Fin (k + 1) → apolarPiece F k) : Prop :=
  LinearIndependent ℝ u ∧
    (∀ a b : Fin (k + 1), a ≠ b → apolarTrace F (apolarMk F P * (u a).1 * (u b).1) = 0) ∧
    ∀ a : Fin (k + 1), 0 < (-1 : ℝ) ^ a.1 * apolarTrace F (apolarMk F P * (u a).1 * (u a).1)

private lemma exists_span_of_finrank_eq_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (S : Submodule ℝ W) (h1 : Module.finrank ℝ S = 1) :
    ∃ v : S, v ≠ 0 ∧ ∀ w : S, ∃ c : ℝ, c • v = w := by
  have hne : Nontrivial S := Module.nontrivial_of_finrank_pos (by rw [h1]; exact zero_lt_one)
  obtain ⟨v, hv0⟩ := exists_ne (0 : S); refine ⟨v, hv0, fun w ↦ ?_⟩; by_contra! hall
  have hli : LinearIndependent ℝ ![v, w] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_two] at hc
    have hc1 : c 1 = 0 := by
      by_contra h0
      exact absurd (smul_right_injective S h0 (by
        dsimp only; rw [smul_smul, mul_neg, mul_div_cancel₀ _ h0, neg_smul]
        exact (eq_neg_of_add_eq_zero_right hc).symm)) (hall (-(c 0 / c 1)))
    rw [hc1, zero_smul, add_zero] at hc
    exact fun i ↦ Fin.cases ((smul_eq_zero.mp hc).resolve_right hv0)
      (fun j ↦ (Fin.eq_zero j).symm ▸ hc1) i
  have hle := hli.fintype_card_le_finrank; simp [h1] at hle

private lemma apolarTrace_smul_self {F g : MvPolynomial (Fin 2) ℝ} (h : ApolarAlg F) (c : ℝ) :
    apolarTrace F (apolarMk F g * (c • h) * (c • h)) =
      c ^ 2 * apolarTrace F (apolarMk F g * h * h) := by
  obtain ⟨p, rfl⟩ := apolarMk_surjective F h
  rw [← map_smul, smul_eq_C_mul, ← map_mul, ← map_mul, show g * (C c * p) * (C c * p) =
    (c ^ 2) • (g * p * p) by rw [smul_eq_C_mul, map_pow]; ring,
    map_smul (apolarMk F), LinearMap.map_smul, smul_eq_mul, map_mul (apolarMk F),
    map_mul (apolarMk F)]

private lemma hrr_step_decomp {d m : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (hF : F.IsHomogeneous d)
    (hk_half : m + 1 ≤ d / 2) (hk_sp : m + 1 < spernerNumber d F)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (hSL_m : SatisfiesMixedSL d m F K)
    {ℓ₀ : MvPolynomial (Fin 2) ℝ} (hℓ₀ : ℓ₀ ∈ K)
    {x y : Fin (d - 2 * (m + 1)) → ℝ} (hxy : ∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K)
    {u : Fin (m + 1) → apolarPiece F m}
    (hu : IsAltOrthBasis m (ℓ₀ * (ℓ₀ * linearProd x y)) u) :
    ((0 < (permutedMixedHessian d (m + 1) F x y).det) ↔
      ∀ α ∈ apolarPiece F (m + 1), apolarMk F (ℓ₀ * linearProd x y) * α = 0 → α ≠ 0 →
        0 < (-1 : ℝ) ^ (m + 1) * apolarTrace F (apolarMk F (linearProd x y) * α * α)) ∧
    (0 < (permutedMixedHessian d (m + 1) F x y).det →
      ∃ v : Fin (m + 2) → apolarPiece F (m + 1), IsAltOrthBasis (m + 1) (linearProd x y) v) := by
  obtain ⟨hu_li, hu_orth, hu_pos⟩ := hu; have hℓ₀_hom : ℓ₀.IsHomogeneous 1 := hK_hom ℓ₀ hℓ₀
  let L₀ := apolarMulLin (F := F) hℓ₀_hom m (m + 1) (by lia)
  let Ψ := apolarMulLin (F := F) (hℓ₀_hom.mul (isHomogeneous_linearProd x y)) (m + 1) (d - m)
    (by lia)
  have hcomp_inj : Function.Injective (Ψ.comp L₀) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Subtype.ext_iff, apolarMulLin_apply_coe,
      apolarMulLin_apply_coe, Submodule.coe_zero] at hw
    have eq_m : (d - 2 * (m + 1)) + 2 = d - 2 * m := by lia
    refine Subtype.ext ((satisfiesMixedSL_def d m F K).mp hSL_m m le_rfl
      (prependTwo eq_m ℓ₀ ℓ₀ fun s ↦ C (x s) * X 0 + C (y s) * X 1)
      (mem_prependTwo eq_m hℓ₀ hℓ₀ hxy) w.1 w.2 ?_)
    rw [prod_prependTwo eq_m, ← linearProd_def, map_mul, map_mul]
    rw [map_mul] at hw; linear_combination hw
  have hL₀_inj : Function.Injective L₀ := Function.Injective.of_comp (f := Ψ) hcomp_inj
  have hfin_prev : Module.finrank ℝ (apolarPiece F m) = m + 1 := by
    rw [finrank_apolarPiece_eq_min_spernerNumber hF (by lia), min_eq_left (by lia)]
  have hfin_targ : Module.finrank ℝ (apolarPiece F (d - m)) = m + 1 := by
    rw [finrank_apolarPiece_symm hF (by lia), hfin_prev]
  have hΨ_surj : Function.Surjective Ψ := Function.Surjective.of_comp (g := L₀)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_prev.trans hfin_targ.symm)).mp hcomp_inj)
  have hker_finrank : Module.finrank ℝ (LinearMap.ker Ψ) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top, hfin_targ,
      finrank_apolarPiece_eq_min_spernerNumber hF hk_half, min_eq_left (by lia)] at h1; lia
  obtain ⟨g_ker, hg_ne, hg_span⟩ := exists_span_of_finrank_eq_one (LinearMap.ker Ψ) hker_finrank
  let v_last : apolarPiece F (m + 1) := g_ker.1
  have hv_last_zero : apolarMk F (ℓ₀ * linearProd x y) * v_last.1 = 0 :=
    congrArg Subtype.val g_ker.2
  have hv_last_ne : v_last ≠ 0 := fun h0 ↦ hg_ne (Subtype.ext h0)
  have hdisj : LinearMap.range L₀ ⊓ LinearMap.ker Ψ = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro z ⟨⟨w, rfl⟩, hz_ker⟩
    simp [hcomp_inj (hz_ker.trans (map_zero (Ψ.comp L₀)).symm)]
  let v : Fin (m + 2) → apolarPiece F (m + 1) := Fin.snoc (fun a ↦ L₀ (u a)) v_last
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_castSucc] at hc; simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast_mem : c (Fin.last (m + 1)) • v_last ∈ LinearMap.range L₀ ⊓ LinearMap.ker Ψ :=
      ⟨⟨-∑ a : Fin (m + 1), c a.castSucc • u a, by
          rw [map_neg, map_sum]; simp only [map_smul]; exact (eq_neg_of_add_eq_zero_right hc).symm⟩,
        Submodule.smul_mem _ _ g_ker.2⟩
    rw [hdisj, Submodule.mem_bot] at hlast_mem
    have hc_last : c (Fin.last (m + 1)) = 0 := (smul_eq_zero.mp hlast_mem).resolve_right hv_last_ne
    rw [hc_last, zero_smul, add_zero] at hc; simp_rw [← map_smul L₀] at hc; rw [← map_sum] at hc
    exact fun b ↦ Fin.lastCases hc_last (Fintype.linearIndependent_iff.mp hu_li
      (fun a ↦ c a.castSucc) (hL₀_inj (by simpa using hc))) b
  let B : apolarPiece F (m + 1) → apolarPiece F (m + 1) → ℝ :=
    fun z₁ z₂ ↦ apolarTrace F (apolarMk F (linearProd x y) * z₁.1 * z₂.1)
  have hB_last : ∀ a : Fin (m + 1), B (L₀ (u a)) v_last = 0 := fun a ↦ by
    dsimp only [B]; rw [apolarMulLin_apply_coe, show apolarMk F (linearProd x y) *
      (apolarMk F ℓ₀ * (u a).1) * v_last.1 = (u a).1 * (apolarMk F (ℓ₀ * linearProd x y) * v_last.1)
      by rw [map_mul]; ring, hv_last_zero, mul_zero, map_zero]
  have hB_init_eq : ∀ a₁ a₂ : Fin (m + 1), B (L₀ (u a₁)) (L₀ (u a₂)) =
      apolarTrace F (apolarMk F (ℓ₀ * (ℓ₀ * linearProd x y)) * (u a₁).1 * (u a₂).1) :=
    fun a₁ a₂ ↦ by
      dsimp only [B]; rw [apolarMulLin_apply_coe, apolarMulLin_apply_coe]
      congr 1; rw [map_mul, map_mul]; ring
  have hB_orth : ∀ b₁ b₂ : Fin (m + 2), b₁ ≠ b₂ → B (v b₁) (v b₂) = 0 := by
    intro b₁ b₂; refine Fin.lastCases ?_ (fun a₁ ↦ ?_) b₁
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun a₂ _ ↦ ?_) b₂
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc]; dsimp only [B]; rw [mul_right_comm]
      exact hB_last a₂
    · refine Fin.lastCases (fun _ ↦ by simp [v, hB_last a₁]) (fun a₂ hne ↦ ?_) b₂
      simp only [v, Fin.snoc_castSucc, hB_init_eq]
      exact hu_orth a₁ a₂ (fun h ↦ hne (congrArg Fin.castSucc h))
  have hB_init_pos : ∀ a : Fin (m + 1), 0 < (-1 : ℝ) ^ a.1 * B (v a.castSucc) (v a.castSucc) :=
    fun a ↦ by simp only [v, Fin.snoc_castSucc, hB_init_eq]; exact hu_pos a
  let e := apolarMonomEquiv hF hk_half hk_sp
  let M_C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Matrix.of fun p b ↦ (e.symm (v b)) p
  have hMC_det : M_C.det ≠ 0 := by
    intro hdet0; obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine hc_ne (funext (Fintype.linearIndependent_iff.mp hv_li c (e.symm.injective ?_)))
    change e.symm.toLinearMap (∑ b : Fin (m + 2), c b • v b) = e.symm.toLinearMap 0
    rw [map_zero, map_sum]; ext p; have hp := congrFun hc0 p
    simp only [Matrix.mulVec, dotProduct, M_C, Matrix.of_apply, Pi.zero_apply] at hp
    simp only [map_smul, LinearEquiv.coe_toLinearMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]; simpa [mul_comm] using hp
  have hcong : M_Cᵀ * mixedHessian d (m + 1) F x y * M_C =
      Matrix.diagonal fun b ↦ B (v b) (v b) := by
    ext b₁ b₂
    have hEntry : (M_Cᵀ * mixedHessian d (m + 1) F x y * M_C) b₁ b₂ = B (v b₁) (v b₂) := by
      dsimp only [B]
      conv_rhs => rw [← e.apply_symm_apply (v b₁), ← e.apply_symm_apply (v b₂),
        apolarTrace_linearProd_apolarMonomEquiv]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M_C, Matrix.of_apply, Finset.sum_mul,
        mul_assoc]; rw [Finset.sum_comm]
    rw [hEntry]; by_cases hb : b₁ = b₂
    · subst hb; simp
    · rw [Matrix.diagonal_apply_ne _ hb, hB_orth b₁ b₂ hb]
  have hdet_rel : M_C.det ^ 2 * (permutedMixedHessian d (m + 1) F x y).det =
      (∏ a : Fin (m + 1), (-1 : ℝ) ^ a.1 * B (v a.castSucc) (v a.castSucc)) *
        ((-1 : ℝ) ^ (m + 1) * B v_last v_last) := by
    have h1 := congrArg Matrix.det hcong
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h1
    rw [permutedMixedHessian_def, Matrix.det_mul, Matrix.det_exchangeMatrix,
      show M_C.det ^ 2 * ((-1 : ℝ) ^ ((m + 2) / 2) * (mixedHessian d (m + 1) F x y).det) =
        (-1 : ℝ) ^ ((m + 2) / 2) * (M_C.det * (mixedHessian d (m + 1) F x y).det * M_C.det) by ring,
      h1, ← prod_neg_one_pow_fin, ← Finset.prod_mul_distrib, Fin.prod_univ_castSucc]; simp [v]
  have hMC_pos : 0 < M_C.det ^ 2 := sq_pos_of_ne_zero hMC_det
  have hprod_pos : 0 < ∏ a : Fin (m + 1), (-1 : ℝ) ^ a.1 * B (v a.castSucc) (v a.castSucc) :=
    Finset.prod_pos fun a _ ↦ hB_init_pos a
  have hdet_iff_last : 0 < (permutedMixedHessian d (m + 1) F x y).det ↔
      0 < (-1 : ℝ) ^ (m + 1) * B v_last v_last :=
    ⟨fun h ↦ pos_of_mul_pos_right (hdet_rel ▸ mul_pos hMC_pos h) hprod_pos.le,
      fun h ↦ pos_of_mul_pos_right (hdet_rel.symm ▸ mul_pos hprod_pos h) hMC_pos.le⟩
  refine ⟨hdet_iff_last.trans ?_, fun hdet_pos ↦ ⟨v, hv_li, hB_orth, ?_⟩⟩
  · refine ⟨fun hlast_pos α hα hprim hα_ne ↦ ?_,
      fun hall ↦ hall v_last.1 v_last.2 hv_last_zero (fun h0 ↦ hv_last_ne (Subtype.ext h0))⟩
    obtain ⟨c, hc⟩ := hg_span ⟨⟨α, hα⟩, Subtype.ext hprim⟩
    have hc_val : c • v_last.1 = α := congrArg Subtype.val (congrArg Subtype.val hc)
    have hc_ne : c ≠ 0 := fun hc0 ↦ hα_ne (by rw [← hc_val, hc0, zero_smul])
    rw [← hc_val, apolarTrace_smul_self, show (-1 : ℝ) ^ (m + 1) * (c ^ 2 *
      apolarTrace F (apolarMk F (linearProd x y) * v_last.1 * v_last.1)) =
      c ^ 2 * ((-1 : ℝ) ^ (m + 1) * B v_last v_last) by dsimp only [B]; ring]
    exact mul_pos (sq_pos_of_ne_zero hc_ne) hlast_pos
  · exact fun b ↦ Fin.lastCases (by simpa [v] using hdet_iff_last.mp hdet_pos)
      (fun a ↦ by simpa using hB_init_pos a) b

private def HRRIndHyp (d k : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (K : Set (MvPolynomial (Fin 2) ℝ)) : Prop :=
  (SatisfiesMixedHRR d k F K ↔ ∀ j ≤ k, ∀ x y : Fin (d - 2 * j) → ℝ,
      (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) → 0 < (permutedMixedHessian d j F x y).det) ∧
    (SatisfiesMixedHRR d k F K → ∀ x y : Fin (d - 2 * k) → ℝ,
      (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) →
      ∃ v : Fin (k + 1) → apolarPiece F k, IsAltOrthBasis k (linearProd x y) v)

private lemma satisfiesMixedHRR_zero_deg {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (hF : F.IsHomogeneous d)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (hK_ne : K.Nonempty) (hk_sp : 0 < spernerNumber d F) :
    HRRIndHyp d 0 F K := by
  have hF_ne : F ≠ 0 :=
    fun h0 ↦ Nat.not_lt_zero 0 (by rwa [h0, spernerNumber_eq_zero_iff.mpr rfl] at hk_sp)
  have h1_ne : apolarMk F 1 ≠ 0 := fun h0 ↦ hF_ne (by rwa [apolarMk_eq_zero_iff, map_one] at h0)
  have h1_mem : apolarMk F 1 ∈ apolarPiece F 0 :=
    mem_apolarPiece_iff.mpr ⟨1, isHomogeneous_one (Fin 2) ℝ, rfl⟩
  have hdet0 : ∀ x y : Fin (d - 2 * 0) → ℝ,
      (permutedMixedHessian d 0 F x y).det = apolarTrace F (apolarMk F (linearProd x y)) :=
    fun x y ↦ by rw [Matrix.det_fin_one, permutedMixedHessian_apply]; simp [monomBasis_def]
  have hiff0 : SatisfiesMixedHRR d 0 F K ↔ ∀ j ≤ 0, ∀ x y : Fin (d - 2 * j) → ℝ,
      (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) → 0 < (permutedMixedHessian d j F x y).det := by
    rw [satisfiesMixedHRR_def]; constructor
    · intro hHR j hj x y hxy; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      rcases hK_ne with ⟨ℓ₀, hℓ₀⟩
      have hdeg := (hK_hom ℓ₀ hℓ₀).mul (isHomogeneous_linearProd x y)
      have hprim1 : apolarMk F (ℓ₀ * ∏ s, (C (x s) * X 0 + C (y s) * X 1)) * apolarMk F 1 = 0 := by
        rw [← linearProd_def, apolarMk_eq_zero_iff.mpr (diffOp_eq_zero_of_lt hdeg hF (by lia)),
          zero_mul]
      have hpos := hHR 0 le_rfl ℓ₀ (fun s ↦ C (x s) * X 0 + C (y s) * X 1) hℓ₀ hxy
        (apolarMk F 1) h1_mem hprim1 h1_ne
      rwa [pow_zero, one_mul, map_one, mul_one, mul_one, ← linearProd_def, ← hdet0 x y] at hpos
    · intro hdet j hj ℓ₀ ℓ _ hℓ α hα _ hα_ne; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      obtain ⟨x, y, hxy, hprod_eq⟩ := coords_of_linear_tuple hK_hom hℓ
      let e := apolarMonomEquiv hF (Nat.zero_le _) hk_sp; let c : ℝ := e.symm ⟨α, hα⟩ 0
      have hα_eq : α = c • apolarMk F 1 := by
        have hv := congrArg Subtype.val (e.apply_symm_apply ⟨α, hα⟩)
        rw [apolarMonomEquiv_apply_coe, Fin.sum_univ_one] at hv
        simpa [c, monomBasis_def] using hv.symm
      have hc_ne : c ≠ 0 := fun hc0 ↦ hα_ne (by rw [hα_eq, hc0, zero_smul])
      have hpos := hdet 0 le_rfl x y hxy; rw [hdet0] at hpos
      rw [pow_zero, one_mul, hprod_eq, hα_eq, apolarTrace_smul_self, map_one, mul_one, mul_one]
      exact mul_pos (sq_pos_of_ne_zero hc_ne) hpos
  refine ⟨hiff0, fun hHR x y hxy ↦ ⟨fun _ ↦ ⟨apolarMk F 1, h1_mem⟩, ?_,
    fun a b hab ↦ absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) hab, fun a ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc b; rw [Fin.sum_univ_one] at hc
    rw [Fin.eq_zero b]; exact (smul_eq_zero.mp (congrArg Subtype.val hc)).resolve_right h1_ne
  · rw [Fin.eq_zero a]; simp only [Fin.val_zero, pow_zero, one_mul, map_one, mul_one, ← hdet0 x y]
    exact hiff0.mp hHR 0 le_rfl x y hxy

private lemma satisfiesMixedHRR_and_basis_below_sperner {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {K : Set (MvPolynomial (Fin 2) ℝ)} (hF : F.IsHomogeneous d)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (hK_ne : K.Nonempty) (k : ℕ) :
    k ≤ d / 2 → k < spernerNumber d F → HRRIndHyp d k F K := by
  induction k with
  | zero => exact fun _ hk_sp ↦ satisfiesMixedHRR_zero_deg hF hK_hom hK_ne hk_sp
  | succ m ih =>
    intro hk_half hk_sp; obtain ⟨ih_iff, ih_basis⟩ := ih (by lia) (by lia)
    have hstep_of {ℓ₀ : MvPolynomial (Fin 2) ℝ} (hℓ₀ : ℓ₀ ∈ K)
        {x y : Fin (d - 2 * (m + 1)) → ℝ} (hxy : ∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K)
        (hHR_m : SatisfiesMixedHRR d m F K) :=
      have hℓ₀_eq := (eq_linear_of_isHomogeneous_one (hK_hom ℓ₀ hℓ₀)).symm
      have eq_m : (d - 2 * (m + 1)) + 2 = d - 2 * m := by lia
      (ih_basis hHR_m (prependTwo eq_m (normCoeff 1 ℓ₀ 1) (normCoeff 1 ℓ₀ 1) x)
        (prependTwo eq_m (normCoeff 1 ℓ₀ 0) (normCoeff 1 ℓ₀ 0) y)
        (mem_linear_prependTwo eq_m (hℓ₀_eq.symm ▸ hℓ₀) hxy)).elim fun u hu ↦ by
        rw [linearProd_prependTwo eq_m, hℓ₀_eq] at hu
        exact hrr_step_decomp hF hk_half hk_sp hK_hom (hHR_m.satisfiesMixedSL ⟨ℓ₀, hℓ₀⟩) hℓ₀ hxy hu
    have hiff_succ : SatisfiesMixedHRR d (m + 1) F K ↔ ∀ j ≤ m + 1, ∀ x y : Fin (d - 2 * j) → ℝ,
        (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) → 0 < (permutedMixedHessian d j F x y).det := by
      constructor
      · intro hHR j hj x y hxy; have hHR_m := hHR.mono_deg (Nat.le_succ m)
        by_cases hjm : j ≤ m
        · exact ih_iff.mp hHR_m j hjm x y hxy
        · obtain rfl : j = m + 1 := by lia
          rcases hK_ne with ⟨ℓ₀, hℓ₀⟩
          refine (hstep_of hℓ₀ hxy hHR_m).1.mpr fun α hα hprim hα_ne ↦ ?_
          rw [linearProd_def] at hprim ⊢
          exact (satisfiesMixedHRR_def d (m + 1) F K).mp hHR (m + 1) le_rfl ℓ₀
            (fun s ↦ C (x s) * X 0 + C (y s) * X 1) hℓ₀ hxy α hα hprim hα_ne
      · intro hdet
        have hHR_m := ih_iff.mpr fun j hj x y hxy ↦ hdet j (Nat.le_succ_of_le hj) x y hxy
        rw [satisfiesMixedHRR_def]; intro j hj ℓ₀ ℓ hℓ₀ hℓ α hα hprim hα_ne
        by_cases hjm : j ≤ m
        · exact (satisfiesMixedHRR_def d m F K).mp hHR_m j hjm ℓ₀ ℓ hℓ₀ hℓ α hα hprim hα_ne
        · obtain rfl : j = m + 1 := by lia
          obtain ⟨x, y, hxy, hprod_eq⟩ := coords_of_linear_tuple hK_hom hℓ; rw [hprod_eq] at hprim ⊢
          exact (hstep_of hℓ₀ hxy hHR_m).1.mp (hdet (m + 1) le_rfl x y hxy) α hα hprim hα_ne
    refine ⟨hiff_succ, fun hHR x y hxy ↦ ?_⟩; rcases hK_ne with ⟨ℓ₀, hℓ₀⟩
    exact (hstep_of hℓ₀ hxy (hHR.mono_deg (Nat.le_succ m))).2
      (hiff_succ.mp hHR (m + 1) le_rfl x y hxy)

theorem satisfiesMixedHRR_iff_det_permutedMixedHessian_pos {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} {K : Set (MvPolynomial (Fin 2) ℝ)}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hK_hom : ∀ ℓ ∈ K, ℓ.IsHomogeneous 1) (hK_ne : K.Nonempty) :
    SatisfiesMixedHRR d i F K ↔ ∀ j ≤ i, j < spernerNumber d F → ∀ x y : Fin (d - 2 * j) → ℝ,
      (∀ s, C (x s) * X 0 + C (y s) * X 1 ∈ K) → 0 < (permutedMixedHessian d j F x y).det := by
  by_cases hs0 : spernerNumber d F = 0
  · refine ⟨fun _ _ _ hjs ↦ absurd (hs0 ▸ hjs) (Nat.not_lt_zero _), fun _ ↦ ?_⟩
    rw [spernerNumber_eq_zero_iff.mp hs0]; exact satisfiesMixedHRR_zero d i K
  · by_cases his : i < spernerNumber d F
    · exact (satisfiesMixedHRR_and_basis_below_sperner hF hK_hom hK_ne i hi his).1.trans
        ⟨fun h j hj _ ↦ h j hj, fun h j hj ↦ h j hj (lt_of_le_of_lt hj his)⟩
    · have hs_le : spernerNumber d F ≤ i := Nat.not_lt.mp his
      have hpred := (satisfiesMixedHRR_and_basis_below_sperner hF hK_hom hK_ne
        (spernerNumber d F - 1) (by lia) (by lia)).1
      exact (Iff.intro (fun h : SatisfiesMixedHRR d i F K ↦ h.mono_deg (by lia))
        (satisfiesMixedHRR_of_sperner_pred hF hi hK_hom hK_ne)).trans
        (hpred.trans ⟨fun h j _ hjs ↦ h j (by lia), fun h j hj ↦ h j (by lia) (by lia)⟩)

private lemma linear_eq_iff {a b a' b' : ℝ} :
    (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℝ) = C a' * X 0 + C b' * X 1 ↔
      a = a' ∧ b = b' :=
  ⟨fun h ↦ ⟨by simpa using congrArg (MvPolynomial.eval ![1, 0]) h,
      by simpa using congrArg (MvPolynomial.eval ![0, 1]) h⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

theorem satisfiesMixedHRR_stdOpenCone_iff {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    SatisfiesMixedHRR d i F stdOpenCone ↔ ∀ j ≤ i, j < spernerNumber d F →
      ∀ x y : Fin (d - 2 * j) → ℝ, (∀ s, 0 < x s ∧ 0 < y s) →
        0 < (permutedMixedHessian d j F x y).det := by
  rw [satisfiesMixedHRR_iff_det_permutedMixedHessian_pos hF hi
    (fun _ ↦ isHomogeneous_of_mem_stdOpenCone)
    ⟨C 1 * X 0 + C 1 * X 1, mem_stdOpenCone_iff.mpr ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩⟩]
  refine forall₄_congr fun j _ _ x ↦ forall_congr' fun y ↦ imp_congr_left
    (forall_congr' fun s ↦ mem_stdOpenCone_iff.trans
      ⟨fun ⟨_, _, ha, hb, heq⟩ ↦ (linear_eq_iff.mp heq).1 ▸ (linear_eq_iff.mp heq).2 ▸ ⟨ha, hb⟩,
        fun ⟨hx, hy⟩ ↦ ⟨x s, y s, hx, hy, rfl⟩⟩)

theorem satisfiesMixedHRR_stdClosedCone_iff {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    SatisfiesMixedHRR d i F stdClosedCone ↔ ∀ j ≤ i, j < spernerNumber d F →
      ∀ x y : Fin (d - 2 * j) → ℝ, (∀ s, 0 ≤ x s ∧ 0 ≤ y s ∧ (x s ≠ 0 ∨ y s ≠ 0)) →
        0 < (permutedMixedHessian d j F x y).det := by
  rw [satisfiesMixedHRR_iff_det_permutedMixedHessian_pos hF hi
    (fun _ ↦ isHomogeneous_of_mem_stdClosedCone) ⟨C 1 * X 0 + C 1 * X 1,
      stdOpenCone_subset_stdClosedCone (mem_stdOpenCone_iff.mpr
        ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩)⟩]
  refine forall₄_congr fun j _ _ x ↦ forall_congr' fun y ↦ imp_congr_left
    (forall_congr' fun s ↦ mem_stdClosedCone_iff.trans
      ⟨fun ⟨_, _, ha, hb, h0, heq⟩ ↦
          (linear_eq_iff.mp heq).1 ▸ (linear_eq_iff.mp heq).2 ▸ ⟨ha, hb, h0⟩,
        fun ⟨hx, hy, h0⟩ ↦ ⟨x s, y s, hx, hy, h0, rfl⟩⟩)

theorem isStrictlyHigherLorentzian_iff_isTotallyPositive_toeplitzMatrix {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsStrictlyHigherLorentzian d i F ↔ (toeplitzMatrix d i F).IsTotallyPositive := by
  rw [isStrictlyHigherLorentzian_def]; constructor
  · rintro ⟨_, hLor⟩
    rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors, Matrix.hasPosContiguousMinors_def]
    intro k i₀ j₀ hi₀ hj₀; cases k with
    | zero => simp
    | succ j =>
      let M := (toeplitzMatrix d i F).contiguousSubmatrix (j + 1) hi₀ hj₀
      have hj_le : j ≤ i := by lia
      obtain ⟨i₁, a, hi₁, ha, hMeq⟩ := (isConsecutiveSubmatrix_def _ _).mp
        ((isConsecutiveSubmatrix_toeplitzMatrix_le_iff F hj_le hi le_rfl M).mpr
          ((isConsecutiveSubmatrix_def _ _).mpr ⟨i₀, j₀, hi₀, hj₀, rfl⟩))
      have hi₁0 : i₁ = 0 := by lia
      have ha_le : a ≤ d - 2 * j := by lia
      have hsub_eq : M = (toeplitzMatrix d j F).contiguousSubmatrix (j + 1) (i₀ := 0) (j₀ := a)
          (by lia) (by lia) := by
        rw [hMeq]; ext p q; simp [Matrix.contiguousSubmatrix_apply, hi₁0]
      have hdet := congrArg Matrix.det
        (exchangeMatrix_mul_derivHessian_eq_contiguousSubmatrix F (by lia) ha_le)
      rw [Matrix.det_smul, Fintype.card_fin, ← hsub_eq] at hdet
      have hpos := hLor j hj_le a ha_le; rw [hdet] at hpos
      exact pos_of_mul_pos_right hpos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _).le
  · intro hTP; refine ⟨hF, fun j hj a ha ↦ ?_⟩
    have hTP_j := (isStronglyTotallyPositive_def d i F).mp
      ((isTotallyPositive_toeplitzMatrix_iff_isStronglyTotallyPositive F hi).mp hTP) j hj
    have hcontig := (Matrix.hasPosContiguousMinors_def _).mp
      ((Matrix.isTotallyPositive_iff_hasPosContiguousMinors _).mp hTP_j)
    rw [exchangeMatrix_mul_derivHessian_eq_contiguousSubmatrix F (by lia) ha,
      Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _)
      (hcontig (i₀ := 0) (j₀ := a) (by lia) (by lia))

private lemma det_permutedMixedHessian_pos_of_exists {d r : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hr : 2 * r ≤ d) (hTNN : (toeplitzMatrix d r F).IsTotallyNonnegRect)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 ≤ x s ∧ 0 ≤ y s)
    {K₀ : Fin (r + 1) → Fin (d - r + 1)} (hK₀ : StrictMono K₀)
    (hpos₀ : 0 < maxMinor (toeplitzMatrix d r F) K₀ *
      minor (weightedPathMat x y) (fun q ↦ (K₀ q).1 + r) (fun q ↦ r + q.1)) :
    0 < (permutedMixedHessian d r F x y).det := by
  rw [det_permutedMixedHessian_eq_sum_maxMinor F hr x y]
  refine mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _) ?_
  let S₀ : {s : Finset (Fin (d - r + 1)) // s.card = r + 1} :=
    ⟨Finset.univ.image K₀, by rw [Finset.card_image_of_injective _ hK₀.injective, Finset.card_fin]⟩
  have hS₀_emb : (S₀.1.orderEmbOfFin S₀.2 : Fin (r + 1) → Fin (d - r + 1)) = K₀ :=
    (StrictMono.range_inj_of_wellFoundedLT (S₀.1.orderEmbOfFin S₀.2).strictMono hK₀).mp
      (by rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ])
  let term : {s : Finset (Fin (d - r + 1)) // s.card = r + 1} → ℝ := fun S ↦
    maxMinor (toeplitzMatrix d r F) (S.1.orderEmbOfFin S.2) *
      minor (weightedPathMat x y) (fun q ↦ (S.1.orderEmbOfFin S.2 q).1 + r) (fun q ↦ r + q.1)
  refine lt_of_lt_of_le (by simpa only [term, hS₀_emb] using hpos₀)
    (Finset.single_le_sum (f := term) (fun S _ ↦ ?_) (Finset.mem_univ S₀))
  dsimp only [term]; rw [maxMinor_def]
  exact mul_nonneg (hTNN strictMono_id (S.1.orderEmbOfFin S.2).strictMono)
    (minor_weightedPathMat_nonneg_of_nonneg hr hxy (S.1.orderEmbOfFin S.2).strictMono)

theorem det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_rank_eq {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hr : 2 * r ≤ d)
    (hTNN : (toeplitzMatrix d r F).IsTotallyNonnegRect)
   (hrank : (toeplitzMatrix d r F).rank = r + 1)
    {x y : Fin (d - 2 * r) → ℝ} (hxy : ∀ s, 0 < x s ∧ 0 < y s) :
    0 < (permutedMixedHessian d r F x y).det := by
  obtain ⟨K₀, hK₀, hK₀_ne⟩ := exists_maxMinor_ne_zero_of_rank_eq (toeplitzMatrix d r F) hrank
  have hK₀_pos : 0 < maxMinor (toeplitzMatrix d r F) K₀ := by
    rw [maxMinor_def] at hK₀_ne ⊢; exact lt_of_le_of_ne (hTNN strictMono_id hK₀) hK₀_ne.symm
  exact det_permutedMixedHessian_pos_of_exists hr hTNN (fun s ↦ ⟨(hxy s).1.le, (hxy s).2.le⟩) hK₀
    (mul_pos hK₀_pos (minor_weightedPathMat_pos_of_pos hr hxy hK₀))

theorem isStrictlyHigherLorentzian_iff_satisfiesMixedHRR_stdClosedCone {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsStrictlyHigherLorentzian d i F ↔
      SatisfiesMixedHRR d i F stdClosedCone ∧ i < spernerNumber d F := by
  constructor
  · intro hLor
    have hTP := (isStrictlyHigherLorentzian_iff_isTotallyPositive_toeplitzMatrix hF hi).mp hLor
    have hSTP := (isStronglyTotallyPositive_def d i F).mp
      ((isTotallyPositive_toeplitzMatrix_iff_isStronglyTotallyPositive F hi).mp hTP)
    have his : i < spernerNumber d F := by
      have hdet_pos : 0 < minor (toeplitzMatrix d i F) id (Fin.castLE (by lia)) := by
        rw [minor_def]; exact hTP strictMono_id (Fin.castLEOrderEmb (by lia)).strictMono
      have hrank_ge : i + 1 ≤ (toeplitzMatrix d i F).rank := by
        by_contra hlt
        exact hdet_pos.ne' (minor_eq_zero_of_rank_lt (toeplitzMatrix d i F) (by lia) _ _)
      rw [rank_toeplitzMatrix_eq_min_spernerNumber hF hi] at hrank_ge; lia
    refine ⟨(satisfiesMixedHRR_stdClosedCone_iff hF hi).mpr fun j hj _ x y hxy ↦ ?_, his⟩
    have hr : 2 * j ≤ d := by lia
    have hTP_j := hSTP j hj
    obtain ⟨K₀, hK₀, hK₀_pos⟩ := exists_minor_weightedPathMat_pos_of_closedCone hr hxy
    have hmax_pos : 0 < maxMinor (toeplitzMatrix d j F) K₀ := by
      rw [maxMinor_def]; exact hTP_j strictMono_id hK₀
    exact det_permutedMixedHessian_pos_of_exists hr hTP_j.isTotallyNonnegRect
      (fun s ↦ ⟨(hxy s).1, (hxy s).2.1⟩) hK₀ (mul_pos hmax_pos hK₀_pos)
  · rintro ⟨hHR, his⟩; rw [isStrictlyHigherLorentzian_def]; refine ⟨hF, fun j hj a ha ↦ ?_⟩
    rw [derivHessian_eq_mixedHessian F ha, ← permutedMixedHessian_def]
    refine (satisfiesMixedHRR_stdClosedCone_iff hF hi).mp hHR j hj (lt_of_le_of_lt hj his) _ _
      fun s ↦ ?_
    by_cases hs : s.1 < a <;> simp [hs]

end RealRooted.BinaryLorentzian
