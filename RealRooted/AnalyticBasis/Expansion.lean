/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.AnalyticBasis.PartitionMinors
public import RealRooted.AnalyticBasis.Schur
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.StrictAnti
import Mathlib.Tactic.Ring

/-!
# Convergent Schur expansions of collocation determinants

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/InitialMinors.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.

We use the rising-power Vandermonde, positive at strictly increasing nodes, and require
convergence on a ball about the expansion center. Both corrections are needed for the
paper's initial-minor identities. Absolute convergence justifies grouping the terms
by Young diagrams.
-/

public section

open scoped ENNReal Matrix

namespace RealRooted.AnalyticBasis

/-- Translating all variables by a constant leaves `vandermondeDet` unchanged. -/
theorem vandermondeDet_sub_const {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) (a : R) :
    vandermondeDet (fun r ↦ y r - a) = vandermondeDet y := by
  simp only [vandermondeDet_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring
/-- If `g : ℝ → ℝ` has power series `p` on `Metric.eball a r`, then `p` equals the Taylor series
of `g` at `a`. -/
theorem hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) :
    p = FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k g a / k.factorial) := by
  have h1 : HasFPowerSeriesAt g p a := hg.hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ (fun k ↦ iteratedDeriv k g a / k.factorial)) a :=
    hg.analyticAt.hasFPowerSeriesAt
  exact h1.eq_formalMultilinearSeries h2

/-- Taylor series `HasSum` on the ball of convergence of a `HasFPowerSeriesOnBall`. -/
theorem hasSum_taylorSeries_of_hasFPowerSeriesOnBall {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) {y : ℝ} (hy : y ∈ Metric.eball a r) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k g a / k.factorial * (y - a) ^ k) (g y) := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hg
  have hs := hg.hasSum_sub hy
  rw [hp] at hs
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- Absolute summability of the Taylor series on the ball of convergence. -/
theorem summable_norm_taylorSeries_of_hasFPowerSeriesOnBall {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p a r) {y : ℝ} (hy : y ∈ Metric.eball a r) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k g a / k.factorial * (y - a) ^ k‖) := by
  have hp := hasFPowerSeriesOnBall_eq_ofScalars_iteratedDeriv hg
  have hball : y - a ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Metric.mem_eball, eDist_eq_eNorm_sub] at hy
    exact hy.trans_le hg.r_le
  have hs := p.summable_norm_apply hball
  rw [hp] at hs
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

/-- One-dimensional version of `HasFPowerSeriesOnBall.fderiv`: if `g : ℝ → ℝ` has a power series
on `Metric.eball a r`, then so does `deriv g` on the same ball. -/
theorem hasFPowerSeriesOnBall_deriv {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {a : ℝ}
    {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p a r) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (deriv g) q a r := by
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hderiv : deriv g = ev ∘ fderiv ℝ g := by
    ext x
    rfl
  rw [hderiv]
  exact ⟨_, ev.comp_hasFPowerSeriesOnBall hg.fderiv⟩

/-- Iterated derivatives of a function with a power series on `Metric.eball a r` also admit a
power series on `Metric.eball a r`. -/
theorem hasFPowerSeriesOnBall_iteratedDeriv {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ}
    {a : ℝ} {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p a r) (k : ℕ) :
    ∃ q : FormalMultilinearSeries ℝ ℝ ℝ, HasFPowerSeriesOnBall (iteratedDeriv k g) q a r := by
  induction k with
  | zero => exact ⟨p, by simpa only [iteratedDeriv_zero] using hg⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    rw [iteratedDeriv_succ]
    exact hasFPowerSeriesOnBall_deriv hq
/-- Bijection between pairs `(⟨η, hη⟩, σ)` of a strictly decreasing `j`-tuple of naturals and a
permutation `σ : Equiv.Perm (Fin j)`, and injective `j`-tuples `k : Fin j → ℕ`, via `η ∘ σ`. -/
private noncomputable def strictAntiPermEquivInj (j : ℕ) :
    {η : Fin j → ℕ // StrictAnti η} × Equiv.Perm (Fin j) ≃
      {k : Fin j → ℕ // Function.Injective k} where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun k :=
    ⟨⟨k.1 ∘ Tuple.sortDesc k.1, k.2.strictAnti_sortDesc⟩, (Tuple.sortDesc k.1)⁻¹⟩
  left_inv p := by
    have hτ : Tuple.sortDesc (p.1.1 ∘ p.2) = p.2⁻¹ := by
      refine StrictAnti.perm_eq (f := p.1.1 ∘ p.2)
        ((p.2.injective_comp p.1.1).mpr p.1.2.injective).strictAnti_sortDesc ?_
      simpa [Function.comp_assoc] using p.1.2
    ext m
    · simp [hτ]
    · simp [hτ]
  right_inv k := by
    ext m
    simp

/-- Bijection between Young diagrams with at most `j` rows and strictly decreasing `j`-tuples of
naturals, via `μ.betaNumber j`. -/
private noncomputable def youngDiagramLeEquivStrictAnti (j : ℕ) :
    {μ : YoungDiagram // μ.colLen 0 ≤ j} ≃ {η : Fin j → ℕ // StrictAnti η} where
  toFun μ := ⟨fun s : Fin j ↦ μ.1.betaNumber j s.1, μ.1.strictAnti_betaNumber j⟩
  invFun η :=
    let h := YoungDiagram.exists_eq_betaNumber_of_strictAnti η.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv μ := by
    ext1
    have h := YoungDiagram.exists_eq_betaNumber_of_strictAnti (μ.1.strictAnti_betaNumber j)
    refine YoungDiagram.eq_of_betaNumber_eq (Classical.choose_spec h).1 μ.2 fun s hs ↦ ?_
    exact (Classical.choose_spec h).2 ⟨s, hs⟩
  right_inv η := by
    ext s
    have h := YoungDiagram.exists_eq_betaNumber_of_strictAnti η.2
    exact (Classical.choose_spec h).2 s

/-- Step 1 of the expansion: expand `(collocationMatrix g y).det` as an absolutely convergent sum
over all multi-indices `k : Fin j → ℕ`. -/
private theorem det_collocationMatrix_hasSum_multiIndex {j : ℕ} (g : Fin j → ℝ → ℝ)
    (y : Fin j → ℝ) (a : ℝ)
    (hsum : ∀ m r : Fin j,
      HasSum (fun k : ℕ ↦ iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k) (g m (y r)))
    (habs : ∀ m r : Fin j,
      Summable (fun k : ℕ ↦ ‖iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k‖)) :
    HasSum
        (fun k : Fin j → ℕ ↦
          (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det)
        (collocationMatrix g y).det ∧
      Summable
        (fun k : Fin j → ℕ ↦
          ‖(∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det‖) := by
  have hσ_hasSum (σ : Equiv.Perm (Fin j)) :
      HasSum
        (fun k : Fin j → ℕ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin j, g m (y (σ m))) := by
    have hprod := TauCeti.hasSum_prod_of_summable_norm (f := fun m k ↦
        iteratedDeriv k (g m) a / k.factorial * (y (σ m) - a) ^ k)
      (fun m ↦ hsum m (σ m)) (fun m ↦ habs m (σ m))
    exact hprod.mul_left ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hσ_abs (σ : Equiv.Perm (Fin j)) :
      Summable (fun k : Fin j → ℕ ↦ ‖((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)‖) := by
    have hnorm := TauCeti.summable_norm_prod_of_summable_norm (f := fun m k ↦
        iteratedDeriv k (g m) a / k.factorial * (y (σ m) - a) ^ k)
      (fun m ↦ habs m (σ m))
    simpa only [norm_mul] using hnorm.mul_left ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖
  have hdet :
      (∑ σ : Equiv.Perm (Fin j),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin j, g m (y (σ m))) =
        (collocationMatrix g y).det := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [collocationMatrix_apply]
  have heq (k : Fin j → ℕ) :
      (∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)) =
        (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
          (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det := by
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    rw [← mul_assoc, mul_left_comm ((∏ m : Fin j, _)), mul_assoc]
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin j))))
    fun σ _ ↦ hσ_hasSum σ
  rw [hdet] at hsum_all
  have habs_all :
      Summable (fun k : Fin j → ℕ ↦ ‖∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial * (y (σ m) - a) ^ (k m)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sum_le Finset.univ _)
      (summable_sum fun σ _ ↦ hσ_abs σ)
  exact ⟨hsum_all.congr_fun (fun k ↦ (heq k).symm),
    habs_all.congr (fun k ↦ congrArg norm (heq k))⟩

/-- Helper identifying the `StrictAnti` beta-number summand with the `YoungDiagram` term
`V(y) * (C_μ⁻¹ * W_{g, a}^t[j, μ] * s_μ(y - a))`. -/
private theorem det_collocationMatrix_term_eq {j : ℕ} (g : Fin j → ℝ → ℝ) (y : Fin j → ℝ) (a : ℝ)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ j}) :
    (∏ m : Fin j, (((youngDiagramLeEquivStrictAnti j μ).1 m).factorial : ℝ)⁻¹) *
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ ((youngDiagramLeEquivStrictAnti j μ).1 m)).det *
        (Matrix.of fun s m : Fin j ↦
          iteratedDeriv ((youngDiagramLeEquivStrictAnti j μ).1 s) (g m) a).det =
      vandermondeDet y *
        ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
          infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
          schurEval μ.1 (fun r ↦ y r - a)) := by
  dsimp only [youngDiagramLeEquivStrictAnti, Equiv.coe_fn_mk]
  have hfact :
      (∏ m : Fin j, ((μ.1.betaNumber j m.1).factorial : ℝ)⁻¹) =
        (partitionFactorialProd j μ.1 : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib, partitionFactorialProd_eq_prod_betaNumber, Nat.cast_prod]
  have hwr :
      (Matrix.of fun s m : Fin j ↦ iteratedDeriv (μ.1.betaNumber j s.1) (g m) a).det =
        (-1 : ℝ) ^ (j * (j - 1) / 2) *
          infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 := by
    have hdet :=
      det_betaNumber_iteratedDeriv_eq_sign_mul_infinitePartitionMinor g a j j le_rfl le_rfl μ.1
    convert hdet using 2
    ext s m
    simp [zero_add]
  have hpow :
      (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (μ.1.betaNumber j m.1)).det =
        (-1 : ℝ) ^ (j * (j - 1) / 2) *
          (vandermondeDet y * schurEval μ.1 (fun r ↦ y r - a)) := by
    have hsub :
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (μ.1.betaNumber j m.1)) =
          (Matrix.of fun r s : Fin j ↦
            (y r - a) ^ (μ.1.rowLen (j - 1 - s.1) + s.1)).submatrix id Fin.revPerm := by
      ext r m
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        YoungDiagram.betaNumber_def]
      rw [show j - (m.1 + 1) = j - 1 - m.1 by lia,
        show j - 1 - (j - 1 - m.1) = m.1 by lia]
    rw [hsub, Matrix.det_permute', sign_fin_revPerm,
      det_risingExp_eq_vandermondeDet_mul_schurEval μ.2, vandermondeDet_sub_const]
    simp [Units.val_pow_eq_pow_val]
  rw [hfact, hwr, hpow]
  set ε : ℝ := (-1 : ℝ) ^ (j * (j - 1) / 2)
  have hε : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (partitionFactorialProd j μ.1 : ℝ)⁻¹ *
        (ε * (vandermondeDet y * schurEval μ.1 (fun r ↦ y r - a))) *
        (ε * infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1)
      = (ε * ε) * (vandermondeDet y *
          ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
            schurEval μ.1 (fun r ↦ y r - a))) := by ring
    _ = vandermondeDet y *
          ((partitionFactorialProd j μ.1 : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ.1 *
            schurEval μ.1 (fun r ↦ y r - a)) := by rw [hε, one_mul]

/-- The absolutely summable determinant term for a tuple of Taylor orders. -/
private noncomputable def taylorDetTerm {j : ℕ} (g : Fin j → ℝ → ℝ)
    (y : Fin j → ℝ) (a : ℝ) (k : Fin j → ℕ) : ℝ :=
  (∏ m : Fin j, iteratedDeriv (k m) (g m) a / (k m).factorial) *
    (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det

/-- Permuting distinct Taylor orders extracts the permutation sign and a common factorial. -/
private theorem taylorDetTerm_perm {j : ℕ} (g : Fin j → ℝ → ℝ)
    (y : Fin j → ℝ) (a : ℝ) (η : {η : Fin j → ℕ // StrictAnti η}) (σ : Equiv.Perm (Fin j)) :
      taylorDetTerm g y a (strictAntiPermEquivInj j (η, σ)).1 =
        (∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
          ((Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
            ((Equiv.Perm.sign σ : ℝ) *
              ∏ m : Fin j, iteratedDeriv (η.1 (σ m)) (g m) a)) := by
  have hmat :
      (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 (σ m))) =
        (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).submatrix id σ := by
    ext r m
    simp
  have hfact :
      (∏ m : Fin j, ((η.1 (σ m)).factorial : ℝ)⁻¹) =
        ∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹ :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  simp only [taylorDetTerm, strictAntiPermEquivInj, Equiv.coe_fn_mk, Function.comp_apply,
    div_eq_mul_inv, Finset.prod_mul_distrib, hfact, hmat, Matrix.det_permute']
  ring

/-- Group the absolutely convergent expansion by decreasing Taylor orders and permutations. -/
private theorem det_collocationMatrix_hasSum_strictAnti {j : ℕ} (g : Fin j → ℝ → ℝ)
    (y : Fin j → ℝ) (a : ℝ)
    (hsum : ∀ m r : Fin j,
      HasSum (fun k : ℕ ↦ iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k) (g m (y r)))
    (habs : ∀ m r : Fin j,
      Summable (fun k : ℕ ↦ ‖iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k‖)) :
    HasSum
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          (∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
            (Matrix.of fun t m : Fin j ↦ iteratedDeriv (η.1 t) (g m) a).det)
        (collocationMatrix g y).det ∧
      Summable
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          ‖(∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
            (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
            (Matrix.of fun t m : Fin j ↦ iteratedDeriv (η.1 t) (g m) a).det‖) := by
  obtain ⟨hsum1, habs1⟩ := det_collocationMatrix_hasSum_multiIndex g y a hsum habs
  let term1 := taylorDetTerm g y a
  have hsupp1 : ∀ k ∉ Set.range (Subtype.val :
      {k : Fin j → ℕ // Function.Injective k} → Fin j → ℕ), term1 k = 0 := by
    intro k hk
    by_contra hne0
    apply hk
    refine ⟨⟨k, ?_⟩, rfl⟩
    by_contra hninj
    obtain ⟨m₁, m₂, hkm, hne⟩ := by simpa [Function.Injective] using hninj
    have hdet0 : (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (k m)).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [hkm])
    exact hne0 (by simp [term1, taylorDetTerm, hdet0])
  have hsum2 :
      HasSum (fun k : {k : Fin j → ℕ // Function.Injective k} ↦ term1 k.1)
        (collocationMatrix g y).det :=
    (Subtype.val_injective.hasSum_iff hsupp1).mpr hsum1
  have habs2 :
      Summable (fun k : {k : Fin j → ℕ // Function.Injective k} ↦ ‖term1 k.1‖) :=
    habs1.subtype _
  have hsum3 := (strictAntiPermEquivInj j).hasSum_iff.mpr hsum2
  have habs3 := (strictAntiPermEquivInj j).summable_iff.mpr habs2
  have hfiber_eq := taylorDetTerm_perm g y a
  have hsum4 :
      HasSum
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          ∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1)
        (collocationMatrix g y).det :=
    hsum3.prod_fiberwise fun _ ↦ hasSum_fintype _
  have habs4 :
      Summable
        (fun η : {η : Fin j → ℕ // StrictAnti η} ↦
          ‖∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1‖) := by
    have hsig :
        Summable (fun p : Σ _ : {η : Fin j → ℕ // StrictAnti η}, Equiv.Perm (Fin j) ↦
          ‖term1 (strictAntiPermEquivInj j ⟨p.1, p.2⟩).1‖) :=
      (Equiv.sigmaEquivProd _ _).summable_iff.mpr habs3
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun η ↦ ?_) hsig.sigma
    have hle := norm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin j)))
      fun σ ↦ term1 (strictAntiPermEquivInj j (η, σ)).1
    simpa [tsum_fintype] using hle
  have hsum_strict (η : {η : Fin j → ℕ // StrictAnti η}) :
      (∑ σ : Equiv.Perm (Fin j), term1 (strictAntiPermEquivInj j (η, σ)).1) =
        (∏ m : Fin j, ((η.1 m).factorial : ℝ)⁻¹) *
          (Matrix.of fun r m : Fin j ↦ (y r - a) ^ (η.1 m)).det *
          (Matrix.of fun s m : Fin j ↦ iteratedDeriv (η.1 s) (g m) a).det := by
    dsimp only [term1]
    simp_rw [hfiber_eq, ← Finset.mul_sum]
    have hdet :
        (∑ σ : Equiv.Perm (Fin j),
            (Equiv.Perm.sign σ : ℝ) * ∏ m : Fin j, iteratedDeriv (η.1 (σ m)) (g m) a) =
          (Matrix.of fun s m : Fin j ↦ iteratedDeriv (η.1 s) (g m) a).det := by
      rw [Matrix.det_apply']
      simp
    rw [hdet]
    ring
  simp_rw [hsum_strict] at hsum4 habs4
  exact ⟨hsum4, habs4⟩

/-- Step 2–5 of the expansion: group injective multi-indices by strictly decreasing sequences
`η = μ.betaNumber j` and permutations `σ : Equiv.Perm (Fin j)`, identify the Wronskian and Schur
factors, and extend to all `μ : YoungDiagram`. -/
theorem det_collocationMatrix_hasSum_of_hasSum {j : ℕ} (g : Fin j → ℝ → ℝ) (y : Fin j → ℝ)
    (a : ℝ)
    (hsum : ∀ m r : Fin j,
      HasSum (fun k : ℕ ↦ iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k) (g m (y r)))
    (habs : ∀ m r : Fin j,
      Summable (fun k : ℕ ↦ ‖iteratedDeriv k (g m) a / k.factorial * (y r - a) ^ k‖)) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a)))
        (collocationMatrix g y).det ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a))‖) := by
  obtain ⟨hsum4, habs4⟩ := det_collocationMatrix_hasSum_strictAnti g y a hsum habs
  have hsum5 := (youngDiagramLeEquivStrictAnti j).hasSum_iff.mpr hsum4
  have habs5 := (youngDiagramLeEquivStrictAnti j).summable_iff.mpr habs4
  let termY : YoungDiagram → ℝ := fun μ ↦
    vandermondeDet y *
      ((partitionFactorialProd j μ : ℝ)⁻¹ *
        infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
        schurEval μ (fun r ↦ y r - a))
  have hsum6 : HasSum (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ j} ↦ termY μ.1)
      (collocationMatrix g y).det := by
    simpa only [Function.comp_def, det_collocationMatrix_term_eq] using hsum5
  have habs6 : Summable (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ j} ↦ ‖termY μ.1‖) := by
    simpa only [Function.comp_def, det_collocationMatrix_term_eq] using habs5
  have hsuppY : ∀ μ ∉ Set.range (Subtype.val :
      {μ : YoungDiagram // μ.colLen 0 ≤ j} → YoungDiagram), termY μ = 0 := by
    intro μ hμ
    by_contra hne0
    apply hμ
    refine ⟨⟨μ, ?_⟩, rfl⟩
    by_contra hlt
    have hschur0 : schurEval μ (fun r ↦ y r - a) = 0 :=
      schurEval_eq_zero_of_lt_colLen (not_le.mp hlt) _
    exact hne0 (by simp [termY, hschur0])
  have hsum7 : HasSum termY (collocationMatrix g y).det :=
    (Subtype.val_injective.hasSum_iff hsuppY).mp hsum6
  have hsuppYnorm : ∀ μ ∉ Set.range (Subtype.val :
      {μ : YoungDiagram // μ.colLen 0 ≤ j} → YoungDiagram), ‖termY μ‖ = 0 := by
    intro μ hμ
    rw [hsuppY μ hμ, norm_zero]
  have habs7 : Summable (fun μ ↦ ‖termY μ‖) :=
    (Subtype.val_injective.summable_iff hsuppYnorm).mp habs6
  exact ⟨hsum7, habs7⟩

/-- Master collocation determinant expansion under `HasFPowerSeriesOnBall` around `a`. -/
theorem det_collocationMatrix_hasSum {j : ℕ} {g : Fin j → ℝ → ℝ} {y : Fin j → ℝ} {a : ℝ}
    (hg : ∀ m : Fin j, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (g m) p a r ∧ ∀ k : Fin j, y k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a)))
        (collocationMatrix g y).det ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet y *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt g a)ᵀ j j le_rfl le_rfl μ *
              schurEval μ (fun r ↦ y r - a))‖) := by
  refine det_collocationMatrix_hasSum_of_hasSum g y a (fun m r ↦ ?_) (fun m r ↦ ?_)
  · obtain ⟨p, rad, hp, hy⟩ := hg m
    exact hasSum_taylorSeries_of_hasFPowerSeriesOnBall hp (hy r)
  · obtain ⟨p, rad, hp, hy⟩ := hg m
    exact summable_norm_taylorSeries_of_hasFPowerSeriesOnBall hp (hy r)
/-- Center-`a` initial minor expansion (`HasSum` and absolute summability) for
`\det M_{f, x}[i-j+1, …, i | 1, …, j]`. -/
theorem initialMinor_collocationMatrix_hasSum_at {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    {a : ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (leadingNodes f j (hji.trans hin) m) p a r ∧
        ∀ k : Fin j, initialNodes x j i hji hin k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (fun r ↦ initialNodes x j i hji hin r - a)))
        (initialMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (fun r ↦ initialNodes x j i hji hin r - a))‖) := by
  have hmin : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (leadingNodes f j (hji.trans hin)) a)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j j le_rfl (hji.trans hin) μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
  simp_rw [← hmin, initialMinor_collocationMatrix]
  exact det_collocationMatrix_hasSum hf

/-- Center-`a` transpose initial minor expansion (`HasSum` and absolute summability) for
`\det M_{f, x}^T[i-j+1, …, i | 1, …, j]`. -/
theorem initialTransposeMinor_collocationMatrix_hasSum_at {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} {a : ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (initialNodes f j i hji hin m) p a r ∧
        ∀ k : Fin j, leadingNodes x j (hji.trans hin) k ∈ Metric.eball a r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ *
              schurEval μ (fun r ↦ leadingNodes x j (hji.trans hin) r - a)))
        (initialTransposeMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ *
              schurEval μ (fun r ↦ leadingNodes x j (hji.trans hin) r - a))‖) := by
  have hmin : ∀ μ : YoungDiagram,
      infinitePartitionMinor (infiniteWronskianAt (initialNodes f j i hji hin) a)ᵀ
        j j le_rfl le_rfl μ =
      infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ := by
    intro μ
    rw [infinitePartitionMinor_def, infinitePartitionMinor_def]
    congr 1
    ext r k
    simp [initialNodes_apply, initialRowEmb_apply]
  simp_rw [← hmin, initialTransposeMinor_collocationMatrix]
  exact det_collocationMatrix_hasSum hf

/-- Initial minor expansion around `a = 0` (`HasSum` form):
`\det M_{f, x}[i-j+1, …, i | 1, …, j] = V(x_{i-j+1}, …, x_i) ∑_λ C_λ⁻¹ W_f^t[j, λ] s_λ(…)`. -/
theorem initialMinor_collocationMatrix_hasSum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (initialNodes x j i hji hin)))
        (initialMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (initialNodes x j i hji hin) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
              schurEval μ (initialNodes x j i hji hin))‖) := by
  have hsub : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (leadingNodes f j (hji.trans hin) m) p 0 r ∧
        ∀ k : Fin j, initialNodes x j i hji hin k ∈ Metric.eball 0 r := by
    intro m
    obtain ⟨p, r, hp, hx⟩ := hf (initialColEmb j (hji.trans hin) m)
    exact ⟨p, r, hp, fun k ↦ hx (initialRowEmb j i hji hin k)⟩
  simpa only [sub_zero, ← infiniteWronskian_def] using
    initialMinor_collocationMatrix_hasSum_at j i hji hin hsub

/-- Transpose initial minor expansion around `a = 0` (`HasSum` form):
`\det M_{f, x}^T[i-j+1, …, i | 1, …, j] = V(x_1, …, x_j) ∑_λ C_λ⁻¹ W_f^t[i, λ] s_λ(…)`. -/
theorem initialTransposeMinor_collocationMatrix_hasSum {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    HasSum
        (fun μ : YoungDiagram ↦
          vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
              schurEval μ (leadingNodes x j (hji.trans hin))))
        (initialTransposeMinor (collocationMatrix f x) j i hji hin) ∧
      Summable
        (fun μ : YoungDiagram ↦
          ‖vandermondeDet (leadingNodes x j (hji.trans hin)) *
            ((partitionFactorialProd j μ : ℝ)⁻¹ *
              infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
              schurEval μ (leadingNodes x j (hji.trans hin)))‖) := by
  have hsub : ∀ m : Fin j,
      ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (initialNodes f j i hji hin m) p 0 r ∧
        ∀ k : Fin j, leadingNodes x j (hji.trans hin) k ∈ Metric.eball 0 r := by
    intro m
    obtain ⟨p, r, hp, hx⟩ := hf (initialRowEmb j i hji hin m)
    exact ⟨p, r, hp, fun k ↦ hx (initialColEmb j (hji.trans hin) k)⟩
  simpa only [sub_zero, ← infiniteWronskian_def] using
    initialTransposeMinor_collocationMatrix_hasSum_at j i hji hin hsub

/-- Initial minor expansion around `a = 0` (`tsum` form). -/
theorem initialMinor_collocationMatrix_tsum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    initialMinor (collocationMatrix f x) j i hji hin =
      vandermondeDet (initialNodes x j i hji hin) *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ j j le_rfl (hji.trans hin) μ *
            schurEval μ (initialNodes x j i hji hin) := by
  rw [← (initialMinor_collocationMatrix_hasSum j i hji hin hf).1.tsum_eq, tsum_mul_left]

/-- Transpose initial minor expansion around `a = 0` (`tsum` form). -/
theorem initialTransposeMinor_collocationMatrix_tsum {n : ℕ} {f : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (hf : ∀ m : Fin n, ∃ (p : FormalMultilinearSeries ℝ ℝ ℝ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (f m) p 0 r ∧ ∀ k : Fin n, x k ∈ Metric.eball 0 r) :
    initialTransposeMinor (collocationMatrix f x) j i hji hin =
      vandermondeDet (leadingNodes x j (hji.trans hin)) *
        ∑' μ : YoungDiagram,
          (partitionFactorialProd j μ : ℝ)⁻¹ *
            infinitePartitionMinor (infiniteWronskian f)ᵀ j i hji hin μ *
            schurEval μ (leadingNodes x j (hji.trans hin)) := by
  rw [← (initialTransposeMinor_collocationMatrix_hasSum j i hji hin hf).1.tsum_eq, tsum_mul_left]

end RealRooted.AnalyticBasis
