module

import RealRooted.CauchyInterlacing.Inverse.BorderedHomeomorphism
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward
import RealRooted.CauchyInterlacing.Inverse.RankOneHomeomorphism
import RealRooted.CauchyInterlacing.Inverse.BorderedRegularity
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Inverse spectral interlacing: Converse

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/InverseInterlacingConverse.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators InnerProductSpace Matrix Topology

namespace RealRooted.LeiteTomei

section PerturbativeHelpers

private lemma continuous_tildeF_prod (n : ℕ) :
    Continuous (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦ tildeF q.1 q.2) := by
  let g : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n) →
      {A : Matrix (Fin n) (Fin n) ℝ // A.IsHermitian} :=
    fun q ↦ ⟨rankOnePerturb (Matrix.diagonal q.1) q.2,
      isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal q.1) q.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [rankOnePerturb_def, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, star_trivial]
    have hp : Continuous (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦ q.2 i * q.2 j) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact ((continuous_apply i).comp continuous_fst).add hp
    · simp only [hij, ↓reduceIte, zero_add]
      exact hp
  have hcont : Continuous (fun q : (Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      (g q).2.eigenvalues₀) :=
    Matrix.continuous_eigenvalues₀.comp hg
  refine (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  simp only [IsHermitian.eigenvaluesInc_def]
  exact (continuous_apply _).comp hcont

private lemma continuous_tildeG_prod (n : ℕ) :
    Continuous (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ tildeG q.1 q.2) := by
  let g : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) →
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ // A.IsHermitian} :=
    fun q ↦ ⟨borderedMatrix (Matrix.diagonal q.1) q.2.1 q.2.2,
      isHermitian_borderedMatrix (Matrix.isHermitian_diagonal q.1) q.2.1 q.2.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    cases hi : finSumFinEquiv.symm i with
    | inl i1 =>
      cases hj : finSumFinEquiv.symm j with
      | inl j1 =>
        have heq : (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            borderedMatrix (Matrix.diagonal q.1) q.2.1 q.2.2 i j) =
            fun q ↦ Matrix.diagonal q.1 i1 j1 := by
          funext q
          simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
        rw [heq]
        by_cases hij : i1 = j1
        · subst hij
          simp only [Matrix.diagonal_apply, ↓reduceIte]
          exact (continuous_apply i1).comp continuous_fst
        · simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
          exact continuous_const
      | inr j2 =>
        have heq : (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            borderedMatrix (Matrix.diagonal q.1) q.2.1 q.2.2 i j) =
            fun q ↦ q.2.1 i1 := by
          funext q
          simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i1).comp
          (continuous_fst.comp continuous_snd)
    | inr i2 =>
      cases hj : finSumFinEquiv.symm j with
      | inl j1 =>
        have heq : (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            borderedMatrix (Matrix.diagonal q.1) q.2.1 q.2.2 i j) =
            fun q ↦ q.2.1 j1 := by
          funext q
          simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
        rw [heq]
        exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j1).comp
          (continuous_fst.comp continuous_snd)
      | inr j2 =>
        have heq : (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            borderedMatrix (Matrix.diagonal q.1) q.2.1 q.2.2 i j) =
            fun q ↦ q.2.2 := by
          funext q
          simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
        rw [heq]
        exact continuous_snd.comp continuous_snd
  have hcont : Continuous (fun q : (Fin n → ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      (g q).2.eigenvalues₀) :=
    Matrix.continuous_eigenvalues₀.comp hg
  refine (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  simp only [IsHermitian.eigenvaluesInc_def]
  exact (continuous_apply _).comp hcont

private def perturbEps (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private lemma perturbEps_pos (m : ℕ) : 0 < perturbEps m := by
  dsimp only [perturbEps]
  positivity

private lemma perturbEps_le_one (m : ℕ) : perturbEps m ≤ 1 := by
  dsimp only [perturbEps]
  have h : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact div_le_one_of_le₀ h (by positivity)

private lemma tendsto_perturbEps : Tendsto perturbEps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def perturbShift (n m : ℕ) (i : Fin n) : ℝ :=
  ((i.1 : ℝ) + 1) * perturbEps m

private lemma perturbShift_nonneg (n m : ℕ) (i : Fin n) : 0 ≤ perturbShift n m i := by
  dsimp only [perturbShift]
  exact mul_nonneg (by positivity) (perturbEps_pos m).le

private lemma perturbShift_le (n m : ℕ) (i : Fin n) : perturbShift n m i ≤ n := by
  dsimp only [perturbShift]
  have hi : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.2
  calc ((i.1 : ℝ) + 1) * perturbEps m
      ≤ (n : ℝ) * 1 :=
        mul_le_mul hi (perturbEps_le_one m) (perturbEps_pos m).le (Nat.cast_nonneg n)
    _ = n := mul_one _

private lemma strictMono_perturbShift (n m : ℕ) : StrictMono (perturbShift n m) := by
  intro i j hij
  dsimp only [perturbShift]
  have hlt : (i.1 : ℝ) + 1 < (j.1 : ℝ) + 1 := by
    linarith [Nat.cast_lt (α := ℝ).mpr (Fin.lt_def.mp hij)]
  exact mul_lt_mul_of_pos_right hlt (perturbEps_pos m)

private def perturbLam {n : ℕ} (lam : Fin n → ℝ) (m : ℕ) (i : Fin n) : ℝ :=
  lam i + perturbShift n m i

private def perturbVec {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ μ j + perturbShift d m j)

private lemma strictMono_perturbLam {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam) (m : ℕ) :
    StrictMono (perturbLam lam m) := by
  intro i j hij
  exact add_lt_add_of_le_of_lt (hlam hij.le) (strictMono_perturbShift n m hij)

private lemma perturb_mem_polytopeF {n : ℕ} {lam : Fin n → ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ polytopeF lam) (m : ℕ) :
    perturbVec μ m ∈ polytopeF (perturbLam lam m) := by
  intro i
  refine ⟨?_, fun hi ↦ ?_⟩
  · change lam i + perturbShift n m i ≤ μ i + perturbShift n m i
    linarith [(hμ i).1]
  · have hshift : perturbShift n m i ≤ perturbShift n m ⟨i.1 + 1, hi⟩ :=
      (strictMono_perturbShift n m (by simp [Fin.lt_def])).le
    change μ i + perturbShift n m i ≤ lam ⟨i.1 + 1, hi⟩ + perturbShift n m ⟨i.1 + 1, hi⟩
    linarith [(hμ i).2 hi]

private lemma perturb_mem_polytopeG {n : ℕ} {lam : Fin n → ℝ}
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeG lam) (m : ℕ) :
    perturbVec μ m ∈ polytopeG (perturbLam lam m) := by
  intro i
  refine ⟨?_, ?_⟩
  · have hcast : perturbShift (n + 1) m i.castSucc = perturbShift n m i := rfl
    change μ i.castSucc + perturbShift (n + 1) m i.castSucc ≤ lam i + perturbShift n m i
    linarith [(hμ i).1]
  · have hsucc : perturbShift n m i ≤ perturbShift (n + 1) m i.succ := by
      dsimp only [perturbShift]
      have hle : (i.1 : ℝ) + 1 ≤ ((i.succ.1 : ℝ) + 1) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        linarith
      exact mul_le_mul_of_nonneg_right hle (perturbEps_pos m).le
    change lam i + perturbShift n m i ≤ μ i.succ + perturbShift (n + 1) m i.succ
    linarith [(hμ i).2]

private lemma tendsto_perturbLam {n : ℕ} (lam : Fin n → ℝ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    Tendsto (fun k ↦ perturbLam lam (φ k)) atTop (𝓝 lam) := by
  rw [tendsto_pi_nhds]
  intro i
  have heps : Tendsto (fun k ↦ ((i.1 : ℝ) + 1) * perturbEps (φ k)) atTop (𝓝 0) := by
    simpa using (tendsto_perturbEps.comp hφ.tendsto_atTop).const_mul ((i.1 : ℝ) + 1)
  simpa [perturbLam, perturbShift] using tendsto_const_nhds.add heps

private lemma tendsto_perturbVec {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) :
    Tendsto (fun k ↦ perturbVec μ (φ k)) atTop (𝓝 μ) := by
  have hpi : Tendsto (fun k ↦ fun j : Fin d ↦ μ j + perturbShift d (φ k) j) atTop (𝓝 μ.ofLp) := by
    rw [tendsto_pi_nhds]
    intro j
    have heps : Tendsto (fun k ↦ ((j.1 : ℝ) + 1) * perturbEps (φ k)) atTop (𝓝 0) := by
      simpa using (tendsto_perturbEps.comp hφ.tendsto_atTop).const_mul ((j.1 : ℝ) + 1)
    simpa [perturbShift] using tendsto_const_nhds.add heps
  exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.symm.continuous.tendsto
    μ.ofLp).comp hpi

private lemma perturbVec_norm_sq_le {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ‖perturbVec μ m‖ ^ 2 ≤ ∑ j : Fin d, (|μ j| + (d : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have habs : |perturbVec μ m j| ≤ |μ j| + (d : ℝ) := by
    have h1 : |μ j + perturbShift d m j| ≤ |μ j| + |perturbShift d m j| := abs_add_le _ _
    have h2 : |perturbShift d m j| ≤ (d : ℝ) := by
      rw [abs_of_nonneg (perturbShift_nonneg d m j)]
      exact perturbShift_le d m j
    have h3 : |perturbVec μ m j| = |μ j + perturbShift d m j| := rfl
    linarith
  have hnonneg : 0 ≤ |μ j| + (d : ℝ) := add_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← sq_abs]
  exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnonneg]; exact habs)

private lemma continuous_sum_euclidean {d : ℕ} :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, x j) := by
  have h : Continuous (∑ j : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
    Finset.sum_induction (fun j (x : EuclideanSpace ℝ (Fin d)) ↦ x j)
      (fun f ↦ Continuous f) (fun _ _ ha hb ↦ ha.add hb) continuous_const fun j _ ↦
      (EuclideanSpace.proj j).continuous
  convert h using 1
  ext x
  simp

private lemma continuous_sum_pi {d : ℕ} :
    Continuous (fun f : Fin d → ℝ ↦ ∑ i : Fin d, f i) := by
  have h : Continuous (∑ i : Fin d, fun f : Fin d → ℝ ↦ f i) :=
    Finset.sum_induction (fun i (f : Fin d → ℝ) ↦ f i)
      (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦
      continuous_apply i
  convert h using 1
  ext f
  simp

private lemma tildeF_perturb_mem_closedBall {n : ℕ} (lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (m : ℕ) (p : EuclideanSpace ℝ (Fin n))
    (hp : tildeF (perturbLam lam m) p = perturbVec μ m) :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt (∑ i : Fin n, μ i - ∑ i : Fin n, lam i)) := by
  have hsum := sum_mapF (Matrix.isHermitian_diagonal (perturbLam lam m)) p
  change ∑ i : Fin n, tildeF (perturbLam lam m) p i =
    RCLike.re (Matrix.diagonal (perturbLam lam m)).trace + ‖p‖ ^ 2 at hsum
  rw [hp] at hsum
  have htr : RCLike.re (Matrix.diagonal (perturbLam lam m)).trace =
      ∑ i : Fin n, perturbLam lam m i := by
    simp [Matrix.trace_diagonal]
  have hμsum : ∑ i : Fin n, perturbVec μ m i =
      (∑ i : Fin n, μ i) + ∑ i : Fin n, perturbShift n m i := by
    simpa [perturbVec] using Finset.sum_add_distrib
  have hlamsum : ∑ i : Fin n, perturbLam lam m i =
      (∑ i : Fin n, lam i) + ∑ i : Fin n, perturbShift n m i := by
    simpa [perturbLam] using Finset.sum_add_distrib
  have hnorm_sq : ‖p‖ ^ 2 = ∑ i : Fin n, μ i - ∑ i : Fin n, lam i := by
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p), hnorm_sq]

private lemma tildeG_perturb_mem_closedBall {n : ℕ} (lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin (n + 1))) (m : ℕ) (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hpc : tildeG (perturbLam lam m) (p, c) = perturbVec μ m) :
    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt ((∑ j : Fin (n + 1), (|μ j| + ((n + 1 : ℕ) : ℝ)) ^ 2) / 2)) := by
  have hnsq := norm_sq_mapG (Matrix.isHermitian_diagonal (perturbLam lam m)) p c
  change ‖tildeG (perturbLam lam m) (p, c)‖ ^ 2 =
    RCLike.re (Matrix.diagonal (perturbLam lam m) * Matrix.diagonal (perturbLam lam m)).trace +
      2 * ‖p‖ ^ 2 + c ^ 2 at hnsq
  rw [hpc] at hnsq
  have htr2_nonneg :
      0 ≤ RCLike.re
        (Matrix.diagonal (perturbLam lam m) * Matrix.diagonal (perturbLam lam m)).trace := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [RCLike.re_to_real, Matrix.trace_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hμ_le := perturbVec_norm_sq_le μ m
  have hcsq := sq_nonneg c
  have hnorm_le : ‖p‖ ^ 2 ≤ (∑ j : Fin (n + 1), (|μ j| + ((n + 1 : ℕ) : ℝ)) ^ 2) / 2 := by
    linarith
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt hnorm_le

private lemma tildeG_perturb_c_eq {n : ℕ} (lam : Fin n → ℝ)
    (μ : EuclideanSpace ℝ (Fin (n + 1))) (m : ℕ) (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hpc : tildeG (perturbLam lam m) (p, c) = perturbVec μ m) :
    c = (∑ j : Fin (n + 1), perturbVec μ m j) - ∑ i : Fin n, perturbLam lam m i := by
  have hsum := sum_mapG (Matrix.isHermitian_diagonal (perturbLam lam m)) p c
  change ∑ j : Fin (n + 1), tildeG (perturbLam lam m) (p, c) j =
    RCLike.re (Matrix.diagonal (perturbLam lam m)).trace + c at hsum
  rw [hpc] at hsum
  have htr : RCLike.re (Matrix.diagonal (perturbLam lam m)).trace =
      ∑ i : Fin n, perturbLam lam m i := by
    simp [Matrix.trace_diagonal]
  linarith

private lemma isCompact_closedBall_euclidean (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (Metric.closedBall x r) :=
  @isCompact_closedBall _ _ (FiniteDimensional.proper_rclike ℝ (EuclideanSpace ℝ (Fin d))) x r

private lemma firstCountable_euclidean (d : ℕ) :
    FirstCountableTopology (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isInducing.firstCountableTopology

private lemma t2Space_euclidean (d : ℕ) :
    T2Space (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isEmbedding.t2Space

private lemma tildeF_tendsto_of_tendsto {n : ℕ} {lam : Fin n → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {p : ℕ → EuclideanSpace ℝ (Fin n)} {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp : Tendsto (p ∘ φ) atTop (𝓝 p₀)) :
    Tendsto (fun k ↦ tildeF (perturbLam lam (φ k)) (p (φ k))) atTop (𝓝 (tildeF lam p₀)) :=
  ((continuous_tildeF_prod n).seqContinuous
    ((tendsto_perturbLam lam hφ).prodMk_nhds hp)).congr fun _ ↦ rfl

private lemma tildeG_tendsto_of_tendsto {n : ℕ} {lam : Fin n → ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {p : ℕ → EuclideanSpace ℝ (Fin n)} {p₀ : EuclideanSpace ℝ (Fin n)}
    {c : ℕ → ℝ} {c₀ : ℝ}
    (hp : Tendsto (p ∘ φ) atTop (𝓝 p₀)) (hc : Tendsto (c ∘ φ) atTop (𝓝 c₀)) :
    Tendsto (fun k ↦ tildeG (perturbLam lam (φ k)) (p (φ k), c (φ k))) atTop
      (𝓝 (tildeG lam (p₀, c₀))) :=
  ((continuous_tildeG_prod n).seqContinuous
    ((tendsto_perturbLam lam hφ).prodMk_nhds (hp.prodMk_nhds hc))).congr fun _ ↦ rfl

end PerturbativeHelpers

section ConverseTheorems

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma tildeF_interlacing_converse {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    {μ : EuclideanSpace ℝ (Fin n)} (hμ : μ ∈ polytopeF lam) :
    ∃ p ∈ stdOrthant n, tildeF lam p = μ := by
  obtain ⟨p, hp_mem, hp_eq⟩ : ∃ (p : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ m, p m ∈ stdOrthant n) ∧ (∀ m, tildeF (perturbLam lam m) (p m) = perturbVec μ m) := by
    have hex : ∀ m : ℕ, ∃ q ∈ stdOrthant n, tildeF (perturbLam lam m) q = perturbVec μ m := by
      intro m
      obtain ⟨e, _, _, he, _, _, _⟩ := tildeFHomeomorph (strictMono_perturbLam hlam m)
      let q := e.symm ⟨perturbVec μ m, perturb_mem_polytopeF hμ m⟩
      exact ⟨q.1, q.2, (he q).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
    choose p hp1 hp2 using hex
    exact ⟨p, hp1, hp2⟩
  obtain ⟨p₀, _, φ, hφ, hp_tendsto⟩ :=
    @IsCompact.tendsto_subseq _ _ (firstCountable_euclidean n) _ p
      (isCompact_closedBall_euclidean n 0 (Real.sqrt (∑ i : Fin n, μ i - ∑ i : Fin n, lam i)))
      fun m ↦ tildeF_perturb_mem_closedBall lam μ m (p m) (hp_eq m)
  have hp₀ : p₀ ∈ stdOrthant n :=
    (isClosed_stdOrthant n).mem_of_tendsto hp_tendsto (Eventually.of_forall fun k ↦ hp_mem (φ k))
  have hlim_lhs' : Tendsto (fun k ↦ perturbVec μ (φ k)) atTop (𝓝 (tildeF lam p₀)) :=
    (tildeF_tendsto_of_tendsto hφ hp_tendsto).congr fun k ↦ hp_eq (φ k)
  have : T2Space (EuclideanSpace ℝ (Fin n)) := t2Space_euclidean n
  exact ⟨p₀, hp₀, tendsto_nhds_unique hlim_lhs' (tendsto_perturbVec μ hφ)⟩

/-- **Standard interlacing theorem (converse direction)**: for any
`n × n` Hermitian matrix `S` with ascending eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}` and any
`μ ∈ polytopeF λ`, there exists `v ∈ 𝕜ⁿ` such that `S + v ⊗ v` has ascending eigenvalues `μ`. -/
theorem exists_mapF_eq_of_mem_polytopeF {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    {μ : EuclideanSpace ℝ (Fin n)}
    (hμ : μ ∈ polytopeF (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i))) :
    ∃ v : EuclideanSpace 𝕜 (Fin n), mapF S hS v = μ := by
  have hlam : Monotone (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) :=
    fun _ _ hij ↦ hS.eigenvaluesInc_mono (Fin.le_def.mpr hij)
  obtain ⟨p₀, _, htilde⟩ := tildeF_interlacing_converse hlam hμ
  obtain ⟨Q, hSQ⟩ := exists_eigenbasisMatrix hS
  exact ⟨orthantCoordMap Q hSQ.unitary p₀, (mapF_orthantCoordMap hSQ p₀).trans htilde⟩

private lemma tildeG_interlacing_converse {n : ℕ} {lam : Fin n → ℝ} (hlam : Monotone lam)
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeG lam) :
    ∃ (p : EuclideanSpace ℝ (Fin n)) (c : ℝ), tildeG lam (p, c) = μ := by
  obtain ⟨p, c, hpc_eq⟩ : ∃ (p : ℕ → EuclideanSpace ℝ (Fin n)) (c : ℕ → ℝ),
      ∀ m, tildeG (perturbLam lam m) (p m, c m) = perturbVec μ m := by
    have hex : ∀ m : ℕ, ∃ (q : EuclideanSpace ℝ (Fin n)) (d : ℝ),
        tildeG (perturbLam lam m) (q, d) = perturbVec μ m := by
      intro m
      obtain ⟨e, _, _, he, _, _, _⟩ := tildeGHomeomorph (strictMono_perturbLam hlam m)
      let q := e.symm ⟨perturbVec μ m, perturb_mem_polytopeG hμ m⟩
      exact ⟨q.1.1, q.1.2, (he q).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
    choose p c hpc using hex
    exact ⟨p, c, hpc⟩
  obtain ⟨p₀, _, φ, hφ, hp_tendsto⟩ :=
    @IsCompact.tendsto_subseq _ _ (firstCountable_euclidean n) _ p
      (isCompact_closedBall_euclidean n 0
        (Real.sqrt ((∑ j : Fin (n + 1), (|μ j| + ((n + 1 : ℕ) : ℝ)) ^ 2) / 2)))
      fun m ↦ tildeG_perturb_mem_closedBall lam μ m (p m) (c m) (hpc_eq m)
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ, c₀ = (∑ j : Fin (n + 1), μ j) - ∑ i : Fin n, lam i := ⟨_, rfl⟩
  have hc_tendsto : Tendsto (c ∘ φ) atTop (𝓝 c₀) := by
    have hμ_sum : Tendsto (fun k ↦ ∑ j : Fin (n + 1), perturbVec μ (φ k) j) atTop
        (𝓝 (∑ j : Fin (n + 1), μ j)) :=
      (continuous_sum_euclidean.tendsto μ).comp (tendsto_perturbVec μ hφ)
    have hlam_sum : Tendsto (fun k ↦ ∑ i : Fin n, perturbLam lam (φ k) i) atTop
        (𝓝 (∑ i : Fin n, lam i)) :=
      (continuous_sum_pi.tendsto lam).comp (tendsto_perturbLam lam hφ)
    rw [hc₀_eq]
    exact (hμ_sum.sub hlam_sum).congr fun k ↦ (tildeG_perturb_c_eq lam μ (φ k) _ _ (hpc_eq _)).symm
  have hlim_lhs' : Tendsto (fun k ↦ perturbVec μ (φ k)) atTop (𝓝 (tildeG lam (p₀, c₀))) :=
    (tildeG_tendsto_of_tendsto hφ hp_tendsto hc_tendsto).congr fun k ↦ hpc_eq (φ k)
  have : T2Space (EuclideanSpace ℝ (Fin (n + 1))) := t2Space_euclidean (n + 1)
  exact ⟨p₀, c₀, tendsto_nhds_unique hlim_lhs' (tendsto_perturbVec μ hφ)⟩

/-- **Cauchy interlacing theorem (converse direction)**: for any
`n × n` Hermitian matrix `S` with ascending eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}` and any
`μ ∈ polytopeG λ`, there exist `v ∈ 𝕜ⁿ` and `c : ℝ` such that the bordered matrix `T(v, c)` has
ascending eigenvalues `μ`. -/
theorem exists_mapG_eq_of_mem_polytopeG {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    {μ : EuclideanSpace ℝ (Fin (n + 1))}
    (hμ : μ ∈ polytopeG (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i))) :
    ∃ (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ), mapG S hS (v, c) = μ := by
  have hlam : Monotone (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) :=
    fun _ _ hij ↦ hS.eigenvaluesInc_mono (Fin.le_def.mpr hij)
  obtain ⟨p₀, c₀, htilde⟩ := tildeG_interlacing_converse hlam hμ
  obtain ⟨Q, hSQ⟩ := exists_eigenbasisMatrix hS
  exact ⟨orthantCoordMap Q hSQ.unitary p₀, c₀, (mapG_orthantCoordMap hSQ p₀ c₀).trans htilde⟩

/-- **Erratum counterexample for `c > 0` in Theorem the paper**: for `n = 1`, `S = 0`
(`1 × 1` complex zero matrix with eigenvalue `λ_0 = 0`), and `μ = (-2, 0)`, `μ` interlaces `λ`
(`-2 ≤ 0 ≤ 0`), yet any `1 × 1` bordered Hermitian matrix `T(v, c)` with eigenvalues `(-2, 0)` has
trace `c = -2 < 0`, so no solution exists with `0 < c`. -/
theorem not_exists_pos_corner_of_negative_trace :
    let S : Matrix (Fin 1) (Fin 1) ℂ := 0
    let hS : S.IsHermitian := Matrix.isHermitian_zero
    let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(-2 : ℝ), 0])
    μ ∈ polytopeG (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin 1).symm i)) ∧
      ¬ ∃ (v : EuclideanSpace ℂ (Fin 1)) (c : ℝ), 0 < c ∧ mapG S hS (v, c) = μ := by
  intro S hS μ
  have hSQ : IsEigenbasisMatrix S 1 (fun _ : Fin 1 ↦ (0 : ℝ)) :=
    ⟨Submonoid.one_mem _, by ext a b; simp [S]⟩
  have heig : ∀ i : Fin 1,
      hS.eigenvaluesInc (Fin.cast (Fintype.card_fin 1).symm i) = 0 :=
    eigenvaluesInc_of_eigenbasis (fun _ _ _ ↦ le_rfl) hSQ
  refine ⟨?_, ?_⟩
  · intro i
    simp only [heig]
    fin_cases i
    simp [μ]
  · rintro ⟨v, c, hc, hmap⟩
    have hsum := sum_mapG hS v c
    rw [hmap] at hsum
    have hμsum : ∑ i : Fin 2, μ i = -2 := by
      simp [Fin.sum_univ_two, μ]
    have htr : RCLike.re S.trace = 0 := by
      simp [S]
    linarith

end ConverseTheorems

end RealRooted.LeiteTomei
