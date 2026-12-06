module

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward
import RealRooted.CauchyInterlacing.Inverse.LocalDiffeomorphism
import RealRooted.CauchyInterlacing.Inverse.SimpleEigenvalueCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Inverse spectral interlacing: BorderedRegularity

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/BorderedRegularity.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace RealRooted.LeiteTomei

section BorderedEntriesAndHelpers

private lemma borderedMatrix_apply_castSucc_castSucc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (r s : Fin n) :
    borderedMatrix S v c (Fin.castSucc r) (Fin.castSucc s) = S r s := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_castSucc_last {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (r : Fin n) :
    borderedMatrix S v c (Fin.castSucc r) (Fin.last n) = v r := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_last_castSucc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (s : Fin n) :
    borderedMatrix S v c (Fin.last n) (Fin.castSucc s) = v s := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_last_last {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    borderedMatrix S v c (Fin.last n) (Fin.last n) = c := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma mulVec_borderedMatrix_castSucc {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (w : Fin (n + 1) → ℝ) (r : Fin n) :
    (borderedMatrix S v c *ᵥ w) (Fin.castSucc r) =
      (∑ s : Fin n, S r s * w s.castSucc) + v r * w (Fin.last n) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_castSucc_last]

private lemma mulVec_borderedMatrix_last {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (w : Fin (n + 1) → ℝ) :
    (borderedMatrix S v c *ᵥ w) (Fin.last n) =
      (∑ s : Fin n, v s * w s.castSucc) + c * w (Fin.last n) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    borderedMatrix_apply_last_castSucc, borderedMatrix_apply_last_last]

private lemma strictMono_fin_of_lt_succ {m : ℕ} {f : Fin (m + 1) → ℝ}
    (h : ∀ i : Fin m, f i.castSucc < f i.succ) : StrictMono f := by
  have hstep : ∀ (k d : ℕ) (hk : k + d + 1 < m + 1), f ⟨k, by lia⟩ < f ⟨k + d + 1, hk⟩ := by
    intro k d
    induction d with
    | zero => intro hk; exact h ⟨k, by lia⟩
    | succ d ih =>
      intro hk
      have h1 := ih (by lia)
      have h2 : f (⟨k + d + 1, by lia⟩ : Fin m).castSucc <
          f (⟨k + d + 1, by lia⟩ : Fin m).succ := h ⟨k + d + 1, by lia⟩
      exact h1.trans h2
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
  have hb : b = ⟨a.1 + d + 1, by lia⟩ := Fin.ext (by lia)
  rw [hb]
  exact hstep a.1 d (by lia)

private lemma exists_eigenvaluesInc_eq_of_eigenvector {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ≠ 0) {r : ℝ}
    (heig : M *ᵥ w.ofLp = r • w.ofLp) :
    ∃ k : Fin m, hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) = r := by
  let b := hM.eigenvectorBasis
  have hex : ∃ a : Fin m, ⟪b a, w⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hw
    have hrepr := (b.sum_repr w).symm
    simp only [OrthonormalBasis.repr_apply_apply] at hrepr
    rw [hrepr]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hall a, zero_smul]
  obtain ⟨a, ha⟩ := hex
  have hsym : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hM
  have hba : M.toEuclideanLin (b a) = hM.eigenvalues a • b a := by
    ext i
    exact congrFun (hM.mulVec_eigenvectorBasis a) i
  have hw_lin : M.toEuclideanLin w = r • w := by
    ext i
    exact congrFun heig i
  have hrel : hM.eigenvalues a * ⟪b a, w⟫_ℝ = r * ⟪b a, w⟫_ℝ := by
    calc hM.eigenvalues a * ⟪b a, w⟫_ℝ
        = ⟪hM.eigenvalues a • b a, w⟫_ℝ := by rw [inner_smul_left, conj_trivial]
      _ = ⟪M.toEuclideanLin (b a), w⟫_ℝ := by rw [hba]
      _ = ⟪b a, M.toEuclideanLin w⟫_ℝ := hsym (b a) w
      _ = ⟪b a, r • w⟫_ℝ := by rw [hw_lin]
      _ = r * ⟪b a, w⟫_ℝ := by rw [inner_smul_right]
  have hev : hM.eigenvalues a = r := mul_right_cancel₀ ha hrel
  let e : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let k : Fin m := Fin.cast (Fintype.card_fin m) (e.symm a).rev
  refine ⟨k, ?_⟩
  have hcast : Fin.cast (Fintype.card_fin m).symm k = (e.symm a).rev := by
    ext; simp [k]
  rw [hcast, hM.eigenvaluesInc_rev_eq_eigenvalues₀, ← hM.eigenvalues_apply_equivOfCardEq,
    e.apply_symm_apply, hev]

end BorderedEntriesAndHelpers

section EigenvalueCoincidence

/-- **Eigenvalue coincidence criterion (the paper (iv))**: for strictly
increasing `lam`, `tildeG lam (p, c)` shares the eigenvalue `lam i` with `Matrix.diagonal lam`
if and only if `p i = 0`. -/
theorem tildeG_eq_lambda_iff {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) (i : Fin n) :
    (∃ j : Fin (n + 1), tildeG lam (p, c) j = lam i) ↔ p i = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := borderedMatrix D p c
  have hT : T.IsHermitian := isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) p c
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, hw_norm, hw_eig⟩ := exists_unit_eigenvector_eigenvaluesInc hT j
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0, norm_zero] at hw_norm
      exact zero_ne_one hw_norm
    rw [tildeG_def, mapG_apply] at hj
    have hw_eig' : T *ᵥ w.ofLp = lam i • w.ofLp := by
      rwa [hj] at hw_eig
    by_cases hlast : w (Fin.last n) = 0
    · have hrow_top : ∀ r : Fin n, (lam r - lam i) * w r.castSucc = 0 := fun r ↦ by
        have hr := congrFun hw_eig' r.castSucc
        change (T *ᵥ w.ofLp) r.castSucc = lam i * w r.castSucc at hr
        rw [mulVec_borderedMatrix_castSucc] at hr
        have hdiag : ∑ s : Fin n, D r s * w s.castSucc = lam r * w r.castSucc := by
          simp [D, Matrix.diagonal_apply]
        rw [hdiag, hlast, mul_zero, add_zero] at hr
        linarith
      have hzero_ne : ∀ r : Fin n, r ≠ i → w r.castSucc = 0 := fun r hri ↦ by
        have hne : lam r - lam i ≠ 0 := sub_ne_zero.mpr (hlam.injective.ne hri)
        exact (mul_eq_zero.mp (hrow_top r)).resolve_left hne
      have hwi_ne : w i.castSucc ≠ 0 := by
        intro hwi0
        apply hw_ne
        ext a
        refine Fin.lastCases ?_ ?_ a
        · exact hlast
        · intro r
          by_cases hri : r = i
          · subst hri; exact hwi0
          · exact hzero_ne r hri
      have hrow_last := congrFun hw_eig' (Fin.last n)
      change (T *ᵥ w.ofLp) (Fin.last n) = lam i * w (Fin.last n) at hrow_last
      rw [mulVec_borderedMatrix_last, hlast, mul_zero, add_zero, mul_zero] at hrow_last
      rw [Finset.sum_eq_single i] at hrow_last
      · exact (mul_eq_zero.mp hrow_last).resolve_right hwi_ne
      · intro r _ hri
        rw [hzero_ne r hri, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hrow_i := congrFun hw_eig' i.castSucc
      change (T *ᵥ w.ofLp) i.castSucc = lam i * w i.castSucc at hrow_i
      rw [mulVec_borderedMatrix_castSucc] at hrow_i
      have hdiag : ∑ s : Fin n, D i s * w s.castSucc = lam i * w i.castSucc := by
        simp [D, Matrix.diagonal_apply]
      rw [hdiag] at hrow_i
      have hprod : p i * w (Fin.last n) = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_right hlast
  · intro hpi
    let e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i.castSucc 1
    have he_ne : e ≠ 0 := by
      intro he0
      have h1 : e i.castSucc = (0 : EuclideanSpace ℝ (Fin (n + 1))) i.castSucc :=
        congrFun (congrArg WithLp.ofLp he0) i.castSucc
      simp [e] at h1
    have he_eig : T *ᵥ e.ofLp = lam i • e.ofLp := by
      ext a
      refine Fin.lastCases ?_ ?_ a
      · rw [mulVec_borderedMatrix_last]
        simp only [e, PiLp.ofLp_single, Pi.single_apply, (Fin.castSucc_ne_last i).symm,
          ↓reduceIte, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp [hpi]
        · intro r _ hri
          have hne : r.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hri
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r
        rw [mulVec_borderedMatrix_castSucc]
        simp only [e, PiLp.ofLp_single, Pi.single_apply, (Fin.castSucc_ne_last i).symm,
          ↓reduceIte, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
        by_cases hri : r = i
        · subst hri
          simp [D, Matrix.diagonal_apply]
        · have hne : r.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hri
          simp [D, Matrix.diagonal_apply, hri, hne]
    obtain ⟨j, hj⟩ := exists_eigenvaluesInc_eq_of_eigenvector hT he_ne he_eig
    exact ⟨j, hj⟩

end EigenvalueCoincidence

section DomainAndInteriorProperties

/-- The closed convex domain `𝒪_I × ℝ` of the diagonal bordered spectral map `tildeG`. -/
def domainG (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  stdOrthant n ×ˢ Set.univ

@[simp]
theorem mem_domainG_iff (n : ℕ) (pc : EuclideanSpace ℝ (Fin n) × ℝ) :
    pc ∈ domainG n ↔ pc.1 ∈ stdOrthant n := by
  simp [domainG]

theorem isClosed_domainG (n : ℕ) : IsClosed (domainG n) :=
  (isClosed_stdOrthant n).prod isClosed_univ

theorem convex_domainG (n : ℕ) : Convex ℝ (domainG n) :=
  (convex_stdOrthant n).prod convex_univ

theorem interior_domainG (n : ℕ) :
    interior (domainG n) = interior (stdOrthant n) ×ˢ Set.univ := by
  rw [domainG, interior_prod_eq, interior_univ]

theorem frontier_domainG (n : ℕ) :
    frontier (domainG n) = frontier (stdOrthant n) ×ˢ Set.univ := by
  rw [(isClosed_domainG n).frontier_eq, interior_domainG, (isClosed_stdOrthant n).frontier_eq]
  ext ⟨p, c⟩
  simp [domainG]

/-- Every interior point of `domainG n` maps into the interior of `polytopeG lam`. -/
theorem tildeG_mem_interior_polytopeG_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {pc : EuclideanSpace ℝ (Fin n) × ℝ}
    (hpc : pc ∈ interior (domainG n)) :
    tildeG lam pc ∈ interior (polytopeG lam) := by
  rw [interior_domainG, Set.mem_prod, interior_stdOrthant] at hpc
  have hp_pos : ∀ i : Fin n, 0 < pc.1 i := hpc.1
  let D := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  have hfwd := cauchy_interlacing_forward hD pc.1 pc.2
  have heig : (fun i : Fin n ↦ hD.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = lam := by
    ext i
    rw [hD.eigenvaluesInc_diagonal hlam.monotone]
    rfl
  have hmem : tildeG lam pc ∈ polytopeG lam := by
    simpa only [tildeG_def, heig] using hfwd
  rw [interior_polytopeG]
  intro i
  have hpi_ne : pc.1 i ≠ 0 := (hp_pos i).ne'
  refine ⟨lt_of_le_of_ne (hmem i).1 ?_, lt_of_le_of_ne (hmem i).2 ?_⟩
  · intro heq
    exact hpi_ne ((tildeG_eq_lambda_iff hlam pc.1 pc.2 i).mp ⟨i.castSucc, heq⟩)
  · intro heq
    exact hpi_ne ((tildeG_eq_lambda_iff hlam pc.1 pc.2 i).mp ⟨i.succ, heq.symm⟩)

/-- **Simplicity on the interior (the paper (i), `𝒟_d ⊆ ∂𝒟`)**: for strictly
increasing `lam`, `tildeG lam pc` has simple (strictly increasing) spectrum at every
`pc ∈ interior (domainG n)`. -/
theorem strictMono_tildeG_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {pc : EuclideanSpace ℝ (Fin n) × ℝ}
    (hpc : pc ∈ interior (domainG n)) :
    StrictMono (tildeG lam pc) := by
  have hint := tildeG_mem_interior_polytopeG_of_mem_interior hlam hpc
  rw [interior_polytopeG] at hint
  exact strictMono_fin_of_lt_succ fun i ↦ (hint i).1.trans (hint i).2

/-- **Hypothesis (H3) for `tildeG`**: for strictly increasing `lam`, there
exists `pc ∈ interior (domainG n)` such that `tildeG lam pc ∈ interior (polytopeG lam)`. -/
theorem exists_mem_interior_tildeG_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) :
    ∃ pc ∈ interior (domainG n), tildeG lam pc ∈ interior (polytopeG lam) := by
  let pc₀ : EuclideanSpace ℝ (Fin n) × ℝ := (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)), 0)
  have hpc₀ : pc₀ ∈ interior (domainG n) := by
    rw [interior_domainG, Set.mem_prod, interior_stdOrthant]
    exact ⟨fun _ ↦ by simp [pc₀], trivial⟩
  exact ⟨pc₀, hpc₀, tildeG_mem_interior_polytopeG_of_mem_interior hlam hpc₀⟩

/-- **Hypothesis (H5) for `tildeG`**: `tildeG lam` maps `interior (domainG n)` disjointly from
`frontier (polytopeG lam)`. -/
theorem tildeG_notMem_frontier_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {pc : EuclideanSpace ℝ (Fin n) × ℝ}
    (hpc : pc ∈ interior (domainG n)) :
    tildeG lam pc ∉ frontier (polytopeG lam) := by
  have hint := tildeG_mem_interior_polytopeG_of_mem_interior hlam hpc
  rw [(isClosed_polytopeG lam).frontier_eq]
  intro hfr
  exact hfr.2 hint

end DomainAndInteriorProperties

section Properness

/-- **Hypothesis (H1) for `tildeG`**: the restriction of `tildeG lam` to `domainG n` is a proper
map. -/
theorem isProperMap_tildeG {n : ℕ} (lam : Fin n → ℝ) :
    IsProperMap ((domainG n).domRestrict (tildeG lam)) := by
  refine isProperMap_domRestrict_of_isBounded_preimage (isClosed_domainG n)
    (continuous_tildeG lam).continuousOn fun B hB ↦ ?_
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  let C : ℝ := max R 0
  have hC_nonneg : 0 ≤ C := le_max_right R 0
  have hBC : ∀ μ ∈ B, ‖μ‖ ≤ C := fun μ hμ ↦ (hR μ hμ).trans (le_max_left R 0)
  let M : ℝ :=
    max (Real.sqrt ((C ^ 2 + ∑ k : Fin n, lam k ^ 2) / 2))
      ((n + 1 : ℝ) * C + ∑ k : Fin n, |lam k|)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, fun pc ⟨_, hpcB⟩ ↦ ?_⟩
  let μ : EuclideanSpace ℝ (Fin (n + 1)) := tildeG lam pc
  have hμC : ‖μ‖ ≤ C := hBC μ hpcB
  have hμ_coord : ∀ j : Fin (n + 1), |μ j| ≤ C := fun j ↦
    (PiLp.norm_apply_le μ j).trans hμC
  let D := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  have hsum : ∑ j : Fin (n + 1), μ j = (∑ k : Fin n, lam k) + pc.2 := by
    have hs := sum_mapG hD pc.1 pc.2
    simpa [μ, tildeG_def, D, Matrix.trace_diagonal] using hs
  have hc_abs : |pc.2| ≤ (n + 1 : ℝ) * C + ∑ k : Fin n, |lam k| := by
    have hceq : pc.2 = (∑ j : Fin (n + 1), μ j) - ∑ k : Fin n, lam k := by linarith
    rw [hceq]
    calc |(∑ j : Fin (n + 1), μ j) - ∑ k : Fin n, lam k|
        ≤ |∑ j : Fin (n + 1), μ j| + |∑ k : Fin n, lam k| := abs_sub _ _
      _ ≤ (∑ j : Fin (n + 1), |μ j|) + ∑ k : Fin n, |lam k| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ : Fin (n + 1), C) + ∑ k : Fin n, |lam k| :=
          add_le_add_left (Finset.sum_le_sum fun j _ ↦ hμ_coord j) _
      _ = (n + 1 : ℝ) * C + ∑ k : Fin n, |lam k| := by
          simp [Finset.sum_const, Fintype.card_fin, Nat.cast_add]
  have hnorm_sq : ‖μ‖ ^ 2 = (∑ k : Fin n, lam k ^ 2) + 2 * ‖pc.1‖ ^ 2 + pc.2 ^ 2 := by
    have hn := norm_sq_mapG hD pc.1 pc.2
    have htr2 : (D * D).trace = ∑ k : Fin n, lam k ^ 2 := by
      simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]
    simpa [μ, tildeG_def, htr2] using hn
  have hp_norm : ‖pc.1‖ ≤ Real.sqrt ((C ^ 2 + ∑ k : Fin n, lam k ^ 2) / 2) := by
    have hμsq : ‖μ‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg μ]
    have hsum_nonneg : 0 ≤ ∑ k : Fin n, lam k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (lam k)
    have hpsq : ‖pc.1‖ ^ 2 ≤ (C ^ 2 + ∑ k : Fin n, lam k ^ 2) / 2 := by
      nlinarith [sq_nonneg pc.2]
    exact Real.le_sqrt_of_sq_le hpsq
  rw [Prod.norm_def]
  exact max_le (hp_norm.trans (le_max_left _ _))
    ((Real.norm_eq_abs pc.2).le.trans (hc_abs.trans (le_max_right _ _)))

end Properness

section SmoothnessAndJacobian

private def borderDiagLin (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun dpc := borderedMatrix 0 dpc.1 dpc.2
  map_add' x y := by
    ext a b
    refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
      simp [borderedMatrix_apply_last_last, borderedMatrix_apply_last_castSucc,
        borderedMatrix_apply_castSucc_last, borderedMatrix_apply_castSucc_castSucc]
  map_smul' r x := by
    ext a b
    refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
      simp [borderedMatrix_apply_last_last, borderedMatrix_apply_last_castSucc,
        borderedMatrix_apply_castSucc_last, borderedMatrix_apply_castSucc_castSucc]

private def borderDiagCLM (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (borderDiagLin n).toContinuousLinearMap

private lemma borderDiagCLM_apply {n : ℕ} (dpc : EuclideanSpace ℝ (Fin n) × ℝ) :
    borderDiagCLM n dpc = borderedMatrix 0 dpc.1 dpc.2 := rfl

private lemma borderedMatrix_diagonal_eq_add {n : ℕ} (lam : Fin n → ℝ)
    (pc : EuclideanSpace ℝ (Fin n) × ℝ) :
    borderedMatrix (Matrix.diagonal lam) pc.1 pc.2 =
      borderedMatrix (Matrix.diagonal lam) 0 0 + borderDiagCLM n pc := by
  ext a b
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b <;>
    simp [borderDiagCLM_apply, borderedMatrix_apply_last_last, borderedMatrix_apply_last_castSucc,
      borderedMatrix_apply_castSucc_last, borderedMatrix_apply_castSucc_castSucc]

private lemma contDiff_borderedMatrix_diagonal {n : ℕ} (lam : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦
      borderedMatrix (Matrix.diagonal lam) pc.1 pc.2) := by
  have heq : (fun pc : EuclideanSpace ℝ (Fin n) × ℝ ↦
      borderedMatrix (Matrix.diagonal lam) pc.1 pc.2) =
      fun pc ↦ borderedMatrix (Matrix.diagonal lam) 0 0 + borderDiagCLM n pc :=
    funext (borderedMatrix_diagonal_eq_add lam)
  rw [heq]
  exact contDiff_const.add (borderDiagCLM n).contDiff

private lemma hasFDerivAt_borderedMatrix_diagonal {n : ℕ} (lam : Fin n → ℝ)
    (pc : EuclideanSpace ℝ (Fin n) × ℝ) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
      borderedMatrix (Matrix.diagonal lam) x.1 x.2) (borderDiagCLM n) pc := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦
      borderedMatrix (Matrix.diagonal lam) x.1 x.2) =
      fun x ↦ borderedMatrix (Matrix.diagonal lam) 0 0 + borderDiagCLM n x :=
    funext (borderedMatrix_diagonal_eq_add lam)
  rw [heq]
  exact (borderDiagCLM n).hasFDerivAt.const_add (borderedMatrix (Matrix.diagonal lam) 0 0)

private lemma strictMono_eigenvaluesInc_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {pc : EuclideanSpace ℝ (Fin n) × ℝ}
    (hpc : pc ∈ interior (domainG n)) :
    StrictMono
      (isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) pc.1 pc.2).eigenvaluesInc := by
  have hst := strictMono_tildeG_of_mem_interior hlam hpc
  intro a b hab
  let a' : Fin (n + 1) := Fin.cast (Fintype.card_fin (n + 1)) a
  let b' : Fin (n + 1) := Fin.cast (Fintype.card_fin (n + 1)) b
  have hab' : a' < b' := Fin.lt_def.mpr (Fin.lt_def.mp hab)
  have hlt := hst hab'
  simpa only [tildeG_def, mapG_apply, a', b', Fin.cast_cast, Fin.cast_eq_self] using hlt

/-- **Smoothness of `tildeG` on the interior**: for strictly
increasing `lam`, `tildeG lam` is `C^⊤` on `interior (domainG n)`. -/
theorem contDiffOn_tildeG_interior {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ContDiffOn ℝ ⊤ (tildeG lam) (interior (domainG n)) := by
  intro pc hpc
  let A : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ borderedMatrix (Matrix.diagonal lam) x.1 x.2
  have hA : ∀ x, (A x).IsHermitian := fun x ↦
    isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) x.1 x.2
  have hsimple : StrictMono (hA pc).eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hpc
  have hpi : ContDiffAt ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦ (tildeG lam x).ofLp) pc := by
    rw [contDiffAt_pi]
    intro j
    exact contDiffAt_eigenvaluesInc_of_simple hA (contDiff_borderedMatrix_diagonal lam).contDiffAt
      hsimple j
  exact ((WithLp.linearEquiv 2 ℝ
    (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.symm.contDiff.contDiffAt.comp pc
    hpi).contDiffWithinAt

/-- **Hellmann–Feynman derivative formula for `tildeG`**: at
any interior point `pc ∈ interior (domainG n)` and for any orthonormal eigenbasis `w` of
`borderedMatrix (Matrix.diagonal lam) pc.1 pc.2`, the `j`-th directional derivative of
`tildeG lam` is `(w j (Fin.last n)) * ⟪w j, WithLp.toLp 2 (Fin.snoc (2 * dpc.1.ofLp) dpc.2)⟫_ℝ`. -/
theorem fderiv_tildeG_apply {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {pc : EuclideanSpace ℝ (Fin n) × ℝ} (hpc : pc ∈ interior (domainG n))
    {w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hw_norm : ∀ j, ‖w j‖ = 1)
    (hw_eig : ∀ j,
      borderedMatrix (Matrix.diagonal lam) pc.1 pc.2 *ᵥ (w j).ofLp =
        tildeG lam pc j • (w j).ofLp)
    (dpc : EuclideanSpace ℝ (Fin n) × ℝ) (j : Fin (n + 1)) :
    (fderiv ℝ (tildeG lam) pc dpc) j =
      (w j (Fin.last n)) * ⟪w j, WithLp.toLp 2 (Fin.snoc (2 * dpc.1.ofLp) dpc.2)⟫_ℝ := by
  let A : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ borderedMatrix (Matrix.diagonal lam) x.1 x.2
  have hA : ∀ x, (A x).IsHermitian := fun x ↦
    isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) x.1 x.2
  have hsimple : StrictMono (hA pc).eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hpc
  have hfderiv_pi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) × ℝ ↦ (tildeG lam x).ofLp)
      (ContinuousLinearMap.pi fun r ↦ hellmannFeynmanCLM (w r) (borderDiagCLM n)) pc :=
    hasFDerivAt_pi.mpr fun r ↦
      hasFDerivAt_eigenvaluesInc_of_hasFDerivAt hA
        (contDiff_borderedMatrix_diagonal lam).contDiffAt
        (hasFDerivAt_borderedMatrix_diagonal lam pc) hsimple r (hw_norm r) (hw_eig r)
  let toLpCLE := (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hfderiv_all : HasFDerivAt (tildeG lam)
      (toLpCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦ hellmannFeynmanCLM (w r) (borderDiagCLM n))) pc :=
    toLpCLE.hasFDerivAt.comp pc hfderiv_pi
  rw [hfderiv_all.fderiv]
  change hellmannFeynmanCLM (w j) (borderDiagCLM n) dpc = _
  rw [hellmannFeynmanCLM_apply_eq_dotProduct, borderDiagCLM_apply]
  have hdot : (w j).ofLp ⬝ᵥ (borderedMatrix 0 dpc.1 dpc.2 *ᵥ (w j).ofLp) =
      (∑ r : Fin n, w j r.castSucc * (dpc.1 r * w j (Fin.last n))) +
        w j (Fin.last n) *
          ((∑ s : Fin n, dpc.1 s * w j s.castSucc) + dpc.2 * w j (Fin.last n)) := by
    simp only [dotProduct, Fin.sum_univ_castSucc, mulVec_borderedMatrix_castSucc,
      mulVec_borderedMatrix_last, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  have hinner : ⟪w j, WithLp.toLp 2 (Fin.snoc (2 * dpc.1.ofLp) dpc.2)⟫_ℝ =
      (∑ r : Fin n, w j r.castSucc * (2 * dpc.1 r)) + w j (Fin.last n) * dpc.2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.mul_apply, Pi.ofNat_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _) (mul_comm _ _)
  rw [hdot, hinner]
  have hsum_eq : (∑ r : Fin n, w j r.castSucc * (2 * dpc.1 r)) =
      2 * ∑ r : Fin n, w j r.castSucc * dpc.1 r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hsum_comm : (∑ s : Fin n, dpc.1 s * w j s.castSucc) =
      ∑ r : Fin n, w j r.castSucc * dpc.1 r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hsum_left : (∑ r : Fin n, w j r.castSucc * (dpc.1 r * w j (Fin.last n))) =
      w j (Fin.last n) * ∑ r : Fin n, w j r.castSucc * dpc.1 r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum_eq, hsum_comm, hsum_left]
  ring

private def snocTwoLin (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun dpc := WithLp.toLp 2 (Fin.snoc (2 * dpc.1.ofLp) dpc.2)
  invFun u := (WithLp.toLp 2 (fun i : Fin n ↦ (1 / 2 : ℝ) * u i.castSucc), u (Fin.last n))
  left_inv dpc :=
    Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by simp)) (by simp)
  right_inv u := by
    ext a
    refine Fin.lastCases ?_ ?_ a
    · simp
    · intro i
      simp
  map_add' x y := by
    ext a
    refine Fin.lastCases ?_ ?_ a
    · simp
    · intro i
      simp only [Fin.snoc_castSucc, Pi.mul_apply, Pi.ofNat_apply, Prod.fst_add, PiLp.add_apply]
      ring
  map_smul' r x := by
    ext a
    refine Fin.lastCases ?_ ?_ a
    · simp
    · intro i
      simp only [Fin.snoc_castSucc, Pi.mul_apply, Pi.ofNat_apply, Prod.smul_fst, PiLp.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring

private def diagScaleLin {m : ℕ} (α : Fin m → ℝ) (hα : ∀ j, α j ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun y := WithLp.toLp 2 (fun j ↦ α j * y j)
  invFun z := WithLp.toLp 2 (fun j ↦ (α j)⁻¹ * z j)
  left_inv y := by
    ext j
    exact inv_mul_cancel_left₀ (hα j) (y j)
  right_inv z := by
    ext j
    exact mul_inv_cancel_left₀ (hα j) (z j)
  map_add' y₁ y₂ := by
    ext j
    simp only [PiLp.add_apply]
    ring
  map_smul' r y := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Jacobian invertibility on the interior (the paper (ii), `𝒞 = ∅`)**: for
strictly increasing `lam`, the Fréchet derivative `fderiv ℝ (tildeG lam) pc` is invertible at
every interior point `pc ∈ interior (domainG n)`. -/
theorem isInvertible_fderiv_tildeG {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {pc : EuclideanSpace ℝ (Fin n) × ℝ} (hpc : pc ∈ interior (domainG n)) :
    (fderiv ℝ (tildeG lam) pc).IsInvertible := by
  let D := Matrix.diagonal lam
  let T := borderedMatrix D pc.1 pc.2
  have hT : T.IsHermitian := isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) pc.1 pc.2
  have hsimple : StrictMono hT.eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hpc
  choose w hw_norm hw_eig using exists_unit_eigenvector_eigenvaluesInc hT
  have hw_eig' : ∀ j : Fin (n + 1), T *ᵥ (w j).ofLp = tildeG lam pc j • (w j).ofLp := hw_eig
  have hpc_pos : ∀ i : Fin n, 0 < pc.1 i := by
    have hpc' := hpc
    rw [interior_domainG, Set.mem_prod, interior_stdOrthant] at hpc'
    exact hpc'.1
  have hlast_ne : ∀ j : Fin (n + 1), w j (Fin.last n) ≠ 0 := by
    intro j hj_last
    have hw_ne : w j ≠ 0 := by
      intro hw0
      have hn := hw_norm j
      rw [hw0, norm_zero] at hn
      exact zero_ne_one hn
    let μj : ℝ := tildeG lam pc j
    have hrow_top : ∀ r : Fin n, (lam r - μj) * w j r.castSucc = 0 := fun r ↦ by
      have hr := congrFun (hw_eig' j) r.castSucc
      change (T *ᵥ (w j).ofLp) r.castSucc = μj * w j r.castSucc at hr
      rw [mulVec_borderedMatrix_castSucc] at hr
      have hdiag : ∑ s : Fin n, D r s * w j s.castSucc = lam r * w j r.castSucc := by
        simp [D, Matrix.diagonal_apply]
      rw [hdiag, hj_last, mul_zero, add_zero] at hr
      linarith
    have hex_i : ∃ i : Fin n, w j i.castSucc ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw_ne
      ext a
      refine Fin.lastCases hj_last hall a
    obtain ⟨i, hwi_ne⟩ := hex_i
    have hμj_eq : lam i = μj := sub_eq_zero.mp ((mul_eq_zero.mp (hrow_top i)).resolve_right hwi_ne)
    have hzero_ne : ∀ r : Fin n, r ≠ i → w j r.castSucc = 0 := fun r hri ↦ by
      have hne : lam r - μj ≠ 0 := by
        rw [← hμj_eq]
        exact sub_ne_zero.mpr (hlam.injective.ne hri)
      exact (mul_eq_zero.mp (hrow_top r)).resolve_left hne
    have hrow_last := congrFun (hw_eig' j) (Fin.last n)
    change (T *ᵥ (w j).ofLp) (Fin.last n) = μj * w j (Fin.last n) at hrow_last
    rw [mulVec_borderedMatrix_last, hj_last, mul_zero, add_zero, mul_zero] at hrow_last
    rw [Finset.sum_eq_single i] at hrow_last
    · have hpi0 : pc.1 i = 0 := (mul_eq_zero.mp hrow_last).resolve_right hwi_ne
      exact (hpc_pos i).ne' hpi0
    · intro r _ hri
      rw [hzero_ne r hri, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let e₁ : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (snocTwoLin n).toContinuousLinearEquiv
  let e₂ : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (eigenvectorCoordEquivOfSimple hT hsimple hw_norm hw_eig).toContinuousLinearEquiv
  let e₃ : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (diagScaleLin (fun j ↦ w j (Fin.last n)) hlast_ne).toContinuousLinearEquiv
  let eTotal : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (e₁.trans e₂).trans e₃
  refine ⟨eTotal, ContinuousLinearMap.ext fun dpc ↦ ?_⟩
  ext j
  rw [fderiv_tildeG_apply hlam hpc hw_norm hw_eig' dpc j]
  change (w j (Fin.last n)) * (e₂ (e₁ dpc)).ofLp j = _
  dsimp only [e₂, e₁]
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, eigenvectorCoordEquivOfSimple_apply]
  rfl

end SmoothnessAndJacobian

end RealRooted.LeiteTomei

end
