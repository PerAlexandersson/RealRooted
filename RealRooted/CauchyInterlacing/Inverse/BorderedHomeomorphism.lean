module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import RealRooted.CauchyInterlacing.Inverse.BorderedRegularity
import RealRooted.CauchyInterlacing.Inverse.BoundaryReduction
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward
import RealRooted.CauchyInterlacing.Inverse.LocalDiffeomorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Inverse spectral interlacing: BorderedHomeomorphism

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/BorderedHomeomorphism.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix Topology

namespace RealRooted.LeiteTomei

section TopologyAndCombinatorialHelpers

private lemma removeIdx_castSucc_mem_polytopeG {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (i : Fin (n + 1))
    {μ : EuclideanSpace ℝ (Fin (n + 2))} (hμ : μ ∈ polytopeG lam) :
    removeIdx (Fin.castSucc i) μ ∈ polytopeG (lam ∘ i.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hri : r.1 < i.1
  · have hsucc_r : i.succAbove r = Fin.castSucc r :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr hri)
    have hlow : (Fin.castSucc i).succAbove (Fin.castSucc r) =
        Fin.castSucc (Fin.castSucc r) :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hri))
    rw [hsucc_r, hlow]
    refine ⟨(hμ (Fin.castSucc r)).1, ?_⟩
    by_cases hr1 : r.1 + 1 < i.1
    · have hup : (Fin.castSucc i).succAbove r.succ = Fin.castSucc r.succ :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hr1))
      rw [hup]
      exact (hμ (Fin.castSucc r)).2
    · have hle_i : Fin.castSucc i ≤ Fin.castSucc r.succ :=
        Fin.le_def.mpr (by simp; lia)
      have hup : (Fin.castSucc i).succAbove r.succ = r.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ hle_i
      have hup_eq : r.succ.succ = i.succ := Fin.ext (by simp; lia)
      rw [hup, hup_eq]
      exact (hlam (Fin.lt_def.mpr (by simpa using hri))).le.trans (hμ i).2
  · have hir : i.1 ≤ r.1 := Nat.le_of_not_lt hri
    have hsucc_r : i.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr hir)
    have hlow : (Fin.castSucc i).succAbove (Fin.castSucc r) = (Fin.castSucc r).succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hir))
    have hup : (Fin.castSucc i).succAbove r.succ = r.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; lia))
    rw [hsucc_r, hlow, hup]
    exact ⟨(hμ r.succ).1, (hμ r.succ).2⟩

private lemma removeIdx_succ_mem_polytopeG {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (i : Fin (n + 1))
    {μ : EuclideanSpace ℝ (Fin (n + 2))} (hμ : μ ∈ polytopeG lam) :
    removeIdx i.succ μ ∈ polytopeG (lam ∘ i.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hri : r.1 < i.1
  · have hsucc_r : i.succAbove r = Fin.castSucc r :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr hri)
    have hlow : i.succ.succAbove (Fin.castSucc r) = Fin.castSucc (Fin.castSucc r) :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; lia))
    have hup : i.succ.succAbove r.succ = Fin.castSucc r.succ :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; lia))
    rw [hsucc_r, hlow, hup]
    exact ⟨(hμ (Fin.castSucc r)).1, (hμ (Fin.castSucc r)).2⟩
  · have hir : i.1 ≤ r.1 := Nat.le_of_not_lt hri
    have hsucc_r : i.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr hir)
    have hup : i.succ.succAbove r.succ = r.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; lia))
    rw [hsucc_r, hup]
    refine ⟨?_, (hμ r.succ).2⟩
    by_cases heq : r.1 = i.1
    · have hlow : i.succ.succAbove (Fin.castSucc r) = Fin.castSucc (Fin.castSucc r) :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; lia))
      have hlow_eq : Fin.castSucc (Fin.castSucc r) = Fin.castSucc i :=
        Fin.ext (by simp; lia)
      rw [hlow, hlow_eq]
      exact (hμ i).1.trans (hlam.monotone (Fin.le_def.mpr (by simp; lia)))
    · have hlow : i.succ.succAbove (Fin.castSucc r) = (Fin.castSucc r).succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; lia))
      rw [hlow]
      exact (hμ r.succ).1

end TopologyAndCombinatorialHelpers

section DiagonalInductiveHomeomorphism

private lemma mem_polytopeG_iff {n : ℕ} (lam : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin (n + 1))) :
    μ ∈ polytopeG lam ↔ ∀ i : Fin n, μ i.castSucc ≤ lam i ∧ lam i ≤ μ i.succ := Iff.rfl

private lemma tildeGHomeomorph_zero {lam : Fin 0 → ℝ} :
    ∃ (e : domainG 0 ≃ₜ polytopeG lam)
      (eInt : interior (domainG 0) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) × ℝ),
      (∀ pc : domainG 0, (e pc : EuclideanSpace ℝ (Fin 1)) = tildeG lam pc) ∧
      (∀ pc : interior (domainG 0),
        (eInt pc : EuclideanSpace ℝ (Fin 1)) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 0) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) := by
  have hdom_univ : domainG 0 = Set.univ := by
    ext pc
    simp only [mem_domainG_iff, mem_stdOrthant_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  have hpoly_univ : polytopeG lam = Set.univ := by
    ext μ
    simp only [mem_polytopeG_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  have htilde_eq : ∀ pc : EuclideanSpace ℝ (Fin 0) × ℝ,
      tildeG lam pc = WithLp.toLp 2 (fun _ : Fin 1 ↦ pc.2) := by
    intro pc
    have hsum := sum_mapG (Matrix.isHermitian_diagonal lam) pc.1 pc.2
    have h0 : tildeG lam pc 0 = pc.2 := by
      simpa [tildeG_def, Matrix.trace_diagonal] using hsum
    ext j
    fin_cases j
    exact h0
  let gCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 0) × ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).smulRight ((0 : EuclideanSpace ℝ (Fin 0)), (1 : ℝ))
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) × ℝ := gCLM
  have hg_apply : ∀ μ : EuclideanSpace ℝ (Fin 1), g μ = (0, μ 0) := fun μ ↦
    Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i)) (mul_one _)
  have hg_diff : ContDiff ℝ ⊤ g := gCLM.contDiff
  let e : domainG 0 ≃ₜ polytopeG lam :=
    { toFun := fun pc ↦ ⟨tildeG lam pc.1, hpoly_univ ▸ Set.mem_univ _⟩
      invFun := fun μ ↦ ⟨g μ.1, hdom_univ ▸ Set.mem_univ _⟩
      left_inv := fun pc ↦ Subtype.ext <| by
        dsimp only
        rw [hg_apply]
        exact Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))
          (by simp [htilde_eq])
      right_inv := fun μ ↦ Subtype.ext <| by
        ext j
        fin_cases j
        simp [hg_apply, htilde_eq]
      continuous_toFun := ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_diff.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eInt : interior (domainG 0) ≃ₜ interior (polytopeG lam) :=
    { toFun := fun pc ↦ ⟨tildeG lam pc.1, by simp [hpoly_univ]⟩
      invFun := fun μ ↦ ⟨g μ.1, by simp [hdom_univ]⟩
      left_inv := fun pc ↦ Subtype.ext <| by
        dsimp only
        rw [hg_apply]
        exact Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ Fin.elim0 i))
          (by simp [htilde_eq])
      right_inv := fun μ ↦ Subtype.ext <| by
        ext j
        fin_cases j
        simp [hg_apply, htilde_eq]
      continuous_toFun := ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk
        fun _ ↦ by simp [hpoly_univ]
      continuous_invFun := (hg_diff.continuous.comp continuous_subtype_val).subtype_mk
        fun _ ↦ by simp [hdom_univ] }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hg_diff.contDiffOn⟩

/-- The diagonal spectral map carries boundary points to boundary points. -/
private lemma mapsTo_frontier_tildeG {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    : MapsTo (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) := by
  intro pc hpc
  rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion, Set.mem_iUnion] at hpc
  obtain ⟨i, hi⟩ := hpc.1
  let q : EuclideanSpace ℝ (Fin n) := removeIdx i pc.1
  have hpc_eq : pc = (insertZero i q, pc.2) :=
    Prod.ext (insertZero_removeIdx_of_apply_eq_zero i hi.2).symm rfl
  rw [hpc_eq]
  rcases le_total (tildeG (lam ∘ i.succAbove) (q, pc.2) i) (lam i) with hle | hge
  · obtain ⟨hpoly, hcoord⟩ := tildeG_insertZero_of_le_mem hlam i q pc.2 hle
    rw [frontier_polytopeG]
    exact ⟨hpoly, i, Or.inr hcoord⟩
  · obtain ⟨hpoly, hcoord⟩ := tildeG_insertZero_of_ge_mem hlam i q pc.2 hge
    rw [frontier_polytopeG]
    exact ⟨hpoly, i, Or.inl hcoord⟩

/-- Boundary surjectivity follows by deleting a shared eigenvalue. -/
private lemma surjOn_frontier_tildeG {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ (i : Fin (n + 1)),
      Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n) (polytopeG (lam ∘ i.succAbove)))
    : SurjOn (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) := by
  intro μ hμ
  rw [frontier_polytopeG] at hμ
  obtain ⟨hμ_poly, i, hcast | hsucc⟩ := hμ
  · let μHat : EuclideanSpace ℝ (Fin (n + 1)) := removeIdx (Fin.castSucc i) μ
    have hμHat : μHat ∈ polytopeG (lam ∘ i.succAbove) :=
      removeIdx_castSucc_mem_polytopeG hlam i hμ_poly
    obtain ⟨qc, hqcD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
    let pc : EuclideanSpace ℝ (Fin (n + 1)) × ℝ := (insertZero i qc.1, qc.2)
    have hpc_fr : pc ∈ frontier (domainG (n + 1)) := by
      rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion]
      refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, trivial⟩
      exact (insertZero_mem_orthantFace_iff i qc.1).mpr ((mem_domainG_iff n qc).mp hqcD)
    have hge : lam i ≤ tildeG (lam ∘ i.succAbove) (qc.1, qc.2) i := by
      have hidx : (Fin.castSucc i).succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc _ _ le_rfl
      change lam i ≤ tildeG (lam ∘ i.succAbove) qc i
      rw [htilde_hat]
      simp only [μHat, removeIdx_apply, hidx]
      exact (hμ_poly i).2
    refine ⟨pc, hpc_fr, ?_⟩
    change tildeG lam (insertZero i qc.1, qc.2) = μ
    rw [tildeG_insertZero_of_ge hlam i qc.1 qc.2 hge]
    change WithLp.toLp 2 ((Fin.castSucc i).insertNth (lam i)
      (tildeG (lam ∘ i.succAbove) qc).ofLp) = μ
    rw [htilde_hat]
    exact insertNth_removeIdx_of_apply_eq (Fin.castSucc i) hcast
  · let μHat : EuclideanSpace ℝ (Fin (n + 1)) := removeIdx i.succ μ
    have hμHat : μHat ∈ polytopeG (lam ∘ i.succAbove) :=
      removeIdx_succ_mem_polytopeG hlam i hμ_poly
    obtain ⟨qc, hqcD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
    let pc : EuclideanSpace ℝ (Fin (n + 1)) × ℝ := (insertZero i qc.1, qc.2)
    have hpc_fr : pc ∈ frontier (domainG (n + 1)) := by
      rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant_eq_iUnion]
      refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, trivial⟩
      exact (insertZero_mem_orthantFace_iff i qc.1).mpr ((mem_domainG_iff n qc).mp hqcD)
    have hle : tildeG (lam ∘ i.succAbove) (qc.1, qc.2) i ≤ lam i := by
      have hidx : i.succ.succAbove i = Fin.castSucc i :=
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
      change tildeG (lam ∘ i.succAbove) qc i ≤ lam i
      rw [htilde_hat]
      simp only [μHat, removeIdx_apply, hidx]
      exact (hμ_poly i).1
    refine ⟨pc, hpc_fr, ?_⟩
    change tildeG lam (insertZero i qc.1, qc.2) = μ
    rw [tildeG_insertZero_of_le hlam i qc.1 qc.2 hle]
    change WithLp.toLp 2 (i.succ.insertNth (lam i)
      (tildeG (lam ∘ i.succAbove) qc).ofLp) = μ
    rw [htilde_hat]
    exact insertNth_removeIdx_of_apply_eq i.succ hsucc

/-- Boundary injectivity follows from the lower-dimensional inverse. -/
private lemma injOn_frontier_tildeG {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ (i : Fin (n + 1)),
      Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n) (polytopeG (lam ∘ i.succAbove)))
    : InjOn (tildeG lam) (frontier (domainG (n + 1))) := by
  intro pc hpc pc' hpc' heq
  rw [frontier_domainG, Set.mem_prod, frontier_stdOrthant] at hpc hpc'
  obtain ⟨⟨hp_orth, i, hpi0⟩, _⟩ := hpc
  obtain ⟨⟨hp'_orth, _⟩, _⟩ := hpc'
  have hex_j : ∃ j : Fin (n + 2), tildeG lam (pc.1, pc.2) j = lam i :=
    (tildeG_eq_lambda_iff hlam pc.1 pc.2 i).mpr hpi0
  obtain ⟨j, hj⟩ := hex_j
  have hpi'0 : pc'.1 i = 0 :=
    (tildeG_eq_lambda_iff hlam pc'.1 pc'.2 i).mp
      ⟨j, (congrFun (congrArg WithLp.ofLp heq) j).symm.trans hj⟩
  let q : EuclideanSpace ℝ (Fin n) := removeIdx i pc.1
  let q' : EuclideanSpace ℝ (Fin n) := removeIdx i pc'.1
  have hq_eq : insertZero i q = pc.1 := insertZero_removeIdx_of_apply_eq_zero i hpi0
  have hq'_eq : insertZero i q' = pc'.1 := insertZero_removeIdx_of_apply_eq_zero i hpi'0
  have hqD : (q, pc.2) ∈ domainG n := by
    rw [mem_domainG_iff]
    intro r
    exact hp_orth (i.succAbove r)
  have hq'D : (q', pc'.2) ∈ domainG n := by
    rw [mem_domainG_iff]
    intro r
    exact hp'_orth (i.succAbove r)
  have hbranch : ∀ (r : EuclideanSpace ℝ (Fin n)) (d : ℝ),
      ∃ k : Fin (n + 2), (k = Fin.castSucc i ∨ k = i.succ) ∧
        (tildeG lam (insertZero i r, d)).ofLp =
          k.insertNth (α := fun _ ↦ ℝ) (lam i)
            (tildeG (lam ∘ i.succAbove) (r, d)).ofLp := by
    intro r d
    rcases le_total (tildeG (lam ∘ i.succAbove) (r, d) i) (lam i) with hle | hge
    · refine ⟨i.succ, Or.inr rfl, ?_⟩
      rw [tildeG_insertZero_of_le hlam i r d hle]
    · refine ⟨Fin.castSucc i, Or.inl rfl, ?_⟩
      rw [tildeG_insertZero_of_ge hlam i r d hge]
  obtain ⟨k, hk, hrepr⟩ := hbranch q pc.2
  obtain ⟨k', hk', hrepr'⟩ := hbranch q' pc'.2
  have hins_eq : k.insertNth (α := fun _ ↦ ℝ) (lam i)
      (tildeG (lam ∘ i.succAbove) (q, pc.2)).ofLp =
      k'.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeG (lam ∘ i.succAbove) (q', pc'.2)).ofLp := by
    rw [← hrepr, ← hrepr', hq_eq, hq'_eq]
    exact congrArg WithLp.ofLp heq
  have htilde_hat_eq : tildeG (lam ∘ i.succAbove) (q, pc.2) =
      tildeG (lam ∘ i.succAbove) (q', pc'.2) :=
    WithLp.ofLp_injective 2 (eq_of_insertNth_pair_eq i (lam i) hk hk' hins_eq)
  have hpair_eq : (q, pc.2) = (q', pc'.2) :=
    (hbij_sub i).2.1 hqD hq'D htilde_hat_eq
  rcases Prod.mk.inj hpair_eq with ⟨hq_same, hc_same⟩
  exact Prod.ext (by rw [← hq_eq, ← hq'_eq, hq_same]) hc_same

private lemma tildeG_frontier_homeomorph {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ (i : Fin (n + 1)),
      Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n) (polytopeG (lam ∘ i.succAbove))) :
    ∃ eB : frontier (domainG (n + 1)) ≃ₜ frontier (polytopeG lam),
      ∀ pc : frontier (domainG (n + 1)),
        (eB pc : EuclideanSpace ℝ (Fin (n + 1 + 1))) = tildeG lam pc.1 := by
  have hmaps : MapsTo (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) :=
    mapsTo_frontier_tildeG hlam
  have hsurj : SurjOn (tildeG lam) (frontier (domainG (n + 1))) (frontier (polytopeG lam)) :=
    surjOn_frontier_tildeG hlam hbij_sub
  have hinj : InjOn (tildeG lam) (frontier (domainG (n + 1))) := injOn_frontier_tildeG hlam hbij_sub
  let fB : frontier (domainG (n + 1)) → frontier (polytopeG lam) :=
    fun pc ↦ ⟨tildeG lam pc.1, hmaps pc.2⟩
  have hfB_cont : Continuous fB :=
    ((continuous_tildeG lam).comp continuous_subtype_val).subtype_mk _
  have hfB_bij : Function.Bijective fB := by
    refine ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨μ, hμ⟩
    obtain ⟨pc, hpc, rfl⟩ := hsurj hμ
    exact ⟨⟨pc, hpc⟩, rfl⟩
  have hfr_sub : frontier (domainG (n + 1)) ⊆ domainG (n + 1) :=
    (isClosed_domainG (n + 1)).frontier_eq ▸ Set.sdiff_subset
  have hfB_closed : IsClosedMap fB := by
    intro s hs
    have hs_closed : IsClosed (Subtype.val '' s) :=
      (isClosed_frontier.isClosedEmbedding_subtypeVal).isClosedMap s hs
    let sD : Set (domainG (n + 1)) := Subtype.val ⁻¹' (Subtype.val '' s)
    have hsD_closed : IsClosed sD := hs_closed.preimage continuous_subtype_val
    have himg_closed : IsClosed (((domainG (n + 1)).domRestrict (tildeG lam)) '' sD) :=
      (isProperMap_tildeG lam).isClosedMap sD hsD_closed
    rw [IsEmbedding.subtypeVal.isClosed_iff]
    refine ⟨((domainG (n + 1)).domRestrict (tildeG lam)) '' sD, himg_closed, ?_⟩
    ext μ
    simp only [mem_preimage, mem_image, Set.domRestrict_apply, fB, sD]
    constructor
    · rintro ⟨⟨pc, hpcD⟩, ⟨⟨pc', hpc'_fr⟩, hpc'_s, hpc'_eq⟩, hμ_eq⟩
      subst hpc'_eq
      exact ⟨⟨pc', hpc'_fr⟩, hpc'_s, Subtype.ext hμ_eq⟩
    · rintro ⟨⟨pc, hpc_fr⟩, hpc_s, rfl⟩
      exact ⟨⟨pc, hfr_sub hpc_fr⟩, ⟨⟨pc, hpc_fr⟩, hpc_s, rfl⟩, rfl⟩
  exact ⟨(Equiv.ofBijective fB hfB_bij).toHomeomorphOfContinuousClosed hfB_cont hfB_closed,
    fun _ ↦ rfl⟩

/-- **Global homeomorphism and `C^⊤` interior diffeomorphism for `tildeG`**:
for every `n : ℕ` and strictly increasing `lam : Fin n → ℝ`, `tildeG lam` restricts to a global
homeomorphism `domainG n ≃ₜ polytopeG lam` and a `C^⊤` diffeomorphism between `interior (domainG n)`
and `interior (polytopeG lam)`. -/
theorem tildeGHomeomorph {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ∃ (e : domainG n ≃ₜ polytopeG lam)
      (eInt : interior (domainG n) ≃ₜ interior (polytopeG lam))
      (g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) × ℝ),
      (∀ pc : domainG n, (e pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ pc : interior (domainG n),
        (eInt pc : EuclideanSpace ℝ (Fin (n + 1))) = tildeG lam pc) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeG lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n) × ℝ)) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeG lam)) := by
  induction n with
  | zero => exact tildeGHomeomorph_zero
  | succ n ih =>
    have hbij_sub : ∀ i : Fin (n + 1),
        Set.BijOn (tildeG (lam ∘ i.succAbove)) (domainG n)
          (polytopeG (lam ∘ i.succAbove)) := by
      intro i
      obtain ⟨eHat, _, _, heHat, _, _, _⟩ := ih (hlam.comp (Fin.strictMono_succAbove i))
      refine ⟨fun pc hpc ↦ ?_, fun pc₁ hpc₁ pc₂ hpc₂ hpeq ↦ ?_, fun μ hμ ↦ ?_⟩
      · rw [← heHat ⟨pc, hpc⟩]
        exact (eHat ⟨pc, hpc⟩).2
      · have hsub : eHat ⟨pc₁, hpc₁⟩ = eHat ⟨pc₂, hpc₂⟩ :=
          Subtype.ext ((heHat ⟨pc₁, hpc₁⟩).trans (hpeq.trans (heHat ⟨pc₂, hpc₂⟩).symm))
        exact congrArg Subtype.val (eHat.injective hsub)
      · refine ⟨(eHat.symm ⟨μ, hμ⟩).1, (eHat.symm ⟨μ, hμ⟩).2, ?_⟩
        rw [← heHat (eHat.symm ⟨μ, hμ⟩)]
        exact congrArg Subtype.val (eHat.apply_symm_apply ⟨μ, hμ⟩)
    exact homeomorph_of_proper_localDiffeo
      (isClosed_domainG (n + 1)) (convex_domainG (n + 1))
      (isClosed_polytopeG lam) (convex_polytopeG lam)
      le_top
      (continuous_tildeG lam).continuousOn (isProperMap_tildeG lam)
      (contDiffOn_tildeG_interior hlam)
      (fun _ hpc ↦ isInvertible_fderiv_tildeG hlam hpc)
      (exists_mem_interior_tildeG_mem_interior hlam)
      (tildeG_frontier_homeomorph hlam hbij_sub)
      (fun _ hpc ↦ tildeG_notMem_frontier_of_mem_interior hlam hpc)

end DiagonalInductiveHomeomorphism

section GeneralHermitianHomeomorphism

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

end GeneralHermitianHomeomorphism

section TraceAndNormSquareSlices

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

end TraceAndNormSquareSlices

end RealRooted.LeiteTomei

end
