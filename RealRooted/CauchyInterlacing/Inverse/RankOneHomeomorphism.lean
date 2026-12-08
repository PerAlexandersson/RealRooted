module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import RealRooted.CauchyInterlacing.Inverse.BoundaryReduction
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward
import RealRooted.CauchyInterlacing.Inverse.RankOneRegularity
import RealRooted.CauchyInterlacing.Inverse.LocalDiffeomorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inverse spectral interlacing: RankOneHomeomorphism

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/RankOneHomeomorphism.lean`.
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

private lemma removeIdx_mem_polytopeF {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (k : Fin (n + 1)) {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeF lam) :
    removeIdx k μ ∈ polytopeF (lam ∘ k.succAbove) := by
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  refine ⟨(hμ (k.succAbove r)).1, fun hr ↦ ?_⟩
  let a : Fin (n + 1) := k.succAbove r
  let b : Fin (n + 1) := k.succAbove ⟨r.1 + 1, hr⟩
  have hab : a < b := Fin.strictMono_succAbove k (Fin.lt_def.mpr (by simp))
  have ha1 : a.1 + 1 < n + 1 := by
    have hlt := Fin.lt_def.mp hab
    have hb := b.2
    lia
  have hle_b : (⟨a.1 + 1, ha1⟩ : Fin (n + 1)) ≤ b :=
    Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
  exact ((hμ a).2 ha1).trans (hlam.monotone hle_b)

private lemma removeIdx_pred_mem_polytopeF {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (k : Fin (n + 1)) (hk : k.1 + 1 < n + 1)
    {μ : EuclideanSpace ℝ (Fin (n + 1))} (hμ : μ ∈ polytopeF lam) :
    removeIdx k μ ∈ polytopeF (lam ∘ (⟨k.1 + 1, hk⟩ : Fin (n + 1)).succAbove) := by
  let i : Fin (n + 1) := ⟨k.1 + 1, hk⟩
  intro r
  simp only [removeIdx_apply, Function.comp_apply]
  by_cases hrk : r.1 < k.1
  · have hkr : k.succAbove r = ⟨r.1, by lia⟩ :=
      Fin.succAbove_of_castSucc_lt k r (Fin.lt_def.mpr hrk)
    have hir : i.succAbove r = ⟨r.1, by lia⟩ :=
      Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr (by dsimp [i]; lia))
    rw [hkr, hir]
    refine ⟨(hμ ⟨r.1, by lia⟩).1, fun hr ↦ ?_⟩
    have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨r.1 + 1, by lia⟩ :=
      Fin.succAbove_of_castSucc_lt i ⟨r.1 + 1, hr⟩ (Fin.lt_def.mpr (by simp [i]; lia))
    rw [hir1]
    exact (hμ ⟨r.1, by lia⟩).2 (by dsimp; lia)
  · have hkr : k.succAbove r = ⟨r.1 + 1, by lia⟩ :=
      Fin.succAbove_of_le_castSucc k r (Fin.le_def.mpr (by simp; lia))
    rw [hkr]
    by_cases heq : r.1 = k.1
    · have hir : i.succAbove r = k := by
        rw [Fin.succAbove_of_castSucc_lt i r (Fin.lt_def.mpr (by simp [i]; lia))]
        exact Fin.ext (by dsimp [i]; lia)
      have hkr_eq : (⟨r.1 + 1, by lia⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp [i]; lia)
      rw [hir, hkr_eq]
      refine ⟨(hlam (Fin.lt_def.mpr (by simp [i]))).le.trans (hμ i).1, fun hr ↦ ?_⟩
      have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨i.1 + 1, by dsimp [i]; lia⟩ := by
        rw [Fin.succAbove_of_le_castSucc i ⟨r.1 + 1, hr⟩ (Fin.le_def.mpr (by simp [i, heq]))]
        exact Fin.ext (by dsimp [i]; lia)
      rw [hir1]
      exact (hμ i).2 (by dsimp [i]; lia)
    · have hir : i.succAbove r = ⟨r.1 + 1, by lia⟩ :=
        Fin.succAbove_of_le_castSucc i r (Fin.le_def.mpr (by simp [i]; lia))
      rw [hir]
      refine ⟨(hμ ⟨r.1 + 1, by lia⟩).1, fun hr ↦ ?_⟩
      have hir1 : i.succAbove ⟨r.1 + 1, hr⟩ = ⟨(r.1 + 1) + 1, by lia⟩ :=
        Fin.succAbove_of_le_castSucc i ⟨r.1 + 1, hr⟩ (Fin.le_def.mpr (by simp [i]; lia))
      rw [hir1]
      exact (hμ ⟨r.1 + 1, by lia⟩).2 (by dsimp; lia)

end TopologyAndCombinatorialHelpers

section DiagonalInductiveHomeomorphism

private lemma tildeFHomeomorph_zero {lam : Fin 0 → ℝ} :
    ∃ (e : stdOrthant 0 ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant 0) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)),
      (∀ p : stdOrthant 0, (e p : EuclideanSpace ℝ (Fin 0)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant 0),
        (eInt p : EuclideanSpace ℝ (Fin 0)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 0))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  have hstd_univ : stdOrthant 0 = Set.univ := by
    ext p
    simp only [mem_stdOrthant_iff, Set.mem_univ, iff_true]
    intro i
    exact Fin.elim0 i
  have hpoly_univ : polytopeF lam = Set.univ := by
    ext μ
    exact iff_of_true (fun i ↦ Fin.elim0 i) trivial
  have hint_std_univ : interior (stdOrthant 0) = Set.univ := by
    rw [hstd_univ, interior_univ]
  have hint_poly_univ : interior (polytopeF lam) = Set.univ := by
    rw [hpoly_univ, interior_univ]
  let g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) := fun _ ↦ 0
  let e : stdOrthant 0 ≃ₜ polytopeF lam :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, hpoly_univ ▸ Set.mem_univ _⟩
      invFun := fun _ ↦ ⟨0, hstd_univ ▸ Set.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := continuous_const.subtype_mk _ }
  let eInt : interior (stdOrthant 0) ≃ₜ interior (polytopeF lam) :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, hint_poly_univ ▸ Set.mem_univ _⟩
      invFun := fun _ ↦ ⟨0, hint_std_univ ▸ Set.mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := continuous_const.subtype_mk _ }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ Subsingleton.elim _ _,
    contDiffOn_const⟩

/-- The one-dimensional rank-one spectral map is the scalar square map. -/
private lemma tildeF_one (lam : Fin 1 → ℝ) : ∀ p : EuclideanSpace ℝ (Fin 1),
      tildeF lam p = WithLp.toLp 2 (fun _ : Fin 1 ↦ lam 0 + (p 0) ^ 2) := by
  intro p
  have hsum := sum_mapF (Matrix.isHermitian_diagonal lam) p
  have hnorm : ‖p‖ ^ 2 = (p 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  have h0 : tildeF lam p 0 = lam 0 + (p 0) ^ 2 := by
    simpa [tildeF_def, Matrix.trace_diagonal, hnorm] using hsum
  ext j
  fin_cases j
  exact h0

private lemma tildeFHomeomorph_one {lam : Fin 1 → ℝ} (hlam : StrictMono lam) :
    ∃ (e : stdOrthant 1 ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant 1) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      (∀ p : stdOrthant 1, (e p : EuclideanSpace ℝ (Fin 1)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant 1),
        (eInt p : EuclideanSpace ℝ (Fin 1)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin 1))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  have htilde1 := tildeF_one lam
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun μ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sqrt (μ 0 - lam 0))
  let toLpCLE := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.symm
  let fromLpCLM :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hg_cont : Continuous g :=
    toLpCLE.continuous.comp
      (continuous_pi fun _ ↦ Real.continuous_sqrt.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const))
  have hg_diff : ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
    have hcoord0 : ContDiff ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ μ 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).contDiff.comp fromLpCLM.contDiff
    have hcoord : ContDiffOn ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ μ 0 - lam 0)
        (interior (polytopeF lam)) :=
      (hcoord0.sub contDiff_const).contDiffOn
    have hsqrt : ContDiffOn ℝ ⊤ (fun μ : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt (μ 0 - lam 0))
        (interior (polytopeF lam)) := by
      refine hcoord.sqrt fun μ hμ ↦ ?_
      rw [interior_polytopeF hlam] at hμ
      have hlt : lam 0 < μ 0 := (hμ 0).1
      linarith
    exact toLpCLE.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun _ ↦ hsqrt)
  let e : stdOrthant 1 ≃ₜ polytopeF lam :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, tildeF_mem_polytopeF_of_mono hlam.monotone p.1⟩
      invFun := fun μ ↦ ⟨g μ.1, fun i ↦ by fin_cases i; exact Real.sqrt_nonneg _⟩
      left_inv := fun p ↦ Subtype.ext <| by
        ext i
        fin_cases i
        change Real.sqrt (tildeF lam p.1 0 - lam 0) = p.1 0
        rw [htilde1]
        simp [Real.sqrt_sq (p.2 0)]
      right_inv := fun μ ↦ Subtype.ext <| by
        have hsub : 0 ≤ μ.1 0 - lam 0 := sub_nonneg.mpr (μ.2 0).1
        have hsq : lam 0 + (Real.sqrt (μ.1 0 - lam 0)) ^ 2 = μ.1 0 := by
          rw [Real.sq_sqrt hsub]
          ring
        change tildeF lam (g μ.1) = μ.1
        rw [htilde1]
        ext i
        fin_cases i
        exact hsq
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_cont.comp continuous_subtype_val).subtype_mk _ }
  have hg_int : ∀ μ : interior (polytopeF lam), g μ.1 ∈ interior (stdOrthant 1) := by
    intro μ
    have hμ : lam 0 < μ.1 0 := ((interior_polytopeF hlam).subset μ.2 0).1
    rw [interior_stdOrthant]
    intro i
    fin_cases i
    exact Real.sqrt_pos.mpr (sub_pos.mpr hμ)
  let eInt : interior (stdOrthant 1) ≃ₜ interior (polytopeF lam) :=
    { toFun := fun p ↦ ⟨tildeF lam p.1, tildeF_mem_interior_polytopeF_of_mem_interior hlam p.2⟩
      invFun := fun μ ↦ ⟨g μ.1, hg_int μ⟩
      left_inv := fun p ↦ Subtype.ext <| by
        ext i
        fin_cases i
        change Real.sqrt (tildeF lam p.1 0 - lam 0) = p.1 0
        rw [htilde1]
        simp [Real.sqrt_sq (interior_subset p.2 0)]
      right_inv := fun μ ↦ Subtype.ext <| by
        have hμ : lam 0 < μ.1 0 := ((interior_polytopeF hlam).subset μ.2 0).1
        have hsub : 0 ≤ μ.1 0 - lam 0 := sub_nonneg.mpr hμ.le
        have hsq : lam 0 + (Real.sqrt (μ.1 0 - lam 0)) ^ 2 = μ.1 0 := by
          rw [Real.sq_sqrt hsub]
          ring
        change tildeF lam (g μ.1) = μ.1
        rw [htilde1]
        ext i
        fin_cases i
        exact hsq
      continuous_toFun := ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg_cont.comp continuous_subtype_val).subtype_mk hg_int }
  exact ⟨e, eInt, g, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, hg_diff⟩

/-- The diagonal spectral map carries boundary points to boundary points. -/
private lemma mapsTo_frontier_tildeF {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    : MapsTo (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) := by
  intro p hp
  rw [frontier_stdOrthant_eq_iUnion, Set.mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  let q : EuclideanSpace ℝ (Fin n) := removeIdx i p
  have hp_eq : p = insertZero i q := (insertZero_removeIdx_of_apply_eq_zero i hi.2).symm
  rw [hp_eq, frontier_polytopeF hlam]
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_zero_mem hlam q
    exact ⟨hpoly, 0, Or.inl hcoord⟩
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    rcases le_total (tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩) (lam i) with hle | hge
    · obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_succ_of_le_mem hlam i hipos q hle
      exact ⟨hpoly, i, Or.inl hcoord⟩
    · obtain ⟨hpoly, hcoord⟩ := tildeF_insertZero_succ_of_ge_mem hlam i hipos q hge
      have hlt : (⟨i.1 - 1, by lia⟩ : Fin (n + 1)).1 + 1 < n + 1 := by simp; lia
      have hi_eq : (⟨(⟨i.1 - 1, by lia⟩ : Fin (n + 1)).1 + 1, hlt⟩ : Fin (n + 1)) = i :=
        Fin.ext (by simp; lia)
      exact ⟨hpoly, ⟨i.1 - 1, by lia⟩, Or.inr ⟨hlt, by rw [hi_eq]; exact hcoord⟩⟩

/-- Boundary surjectivity follows by deleting a shared eigenvalue. -/
private lemma surjOn_frontier_tildeF {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ i : Fin (n + 1),
      Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant n) (polytopeF (lam ∘ i.succAbove)))
    : SurjOn (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) := by
  intro μ hμ
  rw [frontier_polytopeF hlam] at hμ
  obtain ⟨hμ_poly, k, hkeq | ⟨hk, hkeq⟩⟩ := hμ
  · let μHat : EuclideanSpace ℝ (Fin n) := removeIdx k μ
    have hμHat : μHat ∈ polytopeF (lam ∘ k.succAbove) := removeIdx_mem_polytopeF hlam k hμ_poly
    obtain ⟨q, hqD, htilde_hat⟩ := (hbij_sub k).2.2 hμHat
    let p : EuclideanSpace ℝ (Fin (n + 1)) := insertZero k q
    have hp_fr : p ∈ frontier (stdOrthant (n + 1)) := by
      rw [frontier_stdOrthant_eq_iUnion]
      exact Set.mem_iUnion.mpr ⟨k, (insertZero_mem_orthantFace_iff k q).mpr hqD⟩
    refine ⟨p, hp_fr, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      change tildeF lam (insertZero 0 q) = μ
      rw [tildeF_insertZero_zero hlam q]
      have hsucc_eq : (0 : Fin (n + 1)).succAbove = Fin.succ := Fin.succAbove_zero
      have htilde_hat' : tildeF (lam ∘ Fin.succ) q = μHat := by
        simpa only [hsucc_eq] using htilde_hat
      rw [htilde_hat']
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hkeq]
      · intro r
        simp [μHat, removeIdx_apply]
    · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk0 (Fin.ext h))
      have hle : tildeF (lam ∘ k.succAbove) q ⟨k.1 - 1, by lia⟩ ≤ lam k := by
        rw [htilde_hat]
        have hidx : k.succAbove ⟨k.1 - 1, by lia⟩ = ⟨k.1 - 1, by lia⟩ :=
          Fin.succAbove_of_castSucc_lt k ⟨k.1 - 1, by lia⟩
            (Fin.lt_def.mpr (by have := hkpos; change k.1 - 1 < k.1; lia))
        simp only [μHat, removeIdx_apply, hidx]
        have hk_eq : (⟨(k.1 - 1) + 1, by lia⟩ : Fin (n + 1)) = k := Fin.ext (by simp; lia)
        simpa only [hk_eq] using (hμ_poly ⟨k.1 - 1, by lia⟩).2 (by dsimp; lia)
      change tildeF lam (insertZero k q) = μ
      rw [tildeF_insertZero_succ_of_le hlam k hkpos q hle, htilde_hat]
      exact insertNth_removeIdx_of_apply_eq k hkeq
  · let i : Fin (n + 1) := ⟨k.1 + 1, hk⟩
    have hipos : 0 < i.1 := Nat.succ_pos k.1
    have hk_pred : (⟨i.1 - 1, by lia⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp [i])
    let μHat : EuclideanSpace ℝ (Fin n) := removeIdx k μ
    have hμHat : μHat ∈ polytopeF (lam ∘ i.succAbove) :=
      removeIdx_pred_mem_polytopeF hlam k hk hμ_poly
    obtain ⟨q, hqD, htilde_hat⟩ := (hbij_sub i).2.2 hμHat
    let p : EuclideanSpace ℝ (Fin (n + 1)) := insertZero i q
    have hp_fr : p ∈ frontier (stdOrthant (n + 1)) := by
      rw [frontier_stdOrthant_eq_iUnion]
      exact Set.mem_iUnion.mpr ⟨i, (insertZero_mem_orthantFace_iff i q).mpr hqD⟩
    have hge : lam i ≤ tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩ := by
      rw [htilde_hat]
      have hidx : k.succAbove ⟨i.1 - 1, by lia⟩ = i :=
        Fin.succAbove_of_le_castSucc k ⟨i.1 - 1, by lia⟩ (Fin.le_def.mpr (by simp [i]))
      simp only [μHat, removeIdx_apply, hidx]
      exact (hμ_poly i).1
    refine ⟨p, hp_fr, ?_⟩
    change tildeF lam (insertZero i q) = μ
    rw [tildeF_insertZero_succ_of_ge hlam i hipos q hge, htilde_hat]
    have hrec := insertNth_removeIdx_of_apply_eq k hkeq
    simpa only [hk_pred] using hrec

/-- Boundary injectivity follows from the lower-dimensional inverse. -/
private lemma injOn_frontier_tildeF {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ i : Fin (n + 1),
      Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant n) (polytopeF (lam ∘ i.succAbove)))
    : InjOn (tildeF lam) (frontier (stdOrthant (n + 1))) := by
  intro p hp p' hp' heq
  rw [frontier_stdOrthant] at hp hp'
  obtain ⟨hp_orth, i, hpi0⟩ := hp
  obtain ⟨hp'_orth, _⟩ := hp'
  obtain ⟨j, hj⟩ := (tildeF_eq_lambda_iff hlam p i).mpr hpi0
  have hpi'0 : p' i = 0 :=
    (tildeF_eq_lambda_iff hlam p' i).mp
      ⟨j, (congrFun (congrArg WithLp.ofLp heq) j).symm.trans hj⟩
  let q : EuclideanSpace ℝ (Fin n) := removeIdx i p
  let q' : EuclideanSpace ℝ (Fin n) := removeIdx i p'
  have hq_eq : insertZero i q = p := insertZero_removeIdx_of_apply_eq_zero i hpi0
  have hq'_eq : insertZero i q' = p' := insertZero_removeIdx_of_apply_eq_zero i hpi'0
  have hqD : q ∈ stdOrthant n := fun r ↦ hp_orth (i.succAbove r)
  have hq'D : q' ∈ stdOrthant n := fun r ↦ hp'_orth (i.succAbove r)
  by_cases hi0 : i = 0
  · subst hi0
    have h0 := heq
    rw [← hq_eq, ← hq'_eq, tildeF_insertZero_zero hlam q, tildeF_insertZero_zero hlam q'] at h0
    have htail : tildeF (lam ∘ Fin.succ) q = tildeF (lam ∘ Fin.succ) q' := by
      ext r
      have hr := congrFun (congrArg WithLp.ofLp h0) r.succ
      simpa using hr
    have hsucc_eq : (0 : Fin (n + 1)).succAbove = Fin.succ := Fin.succAbove_zero
    have htilde_hat_eq : tildeF (lam ∘ (0 : Fin (n + 1)).succAbove) q =
        tildeF (lam ∘ (0 : Fin (n + 1)).succAbove) q' := by
      simpa only [hsucc_eq] using htail
    rw [← hq_eq, ← hq'_eq, (hbij_sub 0).2.1 hqD hq'D htilde_hat_eq]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    let k₀ : Fin n := ⟨i.1 - 1, by lia⟩
    have hk₀_cast : k₀.castSucc = ⟨i.1 - 1, by lia⟩ := Fin.ext rfl
    have hk₀_succ : k₀.succ = i := Fin.ext (by dsimp [k₀]; lia)
    have hbranch : ∀ r : EuclideanSpace ℝ (Fin n),
        ∃ k : Fin (n + 1), (k = k₀.castSucc ∨ k = k₀.succ) ∧
          (tildeF lam (insertZero i r)).ofLp =
            k.insertNth (α := fun _ ↦ ℝ) (lam i) (tildeF (lam ∘ i.succAbove) r).ofLp := by
      intro r
      rcases le_total (tildeF (lam ∘ i.succAbove) r ⟨i.1 - 1, by lia⟩) (lam i) with
        hle | hge
      · refine ⟨k₀.succ, Or.inr rfl, ?_⟩
        rw [tildeF_insertZero_succ_of_le hlam i hipos r hle, hk₀_succ]
      · refine ⟨k₀.castSucc, Or.inl rfl, ?_⟩
        rw [tildeF_insertZero_succ_of_ge hlam i hipos r hge, hk₀_cast]
    obtain ⟨k, hk, hrepr⟩ := hbranch q
    obtain ⟨k', hk', hrepr'⟩ := hbranch q'
    have hins_eq : k.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeF (lam ∘ i.succAbove) q).ofLp =
        k'.insertNth (α := fun _ ↦ ℝ) (lam i)
          (tildeF (lam ∘ i.succAbove) q').ofLp := by
      rw [← hrepr, ← hrepr', hq_eq, hq'_eq]
      exact congrArg WithLp.ofLp heq
    have htilde_hat_eq : tildeF (lam ∘ i.succAbove) q = tildeF (lam ∘ i.succAbove) q' :=
      WithLp.ofLp_injective 2 (eq_of_insertNth_pair_eq k₀ (lam i) hk hk' hins_eq)
    rw [← hq_eq, ← hq'_eq, (hbij_sub i).2.1 hqD hq'D htilde_hat_eq]

private lemma tildeF_frontier_homeomorph {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (hbij_sub : ∀ i : Fin (n + 1),
      Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant n) (polytopeF (lam ∘ i.succAbove))) :
    ∃ eB : frontier (stdOrthant (n + 1)) ≃ₜ frontier (polytopeF lam),
      ∀ p : frontier (stdOrthant (n + 1)),
        (eB p : EuclideanSpace ℝ (Fin (n + 1))) = tildeF lam p.1 := by
  have hmaps : MapsTo (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) :=
    mapsTo_frontier_tildeF hlam
  have hsurj : SurjOn (tildeF lam) (frontier (stdOrthant (n + 1))) (frontier (polytopeF lam)) :=
    surjOn_frontier_tildeF hlam hbij_sub
  have hinj : InjOn (tildeF lam) (frontier (stdOrthant (n + 1))) :=
    injOn_frontier_tildeF hlam hbij_sub
  let fB : frontier (stdOrthant (n + 1)) → frontier (polytopeF lam) :=
    fun p ↦ ⟨tildeF lam p.1, hmaps p.2⟩
  have hfB_cont : Continuous fB :=
    ((continuous_tildeF lam).comp continuous_subtype_val).subtype_mk _
  have hfB_bij : Function.Bijective fB := by
    refine ⟨fun a b hab ↦ Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨μ, hμ⟩
    obtain ⟨p, hp, rfl⟩ := hsurj hμ
    exact ⟨⟨p, hp⟩, rfl⟩
  have hfr_sub : frontier (stdOrthant (n + 1)) ⊆ stdOrthant (n + 1) :=
    (isClosed_stdOrthant (n + 1)).frontier_eq ▸ Set.sdiff_subset
  have hfB_closed : IsClosedMap fB := by
    intro s hs
    have hs_closed : IsClosed (Subtype.val '' s) :=
      (isClosed_frontier.isClosedEmbedding_subtypeVal).isClosedMap s hs
    let sD : Set (stdOrthant (n + 1)) := Subtype.val ⁻¹' (Subtype.val '' s)
    have hsD_closed : IsClosed sD := hs_closed.preimage continuous_subtype_val
    have himg_closed : IsClosed (((stdOrthant (n + 1)).domRestrict (tildeF lam)) '' sD) :=
      (isProperMap_tildeF lam).isClosedMap sD hsD_closed
    rw [IsEmbedding.subtypeVal.isClosed_iff]
    refine ⟨((stdOrthant (n + 1)).domRestrict (tildeF lam)) '' sD, himg_closed, ?_⟩
    ext μ
    simp only [mem_preimage, mem_image, Set.domRestrict_apply, fB, sD]
    constructor
    · rintro ⟨⟨p, hpD⟩, ⟨⟨p', hp'_fr⟩, hp'_s, hp'_eq⟩, hμ_eq⟩
      obtain rfl : p' = p := hp'_eq
      exact ⟨⟨p', hp'_fr⟩, hp'_s, Subtype.ext hμ_eq⟩
    · rintro ⟨⟨p, hp_fr⟩, hp_s, rfl⟩
      exact ⟨⟨p, hfr_sub hp_fr⟩, ⟨⟨p, hp_fr⟩, hp_s, rfl⟩, rfl⟩
  exact ⟨(Equiv.ofBijective fB hfB_bij).toHomeomorphOfContinuousClosed hfB_cont hfB_closed,
    fun _ ↦ rfl⟩

/-- **Global homeomorphism and `C^⊤` interior diffeomorphism for `tildeF`**:
for every `n : ℕ` and strictly increasing `lam : Fin n → ℝ`, `tildeF lam` restricts to a global
homeomorphism `stdOrthant n ≃ₜ polytopeF lam` and a `C^⊤` diffeomorphism between
`interior (stdOrthant n)` and `interior (polytopeF lam)`. -/
theorem tildeFHomeomorph {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ∃ (e : stdOrthant n ≃ₜ polytopeF lam)
      (eInt : interior (stdOrthant n) ≃ₜ interior (polytopeF lam))
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ p : stdOrthant n, (e p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ p : interior (stdOrthant n),
        (eInt p : EuclideanSpace ℝ (Fin n)) = tildeF lam p) ∧
      (∀ μ (hμ : μ ∈ interior (polytopeF lam)),
        g μ = (eInt.symm ⟨μ, hμ⟩ : EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ ⊤ g (interior (polytopeF lam)) := by
  induction n with
  | zero => exact tildeFHomeomorph_zero
  | succ n ih =>
    cases n with
    | zero => exact tildeFHomeomorph_one hlam
    | succ m =>
      have hbij_sub : ∀ i : Fin (m + 1 + 1),
          Set.BijOn (tildeF (lam ∘ i.succAbove)) (stdOrthant (m + 1))
            (polytopeF (lam ∘ i.succAbove)) := by
        intro i
        obtain ⟨eHat, _, _, heHat, _, _, _⟩ := ih (hlam.comp (Fin.strictMono_succAbove i))
        refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hpeq ↦ ?_, fun μ hμ ↦ ?_⟩
        · rw [← heHat ⟨p, hp⟩]
          exact (eHat ⟨p, hp⟩).2
        · have hsub : eHat ⟨p₁, hp₁⟩ = eHat ⟨p₂, hp₂⟩ :=
            Subtype.ext ((heHat ⟨p₁, hp₁⟩).trans (hpeq.trans (heHat ⟨p₂, hp₂⟩).symm))
          exact congrArg Subtype.val (eHat.injective hsub)
        · refine ⟨(eHat.symm ⟨μ, hμ⟩).1, (eHat.symm ⟨μ, hμ⟩).2, ?_⟩
          rw [← heHat (eHat.symm ⟨μ, hμ⟩)]
          exact congrArg Subtype.val (eHat.apply_symm_apply ⟨μ, hμ⟩)
      exact homeomorph_of_proper_localDiffeo
        (isClosed_stdOrthant (m + 1 + 1)) (convex_stdOrthant (m + 1 + 1))
        (isClosed_polytopeF lam) (convex_polytopeF lam)
        le_top
        (continuous_tildeF lam).continuousOn (isProperMap_tildeF lam)
        (contDiffOn_tildeF_interior hlam)
        (fun _ hp ↦ isInvertible_fderiv_tildeF hlam hp)
        (exists_mem_interior_tildeF_mem_interior hlam)
        (tildeF_frontier_homeomorph hlam hbij_sub)
        (fun _ hp ↦ tildeF_notMem_frontier_of_mem_interior hlam hp)

end DiagonalInductiveHomeomorphism

section GeneralHermitianHomeomorphism

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

end GeneralHermitianHomeomorphism

section SphereAndTraceSlices

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

end SphereAndTraceSlices

end RealRooted.LeiteTomei

end
