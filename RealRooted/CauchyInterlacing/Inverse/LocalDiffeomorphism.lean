module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Inverse spectral interlacing: LocalDiffeomorphism

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/RealAnalysisLemma.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace RealRooted.LeiteTomei

section GlobalHomeomorphism

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous map on a closed subset `D` of a finite-dimensional real normed space whose
preimages of bounded sets in `D` are bounded is proper on `D`. -/
theorem isProperMap_domRestrict_of_isBounded_preimage {D : Set E} (hD : IsClosed D)
    {H : E → F} (hcont : ContinuousOn H D)
    (hbdd : ∀ B : Set F, Bornology.IsBounded B → Bornology.IsBounded (D ∩ H ⁻¹' B)) :
    IsProperMap (D.domRestrict H) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have : ProperSpace F := FiniteDimensional.proper_rclike ℝ F
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont.domRestrict, fun K hK ↦ ?_⟩
  have hpre_closed : IsClosed (D ∩ H ⁻¹' K) :=
    hcont.preimage_isClosed_of_isClosed hD hK.isClosed
  have hpre_bdd : Bornology.IsBounded (D ∩ H ⁻¹' K) := hbdd K hK.isBounded
  have hcomp : IsCompact (D ∩ H ⁻¹' K) :=
    Metric.isCompact_of_isClosed_isBounded hpre_closed hpre_bdd
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert hcomp using 1
  ext x
  simp [Set.domRestrict, and_comm]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma image_segment_frontier_of_mem_compl {D : Set E} {P : Set F}
    (hD : Convex ℝ D) (hP : IsClosed P) {H : E → F}
    (hcont : ContinuousOn H (interior D))
    {v₀ w : E} (hv₀ : v₀ ∈ interior D) (hw : w ∈ interior D)
    (hHv₀ : H v₀ ∈ P) (hHw : H w ∉ P) :
    ∃ z ∈ interior D, H z ∈ frontier P := by
  let γ : ℝ → E := fun t ↦ (1 - t) • v₀ + t • w
  have hγ_int : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ interior D := fun t ht ↦
    hD.interior hv₀ hw (by linarith [ht.1, ht.2]) ht.1 (by ring)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcomp_cont : ContinuousOn (H ∘ γ) (Icc 0 1) :=
    hcont.comp hγ_cont.continuousOn fun t ht ↦ hγ_int t ht
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | H (γ t) ∈ P}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hHv₀⟩
  have hS_closed : IsClosed S := by
    have hpre : S = (Icc (0 : ℝ) 1) ∩ (H ∘ γ) ⁻¹' P := by
      ext t; simp [S]
    rw [hpre]
    exact hcomp_cont.preimage_isClosed_of_isClosed isClosed_Icc hP
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ hHw ?_
    simpa [γ, h1] using ht₀_mem.2
  have ht₀_fr : H (γ t₀) ∈ frontier P := by
    rw [hP.frontier_eq]
    refine ⟨ht₀_mem.2, fun hint ↦ ?_⟩
    have hnhds : (H ∘ γ) ⁻¹' interior P ∈ 𝓝[Icc 0 1] t₀ :=
      (hcomp_cont t₀ ht₀_mem.1) (isOpen_interior.mem_nhds hint)
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
    obtain ⟨U, hU, hUsub⟩ := hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let t₁ : ℝ := min 1 (t₀ + ε / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt_one (by linarith)
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_mem.1.1, ht₁_gt], min_le_left _ _⟩
    have ht₁_U : t₁ ∈ U := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      linarith [min_le_right (1 : ℝ) (t₀ + ε / 2)]))
    have ht₁_S : t₁ ∈ S := ⟨ht₁_Icc, interior_subset (hUsub ⟨ht₁_U, ht₁_Icc⟩)⟩
    exact (le_csSup hS_bdd ht₁_S).not_gt ht₁_gt
  exact ⟨γ t₀, hγ_int t₀ ht₀_mem.1, ht₀_fr⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A convex path cannot leave the target without crossing its excluded frontier. -/
private lemma mapsTo_interior_of_frontier_avoidance {D : Set E} {P : Set F}
    (hD_conv : Convex ℝ D) (hP_closed : IsClosed P) {H : E → F}
    (h2_cont : ContinuousOn H (interior D))
    {v₀ : E} (hv₀ : v₀ ∈ interior D) (hHv₀ : H v₀ ∈ interior P)
    (h5 : ∀ x ∈ interior D, H x ∉ frontier P) :
    MapsTo H (interior D) (interior P) := by
  intro w hw
  have hHw_P : H w ∈ P := by
    by_contra hnot
    obtain ⟨z, hz, hz_fr⟩ :=
      image_segment_frontier_of_mem_compl hD_conv hP_closed h2_cont hv₀ hw
        (interior_subset hHv₀) hnot
    exact h5 z hz hz_fr
  have hdiff : interior P = P \ frontier P := by
    rw [hP_closed.frontier_eq, Set.sdiff_sdiff_cancel_left interior_subset]
  rw [hdiff]
  exact ⟨hHw_P, h5 w hw⟩

/-- The inverse function theorem supplies local homeomorphisms on the interiors. -/
private lemma isLocalHomeomorph_interior {D : Set E} {P : Set F}
    {n : ℕ∞ω} (hn : 1 ≤ n) {H : E → F}
    (h2_diff : ContDiffOn ℝ n H (interior D))
    (h2_inv : ∀ x ∈ interior D, (fderiv ℝ H x).IsInvertible)
    (hmaps_int : MapsTo H (interior D) (interior P)) :
    IsLocalHomeomorph (fun x : interior D ↦ (⟨H x.1, hmaps_int x.2⟩ : interior P)) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let hInt : interior D → interior P := fun x ↦ ⟨H x.1, hmaps_int x.2⟩
  have hInt_cont : Continuous hInt := h2_diff.continuousOn.domRestrict.subtype_mk _
  intro x
  obtain ⟨L, hL⟩ := h2_inv x.1 x.2
  obtain ⟨Θ, hΘ_eq, hxΘ, hΘ_sub, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph h2_diff isOpen_interior x.2 hn hL
  let invF : interior P → interior D := fun y ↦
    if hy : y.1 ∈ Θ.target then ⟨Θ.symm y.1, hΘ_sub (Θ.map_target hy)⟩ else x
  have hinv_cont : ContinuousOn invF (Subtype.val ⁻¹' Θ.target) := by
    have hc : ContinuousOn (fun y : interior P ↦ Θ.symm y.1) (Subtype.val ⁻¹' Θ.target) :=
      Θ.continuousOn_symm.comp continuous_subtype_val.continuousOn (fun _ hy ↦ hy)
    have hc' : Continuous (fun y : (Subtype.val ⁻¹' Θ.target : Set (interior P)) ↦
        (⟨Θ.symm y.1.1, hΘ_sub (Θ.map_target y.2)⟩ : interior D)) :=
      (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    refine hc'.congr fun y ↦ ?_
    change (⟨Θ.symm y.1.1, hΘ_sub (Θ.map_target y.2)⟩ : interior D) = invF y.1
    simp only [invF]
    split_ifs with hy
    · rfl
    · exact absurd y.2 hy
  let Φ : OpenPartialHomeomorph (interior D) (interior P) :=
    { toFun := hInt
      invFun := invF
      source := Subtype.val ⁻¹' Θ.source
      target := Subtype.val ⁻¹' Θ.target
      map_source' u hu := by
        change H u.1 ∈ Θ.target
        rw [← hΘ_eq]
        exact Θ.map_source hu
      map_target' y hy := by
        change y.1 ∈ Θ.target at hy
        simp only [mem_preimage, invF]
        split_ifs
        exact Θ.map_target hy
      left_inv' u hu := by
        have hHu : H u.1 ∈ Θ.target := by rw [← hΘ_eq]; exact Θ.map_source hu
        simp only [hInt, invF]
        split_ifs
        ext
        change Θ.symm (H u.1) = u.1
        rw [← hΘ_eq]
        exact Θ.left_inv hu
      right_inv' y hy := by
        change y.1 ∈ Θ.target at hy
        simp only [hInt, invF]
        split_ifs
        ext
        change H (Θ.symm y.1) = y.1
        rw [← hΘ_eq]
        exact Θ.right_inv hy
      open_source := Θ.open_source.preimage continuous_subtype_val
      open_target := Θ.open_target.preimage continuous_subtype_val
      continuousOn_toFun := hInt_cont.continuousOn
      continuousOn_invFun := hinv_cont }
  exact ⟨Φ, hxΘ, rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Properness on the closed domain restricts to its interior when frontiers correspond. -/
private lemma isProperMap_interior {D : Set E} {P : Set F}
    (hD_closed : IsClosed D) {H : E → F}
    (h1_cont : ContinuousOn H D) (h1_prop : IsProperMap (D.domRestrict H))
    (eB : frontier D ≃ₜ frontier P) (heB : ∀ x : frontier D, (eB x : F) = H x.1)
    (hmaps_int : MapsTo H (interior D) (interior P)) :
    IsProperMap (fun x : interior D ↦ (⟨H x.1, hmaps_int x.2⟩ : interior P)) := by
  let hInt : interior D → interior P := fun x ↦ ⟨H x.1, hmaps_int x.2⟩
  have hInt_cont : Continuous hInt :=
    (h1_cont.mono interior_subset).domRestrict.subtype_mk _
  have hD_split : D = interior D ∪ frontier D := by
    rw [← closure_eq_interior_union_frontier, hD_closed.closure_eq]
  have hint_disj_fr : Disjoint (interior P) (frontier P) := disjoint_interior_frontier
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hInt_cont, fun K hK ↦ ?_⟩
  have hKF : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have hD_comp : IsCompact ((D.domRestrict H) ⁻¹' (Subtype.val '' K)) :=
    h1_prop.isCompact_preimage hKF
  have hE_comp : IsCompact (Subtype.val '' ((D.domRestrict H) ⁻¹' (Subtype.val '' K))) :=
    hD_comp.image continuous_subtype_val
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have himg : (Subtype.val '' (hInt ⁻¹' K) : Set E) =
      Subtype.val '' ((D.domRestrict H) ⁻¹' (Subtype.val '' K)) := by
    ext u
    simp only [mem_image, mem_preimage, Subtype.exists, Set.domRestrict_apply, hInt]
    constructor
    · rintro ⟨u', hu_int, hHuK, hu'⟩
      subst hu'
      exact ⟨u', interior_subset hu_int, ⟨H u', hmaps_int hu_int, hHuK, rfl⟩, rfl⟩
    · rintro ⟨u', hu_D, ⟨y, hy_int, hyK, hyu⟩, hu'⟩
      subst hu'
      have hu_int : u' ∈ interior D := by
        have hu_split : u' ∈ interior D ∪ frontier D := hD_split ▸ hu_D
        rcases hu_split with hu_int | hu_fr
        · exact hu_int
        · exfalso
          have hfr : H u' ∈ frontier P := by rw [← heB ⟨u', hu_fr⟩]; exact (eB ⟨u', hu_fr⟩).2
          rw [← hyu] at hfr
          exact hint_disj_fr.notMem_of_mem_left hy_int hfr
      have hmemK : (⟨H u', hmaps_int hu_int⟩ : interior P) ∈ K := by
        have hy_sub : (⟨H u', hmaps_int hu_int⟩ : interior P) = ⟨y, hy_int⟩ :=
          Subtype.ext hyu.symm
        rw [hy_sub]
        exact hyK
      exact ⟨u', hu_int, hmemK, rfl⟩
  rw [himg]
  exact hE_comp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- Interior and frontier homeomorphisms assemble into the closed-domain homeomorphism. -/
private lemma exists_homeomorph_of_interior_frontier {D : Set E} {P : Set F}
    (hD_closed : IsClosed D) (hP_closed : IsClosed P) {H : E → F}
    (h1_cont : ContinuousOn H D) (h1_prop : IsProperMap (D.domRestrict H))
    (hmaps_int : MapsTo H (interior D) (interior P)) (hmaps_D : MapsTo H D P)
    (eInt : interior D ≃ₜ interior P)
    (heInt : ∀ x : interior D, (eInt x : F) = H x.1)
    (eB : frontier D ≃ₜ frontier P) (heB : ∀ x : frontier D, (eB x : F) = H x.1) :
    ∃ e : D ≃ₜ P, ∀ x : D, (e x : F) = H x.1 := by
  let hInt : interior D → interior P := fun x ↦ ⟨H x.1, hmaps_int x.2⟩
  have hInt_eq : hInt = eInt := funext fun x ↦ Subtype.ext (heInt x).symm
  have hInt_inj : Function.Injective hInt := hInt_eq.symm ▸ eInt.injective
  have hInt_surj : Function.Surjective hInt := hInt_eq.symm ▸ eInt.surjective
  have hD_split : D = interior D ∪ frontier D := by
    rw [← closure_eq_interior_union_frontier, hD_closed.closure_eq]
  have hP_split : P = interior P ∪ frontier P := by
    rw [← closure_eq_interior_union_frontier, hP_closed.closure_eq]
  have hfr_sub_D : frontier D ⊆ D := hD_closed.frontier_eq ▸ Set.sdiff_subset
  have hint_disj_fr : Disjoint (interior P) (frontier P) := disjoint_interior_frontier
  let fD : D → P := fun x ↦ ⟨H x.1, hmaps_D x.2⟩
  have hfD_cont : Continuous fD := h1_cont.domRestrict.subtype_mk fun x ↦ hmaps_D x.2
  have hfD_inj : Function.Injective fD := by
    intro x₁ x₂ heq
    have hH : H x₁.1 = H x₂.1 := congrArg Subtype.val heq
    have hx₁ : x₁.1 ∈ interior D ∪ frontier D := hD_split ▸ x₁.2
    have hx₂ : x₂.1 ∈ interior D ∪ frontier D := hD_split ▸ x₂.2
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · have hinj := congrArg (Subtype.val : interior D → E)
        (hInt_inj (a₁ := ⟨x₁.1, hx₁⟩) (a₂ := ⟨x₂.1, hx₂⟩) (Subtype.ext hH))
      exact Subtype.ext hinj
    · exfalso
      have h1 : H x₁.1 ∈ interior P := hmaps_int hx₁
      have h2 : H x₂.1 ∈ frontier P := by rw [← heB ⟨x₂.1, hx₂⟩]; exact (eB ⟨x₂.1, hx₂⟩).2
      exact hint_disj_fr.notMem_of_mem_left h1 (hH ▸ h2)
    · exfalso
      have h1 : H x₁.1 ∈ frontier P := by rw [← heB ⟨x₁.1, hx₁⟩]; exact (eB ⟨x₁.1, hx₁⟩).2
      have h2 : H x₂.1 ∈ interior P := hmaps_int hx₂
      exact hint_disj_fr.notMem_of_mem_left h2 (hH ▸ h1)
    · have hbe : eB ⟨x₁.1, hx₁⟩ = eB ⟨x₂.1, hx₂⟩ :=
        Subtype.ext (by rw [heB ⟨x₁.1, hx₁⟩, heB ⟨x₂.1, hx₂⟩, hH])
      have hb := congrArg Subtype.val (eB.injective hbe)
      exact Subtype.ext hb
  have hfD_surj : Function.Surjective fD := by
    intro y
    have hy : y.1 ∈ interior P ∪ frontier P := hP_split ▸ y.2
    rcases hy with hy | hy
    · obtain ⟨x, hx⟩ := hInt_surj ⟨y.1, hy⟩
      refine ⟨⟨x.1, interior_subset x.2⟩, Subtype.ext ?_⟩
      change H x.1 = y.1
      exact congrArg Subtype.val hx
    · let x := eB.symm ⟨y.1, hy⟩
      refine ⟨⟨x.1, hfr_sub_D x.2⟩, Subtype.ext ?_⟩
      change H x.1 = y.1
      rw [← heB x]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨y.1, hy⟩)
  have hfD_proper : IsProperMap fD := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hfD_cont, fun K hK ↦ ?_⟩
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hpre := h1_prop.isCompact_preimage hK'
    have hpre_eq : fD ⁻¹' K = (D.domRestrict H) ⁻¹' (Subtype.val '' K) := by
      ext x
      simp only [mem_preimage, mem_image, Subtype.exists, Set.domRestrict_apply, fD]
      constructor
      · intro hxK
        exact ⟨H x.1, hmaps_D x.2, hxK, rfl⟩
      · rintro ⟨y, hyP, hyK, hyx⟩
        have hy_sub : (⟨H x.1, hmaps_D x.2⟩ : P) = ⟨y, hyP⟩ := Subtype.ext hyx.symm
        rw [hy_sub]
        exact hyK
    rw [hpre_eq]
    exact hpre
  let e : D ≃ₜ P :=
    (Equiv.ofBijective fD ⟨hfD_inj, hfD_surj⟩).toHomeomorphOfContinuousClosed
      hfD_cont hfD_proper.isClosedMap
  exact ⟨e, fun _ ↦ rfl⟩

open Classical in
/-- The inverse function theorem makes the global interior inverse smooth. -/
private lemma contDiffOn_inverse_of_homeomorph {D : Set E} {P : Set F}
    {n : ℕ∞ω} (hn : 1 ≤ n) {H : E → F}
    (h2_diff : ContDiffOn ℝ n H (interior D))
    (h2_inv : ∀ x ∈ interior D, (fderiv ℝ H x).IsInvertible)
    (hmaps_int : MapsTo H (interior D) (interior P))
    (eInt : interior D ≃ₜ interior P)
    (heInt : ∀ x : interior D, (eInt x : F) = H x.1) :
    ContDiffOn ℝ n
      (fun y ↦ if hy : y ∈ interior P then (eInt.symm ⟨y, hy⟩ : E) else 0)
      (interior P) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let g : F → E := fun y ↦ if hy : y ∈ interior P then (eInt.symm ⟨y, hy⟩ : E) else 0
  let hInt : interior D → interior P := fun x ↦ ⟨H x.1, hmaps_int x.2⟩
  have hInt_eq : hInt = eInt := funext fun x ↦ Subtype.ext (heInt x).symm
  have hInt_inj : Function.Injective hInt := hInt_eq.symm ▸ eInt.injective
  intro y hy
  let x : interior D := eInt.symm ⟨y, hy⟩
  obtain ⟨L, hL⟩ := h2_inv x.1 x.2
  obtain ⟨Θ, hΘ_eq, hxΘ, hΘ_sub, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph h2_diff isOpen_interior x.2 hn hL
  have hy_tgt : y ∈ Θ.target := by
    have hHx : H x.1 = y := by
      have happ : eInt x = ⟨y, hy⟩ := eInt.apply_symm_apply ⟨y, hy⟩
      exact (heInt _).symm.trans (congrArg Subtype.val happ)
    rw [← hHx, ← hΘ_eq]
    exact Θ.map_source hxΘ
  have hev : g =ᶠ[𝓝 y] Θ.symm := by
    have hmem : Θ.target ∩ interior P ∈ 𝓝 y :=
      (Θ.open_target.inter isOpen_interior).mem_nhds ⟨hy_tgt, hy⟩
    refine eventually_of_mem hmem fun z ⟨hz_tgt, hz_int⟩ ↦ ?_
    change (if hz : z ∈ interior P then (eInt.symm ⟨z, hz⟩ : E) else 0) = Θ.symm z
    rw [dite_eq_left_of_eq_true (eq_true hz_int)]
    have hHz : H (Θ.symm z) = z := by rw [← hΘ_eq]; exact Θ.right_inv hz_tgt
    have hHe : H (eInt.symm ⟨z, hz_int⟩).1 = z := by
      have happ : eInt (eInt.symm ⟨z, hz_int⟩) = ⟨z, hz_int⟩ := eInt.apply_symm_apply ⟨z, hz_int⟩
      exact (heInt _).symm.trans (congrArg Subtype.val happ)
    exact congrArg Subtype.val (hInt_inj (a₁ := eInt.symm ⟨z, hz_int⟩)
      (a₂ := ⟨Θ.symm z, hΘ_sub (Θ.map_target hz_tgt)⟩) (Subtype.ext (hHe.trans hHz.symm)))
  exact ((hΘ_symm.contDiffWithinAt hy_tgt).contDiffAt (Θ.open_target.mem_nhds hy_tgt)
    |>.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Global homeomorphism lemma**: let `D ⊆ E` and `P ⊆ F` be closed
convex subsets of finite-dimensional real normed spaces, and `H : E → F` satisfy:
- (H1) `H` is continuous and proper on `D`;
- (H2) `H` is `C^n` (`1 ≤ n`) with invertible Fréchet derivative on `interior D`;
- (H3) `H v₀ ∈ interior P` for some `v₀ ∈ interior D`;
- (H4) `H` restricts to a homeomorphism `frontier D ≃ₜ frontier P`;
- (H5) `H (interior D)` is disjoint from `frontier P`.

Then `H` maps `D` onto `P`, restricts to a global homeomorphism `e : D ≃ₜ P`, and restricts to a
homeomorphism `eInt : interior D ≃ₜ interior P` which is `C^n` with `C^n` inverse (a `C^n`
diffeomorphism between open subsets of `E` and `F`). -/
theorem homeomorph_of_proper_localDiffeo {D : Set E} {P : Set F}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    {n : ℕ∞ω} (hn : 1 ≤ n) {H : E → F}
    (h1_cont : ContinuousOn H D) (h1_prop : IsProperMap (D.domRestrict H))
    (h2_diff : ContDiffOn ℝ n H (interior D))
    (h2_inv : ∀ x ∈ interior D, (fderiv ℝ H x).IsInvertible)
    (h3 : ∃ v₀ ∈ interior D, H v₀ ∈ interior P)
    (h4 : ∃ eB : frontier D ≃ₜ frontier P, ∀ x : frontier D, (eB x : F) = H x.1)
    (h5 : ∀ x ∈ interior D, H x ∉ frontier P) :
    ∃ (e : D ≃ₜ P) (eInt : interior D ≃ₜ interior P) (g : F → E),
      (∀ x : D, (e x : F) = H x.1) ∧
      (∀ x : interior D, (eInt x : F) = H x.1) ∧
      (∀ y (hy : y ∈ interior P), g y = (eInt.symm ⟨y, hy⟩ : E)) ∧
      ContDiffOn ℝ n g (interior P) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  have : ProperSpace F := FiniteDimensional.proper_rclike ℝ F
  have : LocallyCompactSpace (interior P) := isOpen_interior.locallyCompactSpace
  have : LocallyCompactSpace P := hP_closed.locallyCompactSpace
  obtain ⟨v₀, hv₀, hHv₀⟩ := h3
  obtain ⟨eB, heB⟩ := h4
  have h2_cont : ContinuousOn H (interior D) := h2_diff.continuousOn
  have hfr_sub_P : frontier P ⊆ P := hP_closed.frontier_eq ▸ Set.sdiff_subset
  have hD_split : D = interior D ∪ frontier D := by
    rw [hD_closed.frontier_eq]
    ext x
    simp only [mem_union, Set.mem_sdiff]
    by_cases h : x ∈ interior D
    · simp [h, interior_subset h]
    · simp [h]
  -- Step 1: `H` maps `interior D` into `interior P`, and `D` into `P`.
  have hmaps_int : MapsTo H (interior D) (interior P) :=
    mapsTo_interior_of_frontier_avoidance hD_conv hP_closed h2_cont hv₀ hHv₀ h5
  have hmaps_D : MapsTo H D P := by
    intro x hx
    rw [hD_split] at hx
    rcases hx with hx | hx
    · exact interior_subset (hmaps_int hx)
    · rw [← heB ⟨x, hx⟩]
      exact hfr_sub_P (eB ⟨x, hx⟩).2
  -- Step 2: `hInt : interior D → interior P` is a proper local homeomorphism.
  let hInt : interior D → interior P := fun x ↦ ⟨H x.1, hmaps_int x.2⟩
  have hInt_cont : Continuous hInt := h2_cont.domRestrict.subtype_mk fun x ↦ hmaps_int x.2
  have hInt_loc : IsLocalHomeomorph hInt :=
    isLocalHomeomorph_interior hn h2_diff h2_inv hmaps_int
  have hInt_proper : IsProperMap hInt :=
    isProperMap_interior hD_closed h1_cont h1_prop eB heB hmaps_int
  -- Step 3: Covering map + clopen range on convex/contractible interiors -> `hInt` is bijective.
  have hInt_cov : IsCoveringMap hInt :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
      IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
        hInt_loc.isLocalHomeomorphOn fun K _ hK ↦ hInt_proper.isCompact_preimage hK
  have : Nonempty (interior D) := ⟨⟨v₀, hv₀⟩⟩
  have : Nonempty (interior P) := ⟨⟨H v₀, hHv₀⟩⟩
  have hP_path : IsPathConnected (interior P) := hP_conv.interior.isPathConnected ⟨H v₀, hHv₀⟩
  have : PreconnectedSpace (interior P) :=
    isPreconnected_iff_preconnectedSpace.mp hP_path.isConnected.isPreconnected
  have : PathConnectedSpace (interior D) :=
    isPathConnected_iff_pathConnectedSpace.mp (hD_conv.interior.isPathConnected ⟨v₀, hv₀⟩)
  have : ContractibleSpace (interior P) :=
    hP_conv.interior.contractibleSpace ⟨H v₀, hHv₀⟩
  have hInt_inj : Function.Injective hInt := hInt_cov.injective
  have hInt_closed : IsClosedMap hInt := hInt_proper.isClosedMap
  have hInt_surj : Function.Surjective hInt := by
    rw [← Set.range_eq_univ]
    refine IsClopen.eq_univ ⟨hInt_closed.isClosed_range, hInt_loc.isOpenMap.isOpen_range⟩
      ⟨⟨H v₀, hHv₀⟩, ⟨⟨v₀, hv₀⟩, rfl⟩⟩
  let eInt : interior D ≃ₜ interior P :=
    (Equiv.ofBijective hInt ⟨hInt_inj, hInt_surj⟩).toHomeomorphOfContinuousClosed
      hInt_cont hInt_closed
  -- Step 4: Assemble `e : D ≃ₜ P` from `eInt` on the interior and `eB` on the frontier.
  obtain ⟨e, he⟩ := exists_homeomorph_of_interior_frontier hD_closed hP_closed
    h1_cont h1_prop hmaps_int hmaps_D eInt (fun _ ↦ rfl) eB heB
  -- Step 5: `C^n` regularity of `eInt.symm` on `interior P`.
  let g : F → E := fun y ↦ if hy : y ∈ interior P then (eInt.symm ⟨y, hy⟩ : E) else 0
  refine ⟨e, eInt, g, he, fun x ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · change (hInt x : F) = H x.1; rfl
  · simp [g, hy]
  · exact contDiffOn_inverse_of_homeomorph hn h2_diff h2_inv hmaps_int eInt (fun _ ↦ rfl)

end GlobalHomeomorphism

end RealRooted.LeiteTomei
