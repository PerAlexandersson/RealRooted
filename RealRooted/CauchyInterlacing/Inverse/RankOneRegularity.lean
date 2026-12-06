module

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward
import RealRooted.CauchyInterlacing.Inverse.LocalDiffeomorphism
import RealRooted.CauchyInterlacing.Inverse.SimpleEigenvalueCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Inverse spectral interlacing: RankOneRegularity

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/RankOneRegularity.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.L2Operator

namespace RealRooted.LeiteTomei

section RankOneHelpers

private lemma mulVec_vecMulVec_real {m : ℕ} (v w x : Fin m → ℝ) :
    Matrix.vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mulVec_rankOnePerturb_real {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (x : Fin m → ℝ) :
    rankOnePerturb S p *ᵥ x = S *ᵥ x + (p.ofLp ⬝ᵥ x) • p.ofLp := by
  rw [rankOnePerturb_def, Matrix.add_mulVec, mulVec_vecMulVec_real, star_trivial]

private lemma strictMono_fin_of_lt_add_one {m : ℕ} {f : Fin m → ℝ}
    (h : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, f i < f ⟨i.1 + 1, hi⟩) : StrictMono f := by
  have hstep : ∀ (k d : ℕ) (hk : k + d + 1 < m),
      f ⟨k, by lia⟩ < f ⟨k + d + 1, hk⟩ := by
    intro k d
    induction d with
    | zero => intro hk; exact h ⟨k, by lia⟩ hk
    | succ d ih =>
      intro hk
      have h1 := ih (by lia)
      have h2 := h ⟨k + d + 1, by lia⟩ hk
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

end RankOneHelpers

section EigenvalueCoincidence

/-- **Eigenvalue coincidence criterion (the paper (iv))**: for strictly increasing
`lam`, `tildeF lam p` shares the eigenvalue `lam i` with `Matrix.diagonal lam` if and only if
`p i = 0`. -/
theorem tildeF_eq_lambda_iff {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∃ j : Fin n, tildeF lam p j = lam i) ↔ p i = 0 := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  let T : Matrix (Fin n) (Fin n) ℝ := rankOnePerturb D p
  have hT : T.IsHermitian := isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) p
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨y, hy_norm, hy_eig⟩ := exists_unit_eigenvector_eigenvaluesInc hT j
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, norm_zero] at hy_norm
      exact zero_ne_one hy_norm
    rw [tildeF_def, mapF_apply] at hj
    have hy_eig' : T *ᵥ y.ofLp = lam i • y.ofLp := by
      rwa [hj] at hy_eig
    have hcoord_i := congrFun hy_eig' i
    change (T *ᵥ y.ofLp) i = lam i * y i at hcoord_i
    rw [mulVec_rankOnePerturb_real] at hcoord_i
    simp only [D, Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord_i
    have hprod : (p.ofLp ⬝ᵥ y.ofLp) * p i = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hdot | hpi
    · have hDeig : D *ᵥ y.ofLp = lam i • y.ofLp := by
        have hT' := hy_eig'
        rw [mulVec_rankOnePerturb_real, hdot, zero_smul, add_zero] at hT'
        exact hT'
      have hy_zero : ∀ r : Fin n, r ≠ i → y r = 0 := fun r hri ↦ by
        have hr := congrFun hDeig r
        simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hr
        have hne : lam r - lam i ≠ 0 := sub_ne_zero.mpr (hlam.injective.ne hri)
        have hfac : (lam r - lam i) * y r = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have hyi_ne : y i ≠ 0 := by
        intro hyi0
        apply hy_ne
        ext r
        by_cases hri : r = i
        · subst hri; exact hyi0
        · exact hy_zero r hri
      have hdot_eq : p.ofLp ⬝ᵥ y.ofLp = p i * y i := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single i]
        · intro r _ hri
          rw [hy_zero r hri, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdot_eq] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hyi_ne
    · exact hpi
  · intro hpi
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have he_ne : e ≠ 0 := by
      intro he0
      have h1 : e i = (0 : EuclideanSpace ℝ (Fin n)) i :=
        congrFun (congrArg WithLp.ofLp he0) i
      simp [e] at h1
    have hdot : p.ofLp ⬝ᵥ e.ofLp = 0 := by
      simp only [dotProduct, e, PiLp.ofLp_single, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp [hpi]
      · intro r _ hri
        simp [hri]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have he_eig : T *ᵥ e.ofLp = lam i • e.ofLp := by
      rw [mulVec_rankOnePerturb_real, hdot, zero_smul, add_zero]
      ext r
      simp only [D, Matrix.mulVec_diagonal, e, PiLp.ofLp_single, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
    obtain ⟨j, hj⟩ := exists_eigenvaluesInc_eq_of_eigenvector hT he_ne he_eig
    exact ⟨j, hj⟩

end EigenvalueCoincidence

section InteriorAndProperness

/-- Every interior point of `stdOrthant n` maps into the interior of `polytopeF lam`. -/
theorem tildeF_mem_interior_polytopeF_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ interior (stdOrthant n)) :
    tildeF lam p ∈ interior (polytopeF lam) := by
  have hmem := tildeF_mem_polytopeF_of_mono hlam.monotone p
  rw [interior_stdOrthant] at hp
  rw [interior_polytopeF hlam]
  intro i
  refine ⟨lt_of_le_of_ne (hmem i).1 ?_, fun hi ↦ lt_of_le_of_ne ((hmem i).2 hi) ?_⟩
  · intro heq
    exact (hp i).ne' ((tildeF_eq_lambda_iff hlam p i).mp ⟨i, heq.symm⟩)
  · intro heq
    exact (hp ⟨i.1 + 1, hi⟩).ne' ((tildeF_eq_lambda_iff hlam p ⟨i.1 + 1, hi⟩).mp ⟨i, heq⟩)

/-- **Simplicity on the interior (the paper (i), `𝒟_d ⊆ ∂𝒟`)**: for strictly
increasing `lam`, `tildeF lam p` has simple (strictly increasing) spectrum at every
`p ∈ interior (stdOrthant n)`. -/
theorem strictMono_tildeF_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ interior (stdOrthant n)) :
    StrictMono (tildeF lam p) := by
  have hint := tildeF_mem_interior_polytopeF_of_mem_interior hlam hp
  rw [interior_polytopeF hlam] at hint
  exact strictMono_fin_of_lt_add_one fun i hi ↦ ((hint i).2 hi).trans (hint ⟨i.1 + 1, hi⟩).1

/-- **Hypothesis (H3) for `tildeF`**: for strictly increasing `lam`, there
exists `p ∈ interior (stdOrthant n)` such that `tildeF lam p ∈ interior (polytopeF lam)`. -/
theorem exists_mem_interior_tildeF_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) :
    ∃ p ∈ interior (stdOrthant n), tildeF lam p ∈ interior (polytopeF lam) := by
  let p₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hp₀ : p₀ ∈ interior (stdOrthant n) := by
    rw [interior_stdOrthant]
    intro _
    simp [p₀]
  exact ⟨p₀, hp₀, tildeF_mem_interior_polytopeF_of_mem_interior hlam hp₀⟩

/-- **Hypothesis (H5) for `tildeF`**: `tildeF lam` maps `interior (stdOrthant n)` disjointly from
`frontier (polytopeF lam)`. -/
theorem tildeF_notMem_frontier_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ interior (stdOrthant n)) :
    tildeF lam p ∉ frontier (polytopeF lam) := by
  have hint := tildeF_mem_interior_polytopeF_of_mem_interior hlam hp
  rw [(isClosed_polytopeF lam).frontier_eq]
  exact fun hfr ↦ hfr.2 hint

/-- **Hypothesis (H1) for `tildeF`**: the restriction of `tildeF lam` to
`stdOrthant n` is a proper map. -/
theorem isProperMap_tildeF {n : ℕ} (lam : Fin n → ℝ) :
    IsProperMap ((stdOrthant n).domRestrict (tildeF lam)) := by
  refine isProperMap_domRestrict_of_isBounded_preimage (isClosed_stdOrthant n)
    (continuous_tildeF lam).continuousOn fun B hB ↦ ?_
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  let C : ℝ := max R 0
  have hC_nonneg : 0 ≤ C := le_max_right R 0
  have hBC : ∀ μ ∈ B, ‖μ‖ ≤ C := fun μ hμ ↦ (hR μ hμ).trans (le_max_left R 0)
  let M : ℝ := Real.sqrt ((n : ℝ) * C + ∑ i : Fin n, |lam i|)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨M, fun p ⟨_, hpB⟩ ↦ ?_⟩
  let μ : EuclideanSpace ℝ (Fin n) := tildeF lam p
  have hμC : ‖μ‖ ≤ C := hBC μ hpB
  have hμ_coord : ∀ i : Fin n, |μ i| ≤ C := fun i ↦ (PiLp.norm_apply_le μ i).trans hμC
  let D := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  have hsum : ∑ i : Fin n, μ i = (∑ i : Fin n, lam i) + ‖p‖ ^ 2 := by
    have hs := sum_mapF hD p
    simpa [μ, tildeF_def, D, Matrix.trace_diagonal] using hs
  have hpsq : ‖p‖ ^ 2 ≤ (n : ℝ) * C + ∑ i : Fin n, |lam i| := by
    have hpeq : ‖p‖ ^ 2 = (∑ i : Fin n, μ i) - ∑ i : Fin n, lam i := by linarith
    rw [hpeq]
    calc (∑ i : Fin n, μ i) - ∑ i : Fin n, lam i
        ≤ |(∑ i : Fin n, μ i) - ∑ i : Fin n, lam i| := le_abs_self _
      _ ≤ |∑ i : Fin n, μ i| + |∑ i : Fin n, lam i| := abs_sub _ _
      _ ≤ (∑ i : Fin n, |μ i|) + ∑ i : Fin n, |lam i| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ _ : Fin n, C) + ∑ i : Fin n, |lam i| :=
          add_le_add_left (Finset.sum_le_sum fun i _ ↦ hμ_coord i) _
      _ = (n : ℝ) * C + ∑ i : Fin n, |lam i| := by
          simp [Finset.sum_const, Fintype.card_fin]
  exact Real.le_sqrt_of_sq_le hpsq

end InteriorAndProperness

section SmoothnessAndJacobian

private def rankOneBilinLin (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun u :=
    { toFun v := Matrix.vecMulVec u.ofLp v.ofLp
      map_add' v₁ v₂ := by
        ext i j
        simp only [Matrix.vecMulVec_apply, PiLp.add_apply, Matrix.add_apply]
        ring
      map_smul' c v := by
        ext i j
        simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
          RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := by
    ext v i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Matrix.vecMulVec_apply,
      PiLp.add_apply, Matrix.add_apply]
    ring
  map_smul' c u := by
    ext v i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Matrix.vecMulVec_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, RingHom.id_apply]
    ring

private def rankOneBilinCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := (rankOneBilinLin n u).toContinuousLinearMap
      map_add' u₁ u₂ := by
        ext v i j
        simp [rankOneBilinLin, Matrix.vecMulVec_apply, add_mul]
      map_smul' c u := by
        ext v i j
        simp [rankOneBilinLin, Matrix.vecMulVec_apply] }

private lemma rankOneBilinCLM_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    rankOneBilinCLM n u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

private lemma rankOnePerturb_diagonal_eq {n : ℕ} (lam : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    rankOnePerturb (Matrix.diagonal lam) p =
      Matrix.diagonal lam + rankOneBilinCLM n p p := by
  rw [rankOnePerturb_def, rankOneBilinCLM_apply]
  ext i j
  simp [Matrix.vecMulVec_apply]

private lemma contDiff_rankOnePerturb_diagonal {n : ℕ} (lam : Fin n → ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin n) ↦
      rankOnePerturb (Matrix.diagonal lam) p) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) ↦ rankOnePerturb (Matrix.diagonal lam) p) =
      fun p ↦ Matrix.diagonal lam + rankOneBilinCLM n p p :=
    funext (rankOnePerturb_diagonal_eq lam)
  rw [heq]
  exact contDiff_const.add ((rankOneBilinCLM n).contDiff.clm_apply contDiff_id)

private def rankOnePerturbFDerivCLM {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  rankOneBilinCLM n p + (rankOneBilinCLM n).flip p

private lemma rankOnePerturbFDerivCLM_apply {n : ℕ}
    (p dp : EuclideanSpace ℝ (Fin n)) :
    rankOnePerturbFDerivCLM p dp =
      Matrix.vecMulVec p.ofLp dp.ofLp + Matrix.vecMulVec dp.ofLp p.ofLp := rfl

private lemma hasFDerivAt_rankOnePerturb_diagonal {n : ℕ} (lam : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      rankOnePerturb (Matrix.diagonal lam) x) (rankOnePerturbFDerivCLM p) p := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ rankOnePerturb (Matrix.diagonal lam) x) =
      fun x ↦ Matrix.diagonal lam + rankOneBilinCLM n x x :=
    funext (rankOnePerturb_diagonal_eq lam)
  rw [heq]
  have hbil := (rankOneBilinCLM n).hasFDerivAt.clm_apply (hasFDerivAt_id p)
  refine (hbil.const_add (Matrix.diagonal lam)).congr_fderiv ?_
  ext dp i j
  simp [rankOneBilinCLM_apply, rankOnePerturbFDerivCLM_apply, Matrix.vecMulVec_apply]

private lemma strictMono_eigenvaluesInc_of_mem_interior {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ interior (stdOrthant n)) :
    StrictMono
      (isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) p).eigenvaluesInc := by
  have hst := strictMono_tildeF_of_mem_interior hlam hp
  intro a b hab
  let a' : Fin n := Fin.cast (Fintype.card_fin n) a
  let b' : Fin n := Fin.cast (Fintype.card_fin n) b
  have hab' : a' < b' := Fin.lt_def.mpr (Fin.lt_def.mp hab)
  have hlt := hst hab'
  simpa only [tildeF_def, mapF_apply, a', b', Fin.cast_cast, Fin.cast_eq_self] using hlt

/-- **Smoothness of `tildeF` on the interior**: for strictly
increasing `lam`, `tildeF lam` is `C^⊤` on `interior (stdOrthant n)`. -/
theorem contDiffOn_tildeF_interior {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    ContDiffOn ℝ ⊤ (tildeF lam) (interior (stdOrthant n)) := by
  intro p hp
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ rankOnePerturb (Matrix.diagonal lam) x
  have hA : ∀ x, (A x).IsHermitian := fun x ↦
    isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) x
  have hsimple : StrictMono (hA p).eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hp
  have hpi : ContDiffAt ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ (tildeF lam x).ofLp) p := by
    rw [contDiffAt_pi]
    intro i
    exact contDiffAt_eigenvaluesInc_of_simple hA (contDiff_rankOnePerturb_diagonal lam).contDiffAt
      hsimple i
  exact ((WithLp.linearEquiv 2 ℝ
    (Fin n → ℝ)).toContinuousLinearEquiv.symm.contDiff.contDiffAt.comp p
    hpi).contDiffWithinAt

/-- **Hellmann–Feynman derivative formula for `tildeF`**: at any
interior point `p ∈ interior (stdOrthant n)` and for any orthonormal eigenbasis `w` of
`rankOnePerturb (Matrix.diagonal lam) p`, the `i`-th directional derivative of `tildeF lam` is
`2 * ⟪w i, p⟫_ℝ * ⟪w i, dp⟫_ℝ`. -/
theorem fderiv_tildeF_apply {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior (stdOrthant n))
    {w : Fin n → EuclideanSpace ℝ (Fin n)}
    (hw_norm : ∀ i, ‖w i‖ = 1)
    (hw_eig : ∀ i,
      rankOnePerturb (Matrix.diagonal lam) p *ᵥ (w i).ofLp =
        tildeF lam p i • (w i).ofLp)
    (dp : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (tildeF lam) p dp) i = 2 * ⟪w i, p⟫_ℝ * ⟪w i, dp⟫_ℝ := by
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ rankOnePerturb (Matrix.diagonal lam) x
  have hA : ∀ x, (A x).IsHermitian := fun x ↦
    isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) x
  have hsimple : StrictMono (hA p).eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hp
  have hfderiv_pi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (tildeF lam x).ofLp)
      (ContinuousLinearMap.pi fun r ↦ hellmannFeynmanCLM (w r) (rankOnePerturbFDerivCLM p)) p :=
    hasFDerivAt_pi.mpr fun r ↦
      hasFDerivAt_eigenvaluesInc_of_hasFDerivAt hA
        (contDiff_rankOnePerturb_diagonal lam).contDiffAt
        (hasFDerivAt_rankOnePerturb_diagonal lam p) hsimple r (hw_norm r) (hw_eig r)
  let toLpCLE := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  have hfderiv_all : HasFDerivAt (tildeF lam)
      (toLpCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun r ↦
          hellmannFeynmanCLM (w r) (rankOnePerturbFDerivCLM p))) p :=
    toLpCLE.hasFDerivAt.comp p hfderiv_pi
  rw [hfderiv_all.fderiv]
  change hellmannFeynmanCLM (w i) (rankOnePerturbFDerivCLM p) dp = _
  rw [hellmannFeynmanCLM_apply_eq_dotProduct, rankOnePerturbFDerivCLM_apply,
    Matrix.add_mulVec, mulVec_vecMulVec_real, mulVec_vecMulVec_real,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hwp : ⟪w i, p⟫_ℝ = (w i).ofLp ⬝ᵥ p.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hwdp : ⟪w i, dp⟫_ℝ = (w i).ofLp ⬝ᵥ dp.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hwp, hwdp, dotProduct_comm dp.ofLp (w i).ofLp, dotProduct_comm p.ofLp (w i).ofLp]
  ring

private def diagScaleLin {m : ℕ} (α : Fin m → ℝ) (hα : ∀ i, α i ≠ 0) :
    EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun y := WithLp.toLp 2 (fun i ↦ α i * y i)
  invFun z := WithLp.toLp 2 (fun i ↦ (α i)⁻¹ * z i)
  left_inv y := by
    ext i
    exact inv_mul_cancel_left₀ (hα i) (y i)
  right_inv z := by
    ext i
    exact mul_inv_cancel_left₀ (hα i) (z i)
  map_add' y₁ y₂ := by
    ext i
    simp only [PiLp.add_apply]
    ring
  map_smul' r y := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Jacobian invertibility on the interior (the paper (ii), `𝒞 = ∅`)**: for
strictly increasing `lam`, the Fréchet derivative `fderiv ℝ (tildeF lam) p` is invertible at every
interior point `p ∈ interior (stdOrthant n)`. -/
theorem isInvertible_fderiv_tildeF {n : ℕ} {lam : Fin n → ℝ} (hlam : StrictMono lam)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ interior (stdOrthant n)) :
    (fderiv ℝ (tildeF lam) p).IsInvertible := by
  let D := Matrix.diagonal lam
  let T := rankOnePerturb D p
  have hT : T.IsHermitian := isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) p
  have hsimple : StrictMono hT.eigenvaluesInc :=
    strictMono_eigenvaluesInc_of_mem_interior hlam hp
  choose w hw_norm hw_eig using exists_unit_eigenvector_eigenvaluesInc hT
  have hw_eig' : ∀ i : Fin n, T *ᵥ (w i).ofLp = tildeF lam p i • (w i).ofLp := hw_eig
  have hp_pos : ∀ i : Fin n, 0 < p i := by
    have hp' := hp
    rw [interior_stdOrthant] at hp'
    exact hp'
  have hinner_ne : ∀ i : Fin n, ⟪w i, p⟫_ℝ ≠ 0 := by
    intro i hi0
    have hw_ne : w i ≠ 0 := by
      intro hw0
      have hn := hw_norm i
      rw [hw0, norm_zero] at hn
      exact zero_ne_one hn
    have hdot : p.ofLp ⬝ᵥ (w i).ofLp = 0 := by
      have hpw : ⟪p, w i⟫_ℝ = 0 := by rw [real_inner_comm]; exact hi0
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
        hpw
    have hDeig : D *ᵥ (w i).ofLp = tildeF lam p i • (w i).ofLp := by
      have hTeig := hw_eig' i
      rw [mulVec_rankOnePerturb_real, hdot, zero_smul, add_zero] at hTeig
      exact hTeig
    obtain ⟨j, hj⟩ := exists_eigenvaluesInc_eq_of_eigenvector (Matrix.isHermitian_diagonal lam)
      hw_ne hDeig
    have hlamj : (Matrix.isHermitian_diagonal lam).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm j) = lam j := by
      rw [(Matrix.isHermitian_diagonal lam).eigenvaluesInc_diagonal hlam.monotone]
      rfl
    rw [hlamj] at hj
    have hpj0 : p j = 0 := (tildeF_eq_lambda_iff hlam p j).mp ⟨i, hj.symm⟩
    exact (hp_pos j).ne' hpj0
  have hscale_ne : ∀ i : Fin n, 2 * ⟪w i, p⟫_ℝ ≠ 0 := fun i ↦
    mul_ne_zero two_ne_zero (hinner_ne i)
  let e₁ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (eigenvectorCoordEquivOfSimple hT hsimple hw_norm hw_eig).toContinuousLinearEquiv
  let e₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (diagScaleLin (fun i ↦ 2 * ⟪w i, p⟫_ℝ) hscale_ne).toContinuousLinearEquiv
  let eTotal : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := e₁.trans e₂
  refine ⟨eTotal, ContinuousLinearMap.ext fun dp ↦ ?_⟩
  ext i
  rw [fderiv_tildeF_apply hlam hp hw_norm hw_eig' dp i]
  change (2 * ⟪w i, p⟫_ℝ) * (e₁ dp).ofLp i = _
  dsimp only [e₁]
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, eigenvectorCoordEquivOfSimple_apply]

end SmoothnessAndJacobian

end RealRooted.LeiteTomei

end
