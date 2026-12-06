module

public import RealRooted.CauchyInterlacing.RankOne
import RealRooted.CauchyInterlacing.Inverse.Converse
import RealRooted.CauchyInterlacing.Inverse.Forward

/-!
# Converse spectral interlacing

Every spectrum satisfying the weak rank-one or principal-submatrix interlacing inequalities
is attained. We use `sortedEigenvalues`, in decreasing order, as in the forward theorems
`sortedEigenvalues_add_vecMulVec_succ_le` and `cauchy_interlacing`.
Repeated eigenvalues and empty matrices are allowed.

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/InverseInterlacingConverse.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285, Theorems 1.1 and 1.2.
The real corner entry in the bordered converse is unrestricted: the printed condition
`c > 0` is false, as witnessed by `LeiteTomei.not_exists_pos_corner_of_negative_trace`.
-/

public section

open Matrix

namespace RealRooted

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A prescribed weakly interlacing spectrum above a Hermitian matrix is realized by a
positive semidefinite update `v v*`. The inequalities use decreasing eigenvalue order. -/
theorem exists_vecMulVec_add_sortedEigenvalues_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {μ : Fin n → ℝ}
    (hlower : ∀ i, sortedEigenvalues A hA i ≤ μ i)
    (hupper : ∀ (i : Fin n) (hi : i.val + 1 < n),
      μ ⟨i.val + 1, hi⟩ ≤ sortedEigenvalues A hA i) :
    ∃ v : Fin n → 𝕜,
      sortedEigenvalues (A + vecMulVec v (star v))
        (hA.add (isHermitian_vecMulVec_star v)) = μ := by
  let ν : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ μ i.rev)
  have hν : ν ∈ LeiteTomei.polytopeF
      (fun i ↦ hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
    intro i
    constructor
    · simpa only [eigenvaluesInc_eq_sortedEigenvalues_rev] using hlower i.rev
    · intro hi
      let j : Fin n := (⟨i.val + 1, hi⟩ : Fin n).rev
      have hj : j.val + 1 < n := by simp [j]; lia
      simp only [eigenvaluesInc_eq_sortedEigenvalues_rev]
      change μ i.rev ≤ sortedEigenvalues A hA j
      have hidx : (⟨j.val + 1, hj⟩ : Fin n) = i.rev := by
        apply Fin.ext
        simp only [j, Fin.val_rev]
        lia
      simpa only [hidx] using hupper j hj
  obtain ⟨v, hv⟩ := LeiteTomei.exists_mapF_eq_of_mem_polytopeF hA hν
  refine ⟨v.ofLp, funext fun i ↦ ?_⟩
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i.rev) hv
  rw [LeiteTomei.mapF_apply, eigenvaluesInc_eq_sortedEigenvalues_rev, Fin.rev_rev] at h
  simpa only [LeiteTomei.rankOnePerturb_def, ν, WithLp.ofLp_toLp, Fin.rev_rev] using h

/-- A prescribed spectrum interlacing that of a Hermitian matrix is realized by a Hermitian
border with the original matrix as its leading principal submatrix. -/
theorem exists_hermitian_sortedEigenvalues_eq_of_interlace {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {μ : Fin (n + 1) → ℝ}
    (hμ : Interlace (sortedEigenvalues A hA) μ) :
    ∃ (B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (hB : B.IsHermitian),
      B.submatrix Fin.castSucc Fin.castSucc = A ∧ sortedEigenvalues B hB = μ := by
  let ν : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun i ↦ μ i.rev)
  have hν : ν ∈ LeiteTomei.polytopeG
      (fun i ↦ hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
    intro i
    simpa only [eigenvaluesInc_eq_sortedEigenvalues_rev, ν, WithLp.ofLp_toLp,
      Fin.rev_castSucc, Fin.rev_succ] using hμ i.rev
  obtain ⟨v, c, hv⟩ := LeiteTomei.exists_mapG_eq_of_mem_polytopeG hA hν
  refine ⟨LeiteTomei.borderedMatrix A v c, LeiteTomei.isHermitian_borderedMatrix hA v c,
    LeiteTomei.borderedMatrix_submatrix_castSucc A v c, funext fun i ↦ ?_⟩
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w i.rev) hv
  rw [LeiteTomei.mapG_apply, eigenvaluesInc_eq_sortedEigenvalues_rev, Fin.rev_rev] at h
  simpa only [ν, WithLp.ofLp_toLp, Fin.rev_rev] using h

end RealRooted
