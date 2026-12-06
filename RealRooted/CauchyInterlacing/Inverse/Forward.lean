module

public import RealRooted.CauchyInterlacing
public import RealRooted.Mathlib.Analysis.Matrix.Eigenvalues.Ascending
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.RankOne

/-!
# Inverse spectral interlacing: Forward

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/ForwardInterlacing.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace RealRooted

/-- The ascending and decreasing spectral enumerations agree after reversal. -/
theorem eigenvaluesInc_eq_sortedEigenvalues_rev {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
      sortedEigenvalues A hA i.rev := by
  unfold Matrix.IsHermitian.eigenvaluesInc sortedEigenvalues
  congr 1
  apply Fin.ext
  simp

end RealRooted

namespace RealRooted.LeiteTomei

section ForwardInterlacing

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Diagonal real model `tildeF lam p` lies in `polytopeF lam` whenever `lam` is monotone. -/
theorem tildeF_mem_polytopeF_of_mono {lam : Fin n → ℝ} (hlam : Monotone lam)
    (p : EuclideanSpace ℝ (Fin n)) : tildeF lam p ∈ polytopeF lam := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  have hT := isHermitian_rankOnePerturb hD p
  have hd (i : Fin n) :
      hD.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) = lam i := by
    rw [hD.eigenvaluesInc_diagonal hlam]
    rfl
  intro i
  constructor
  · rw [← hd i]
    simpa only [tildeF_def, mapF_apply, eigenvaluesInc_eq_sortedEigenvalues_rev,
      rankOnePerturb_def, D] using
      RealRooted.sortedEigenvalues_le_add_vecMulVec hD p.ofLp hT i.rev
  · intro hi
    obtain _ | m := n
    · exact Fin.elim0 i
    let j : Fin m := ⟨m - 1 - i.val, by lia⟩
    have h := RealRooted.sortedEigenvalues_add_vecMulVec_succ_le hD p.ofLp hT j
    rw [← hd ⟨i.val + 1, hi⟩]
    simp only [tildeF_def, mapF_apply, eigenvaluesInc_eq_sortedEigenvalues_rev]
    convert h using 2 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_rev,
      Fin.val_succ, Fin.val_castSucc, j] <;> lia

/-- **Cauchy interlacing theorem (forward direction)**: for any Hermitian matrix `S` with ascending
eigenvalues `λ_0 ≤ ... ≤ λ_{n-1}`, any `v`, and any `c : ℝ`, the eigenvalues `μ_0 ≤ ... ≤ μ_n` of
the bordered matrix `T(v, c)` interlace `λ` (`μ_i ≤ λ_i ≤ μ_{i+1}`). -/
theorem cauchy_interlacing_forward {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    mapG S hS (v, c) ∈
      polytopeG (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
  let T := borderedMatrix S v c
  have hT : T.IsHermitian := isHermitian_borderedMatrix hS v c
  have hsub : T.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = S := by
    simpa only [Fin.succAbove_last] using borderedMatrix_submatrix_castSucc S v c
  intro i
  have h := RealRooted.cauchy_interlacing 𝕜 T hT (Fin.last n) i.rev
  have h' : RealRooted.sortedEigenvalues T hT i.rev.succ ≤
      RealRooted.sortedEigenvalues S hS i.rev ∧
      RealRooted.sortedEigenvalues S hS i.rev ≤
        RealRooted.sortedEigenvalues T hT i.rev.castSucc := by
    simpa only [hsub] using h
  simpa only [mapG_apply, eigenvaluesInc_eq_sortedEigenvalues_rev,
    Fin.rev_castSucc, Fin.rev_succ] using h'

/-- Along an eigenbasis matrix `Q` with monotone eigenvalue tuple `lam`, the ascending eigenvalues
of `S` agree with `lam`. -/
theorem eigenvaluesInc_of_eigenbasis {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hlam : Monotone lam) (hSQ : IsEigenbasisMatrix S Q lam) (i : Fin n) :
    hSQ.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) = lam i := by
  have hS := hSQ.isHermitian
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hSQ.unitary)
  have hconj := hS.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQQ
    (Fin.cast (Fintype.card_fin n).symm i)
  rw [← hconj]
  have hdiag_eq : Matrix.diagonal (fun j ↦ (lam j : 𝕜)) =
      (Matrix.diagonal lam).map (algebraMap ℝ 𝕜) := by
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.map_apply, RCLike.algebraMap_eq_ofReal]
    split_ifs <;> simp
  have hcongr := congrFun (IsHermitian.eigenvaluesInc_congr
    (hSQ.conjTranspose_mul_mul.trans hdiag_eq)
    (Matrix.isHermitian_conjTranspose_mul_mul Q hS)
    ((Matrix.isHermitian_diagonal lam).map_algebraMap_real (𝕜 := 𝕜)))
    (Fin.cast (Fintype.card_fin n).symm i)
  have hcast :
      ((Matrix.isHermitian_diagonal lam).map_algebraMap_real (𝕜 := 𝕜)).eigenvaluesInc =
        (Matrix.isHermitian_diagonal lam).eigenvaluesInc := by
    ext j
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
      (Matrix.isHermitian_diagonal lam).eigenvalues₀_map_algebraMap_real]
  rw [hcongr, hcast, (Matrix.isHermitian_diagonal lam).eigenvaluesInc_diagonal hlam]
  rfl

end ForwardInterlacing

end RealRooted.LeiteTomei
