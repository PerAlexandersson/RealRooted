module

public import RealRooted.CauchyInterlacing
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
import RealRooted.CauchyInterlacing.Compression
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Pseudo-similarity and the Hermitian compression spectrum

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2511_15868/PseudoSimilarity.lean` and
`PaperLib/LinearAlgebra/Matrix/GeneralizedInverse.lean`.
The paper is Julio Guillen-Garcia, Manuel F. Fernández and Roberto Gallardo-Cava,
"Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity
Transformations", arXiv:2511.15868.

We reuse Tau Ceti's canonical Moore–Penrose inverse on Euclidean linear maps,
and RealRooted's decreasing eigenvalue enumeration. An orthonormal basis of the
range replaces the source's two-sided QR decomposition. The characteristic
polynomial has a factor `X ^ (K - H.rank)` from the kernel of `H`; the Hermitian
compression can have additional zero eigenvalues, even when the input is
invertible and indefinite. No invertibility or definiteness assumption is needed.
-/

@[expose] public section

open Matrix Polynomial

namespace RealRooted

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-- Pseudo-similarity `H† A H`, using the canonical Moore–Penrose inverse of the
Euclidean linear map associated with `H`. The resulting matrix need not be Hermitian. -/
noncomputable def pseudoSimilar (H : Matrix (Fin N) (Fin K) 𝕜)
    (A : Matrix (Fin N) (Fin N) 𝕜) : Matrix (Fin K) (Fin K) 𝕜 :=
  toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse * A * H

/-- Every matrix range has a rank-sized orthonormal coordinate matrix. -/
private theorem exists_orthonormal_range (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ Q : Matrix (Fin N) (Fin H.rank) 𝕜, Qᴴ * Q = 1 ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin := by
  let U := LinearMap.range H.toEuclideanLin
  have hrank : H.rank = Module.finrank 𝕜 U :=
    H.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin N) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin K) 𝕜).toBasis
  let b := (stdOrthonormalBasis 𝕜 U).reindex (finCongr hrank.symm)
  let E := U.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let Q : Matrix (Fin N) (Fin H.rank) 𝕜 := toEuclideanLin.symm E.toLinearMap
  have hQE : Q.toEuclideanLin = E.toLinearMap := toEuclideanLin.apply_symm_apply _
  refine ⟨Q, ?_, ?_⟩
  · apply toEuclideanLin.injective
    rw [toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint, toLpLin_one, hQE]
    exact E.adjoint_comp_self'
  · rw [hQE]
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact (b.repr.symm y).property
    · intro hx
      exact ⟨b.repr ⟨x, hx⟩, congrArg Subtype.val (b.repr.symm_apply_apply ⟨x, hx⟩)⟩

/-- The two projection identities needed from the Moore–Penrose inverse. -/
private theorem moorePenroseMatrix_projection (H : Matrix (Fin N) (Fin K) 𝕜) :
    let G : Matrix (Fin K) (Fin N) 𝕜 :=
      toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse
    H * G * H = H ∧ (H * G).IsHermitian := by
  intro G
  have hG : G.toEuclideanLin = H.toEuclideanLin.moorePenroseInverse :=
    toEuclideanLin.apply_symm_apply _
  have h := H.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse
  constructor
  · apply toEuclideanLin.injective
    simpa only [toLpLin_mul_same, hG, LinearMap.comp_assoc] using h.comp_comp_self
  · apply isSymmetric_toEuclideanLin_iff.mp
    simpa only [toLpLin_mul_same, hG] using h.isSymmetric_comp

/-- A rank-sized orthonormal range matrix identifies the characteristic polynomial
of pseudo-similarity with the Hermitian compression, up to structural zeros. -/
private theorem charpoly_pseudoSimilar_of_range
    (A : Matrix (Fin N) (Fin N) 𝕜) (H : Matrix (Fin N) (Fin K) 𝕜)
    (Q : Matrix (Fin N) (Fin H.rank) 𝕜) (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin) :
    (pseudoSimilar H A).charpoly = X ^ (K - H.rank) * (Qᴴ * A * Q).charpoly := by
  let G : Matrix (Fin K) (Fin N) 𝕜 :=
    toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse
  obtain ⟨hHGH, hHG⟩ := moorePenroseMatrix_projection H
  have hQQH : Q * Qᴴ * H = H := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp
      (hrange.symm ▸ LinearMap.mem_range_self H.toEuclideanLin x)
    simp only [toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hy]
    change (Q.toEuclideanLin ∘ₗ Qᴴ.toEuclideanLin ∘ₗ Q.toEuclideanLin) y = _
    have hleft : Qᴴ.toEuclideanLin ∘ₗ Q.toEuclideanLin = LinearMap.id := by
      rw [← toLpLin_mul_same, hQ, toLpLin_one]
    rw [hleft, LinearMap.comp_id]
  have hHGQ : H * G * Q = Q := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp
      (hrange ▸ LinearMap.mem_range_self Q.toEuclideanLin x)
    simp only [toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hy]
    have heq := congrArg (fun M => M.toEuclideanLin y) hHGH
    simpa only [toLpLin_mul_same, LinearMap.comp_apply] using heq
  have hQHG : Qᴴ * (H * G) = Qᴴ := by
    have h := congrArg conjTranspose hHGQ
    rwa [conjTranspose_mul, hHG.eq] at h
  have hfactor : pseudoSimilar H A = (G * A * Q) * (Qᴴ * H) := by
    change G * A * H = _
    conv_lhs => rw [← hQQH]
    simp only [Matrix.mul_assoc]
  rw [hfactor, charpoly_mul_comm_of_le _ _ (by simpa using H.rank_le_card_width)]
  have hcore : Qᴴ * H * G * A * Q = Qᴴ * A * Q := by
    rw [Matrix.mul_assoc Qᴴ H G, hQHG]
  simp only [Fintype.card_fin, ← Matrix.mul_assoc, hcore]

/-- The characteristic polynomial of any pseudo-similarity has a structural
zero factor and a rank-sized compression factor. Hermiticity is not required. -/
theorem exists_charpoly_pseudoSimilar_eq_pow_mul
    (A : Matrix (Fin N) (Fin N) 𝕜) (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ Q : Matrix (Fin N) (Fin H.rank) 𝕜, Qᴴ * Q = 1 ∧
      (pseudoSimilar H A).charpoly = X ^ (K - H.rank) * (Qᴴ * A * Q).charpoly := by
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range H
  exact ⟨Q, hQ, charpoly_pseudoSimilar_of_range A H Q hQ hrange⟩

/-- **Pseudo-similarity interlacing.** The rank-sized Hermitian compression has
interlacing eigenvalues, and its characteristic polynomial accounts for all
nonstructural eigenvalues of `H† A H`, with multiplicity. -/
theorem pseudoSimilar_sortedEigenvalues_interlace
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ Q : Matrix (Fin N) (Fin H.rank) 𝕜, Qᴴ * Q = 1 ∧
      ∃ hdN : H.rank ≤ N,
      (pseudoSimilar H A).charpoly = X ^ (K - H.rank) *
        ∏ k, (X - C (sortedEigenvalues (Qᴴ * A * Q)
          (isHermitian_conjTranspose_mul_mul Q hA) k : 𝕜)) ∧
      ∀ k : Fin H.rank,
        sortedEigenvalues A hA ⟨k.1 + (N - H.rank), by lia⟩ ≤
            sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ∧
          sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ≤
            sortedEigenvalues A hA (Fin.castLE hdN k) := by
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormal_range H
  have hdN : H.rank ≤ N := by simpa using H.rank_le_card_height
  refine ⟨Q, hQ, hdN, ?_, sortedEigenvalues_compression_interlace A hA Q hQ hdN⟩
  rw [charpoly_pseudoSimilar_of_range A H Q hQ hrange,
    charpoly_eq_prod_sortedEigenvalues _ (isHermitian_conjTranspose_mul_mul Q hA)]

end RealRooted
