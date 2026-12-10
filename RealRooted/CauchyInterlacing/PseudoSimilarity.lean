module

public import RealRooted.CauchyInterlacing
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import RealRooted.CauchyInterlacing.Compression

/-!
# Pseudo-similarity and the spectrum of a Hermitian compression

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2511_15868/PseudoSimilarity.lean`.
Paper: Julio Guillen-Garcia, Manuel F. Fernández and Roberto Gallardo-Cava,
*Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity Transformations*,
arXiv:2511.15868.

We use Tau Ceti's canonical Moore–Penrose inverse of the Euclidean linear map.
An orthonormal basis of the column space gives the Hermitian core. Rectangular
characteristic-polynomial commutation supplies the structural zero factor without
requiring a QR decomposition or a second eigenvalue enumeration.

The `K - H.rank` structural zeros need not be all the zeros: an indefinite
invertible input can have a singular Hermitian compression. Thus the separation
bounds concern the entire core, including its possible zero eigenvalues.
-/

@[expose] public section

open Matrix Polynomial
open scoped InnerProductSpace

namespace RealRooted

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-- Pseudo-similarity `H† A H`, using the canonical Euclidean Moore–Penrose inverse. -/
noncomputable def pseudoSimilar (H : Matrix (Fin N) (Fin K) 𝕜)
    (A : Matrix (Fin N) (Fin N) 𝕜) : Matrix (Fin K) (Fin K) 𝕜 :=
  toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse * A * H

/-- Pseudo-similarity by orthonormal columns is the usual Hermitian compression. -/
theorem pseudoSimilar_eq_compression
    (A : Matrix (Fin N) (Fin N) 𝕜) (Q : Matrix (Fin N) (Fin K) 𝕜)
    (hQ : Qᴴ * Q = 1) : pseudoSimilar Q A = Qᴴ * A * Q := by
  have h₁ : Q * Qᴴ * Q = Q := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  have h₂ : Qᴴ * Q * Qᴴ = Qᴴ := by rw [hQ, Matrix.one_mul]
  have h₃ : (Qᴴ * Q).IsHermitian := by rw [hQ]; exact isHermitian_one
  have hMP := isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂
    (isHermitian_mul_conjTranspose_self Q) h₃
  have hinv := (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hMP
  rw [pseudoSimilar, ← hinv, LinearEquiv.symm_apply_apply]

/-- The canonical inverse used by pseudo-similarity satisfies the first Penrose
identity and has a Hermitian product with the original map. -/
theorem pseudoSimilar_penrose (H : Matrix (Fin N) (Fin K) 𝕜) :
    let G := toEuclideanLin.symm H.toEuclideanLin.moorePenroseInverse
    H * G * H = H ∧ (H * G).IsHermitian := by
  intro G
  have hG : G.toEuclideanLin = H.toEuclideanLin.moorePenroseInverse :=
    toEuclideanLin.apply_symm_apply _
  constructor
  · apply toEuclideanLin.injective
    simpa only [toLpLin_mul_same, hG, LinearMap.comp_assoc] using
      H.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self
  · apply isSymmetric_toEuclideanLin_iff.mp
    simpa only [toLpLin_mul_same, hG] using
      H.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp

/-- Every column space has a matrix of orthonormal basis columns indexed by its rank. -/
theorem exists_orthonormalColumns_range (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ Q : Matrix (Fin N) (Fin H.rank) 𝕜,
      Qᴴ * Q = 1 ∧ LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin := by
  let V := LinearMap.range H.toEuclideanLin
  have hrank : Module.finrank 𝕜 V = H.rank :=
    (H.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin N) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin K) 𝕜).toBasis).symm
  let b := (stdOrthonormalBasis 𝕜 V).reindex (finCongr hrank)
  let U : EuclideanSpace 𝕜 (Fin H.rank) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let Q : Matrix (Fin N) (Fin H.rank) 𝕜 := toEuclideanLin.symm U.toLinearMap
  have hQlin : Q.toEuclideanLin = U.toLinearMap := toEuclideanLin.apply_symm_apply _
  refine ⟨Q, ?_, ?_⟩
  · apply toEuclideanLin.injective
    rw [toLpLin_mul_same, toEuclideanLin_conjTranspose_eq_adjoint, hQlin, toLpLin_one]
    apply LinearMap.ext
    intro x
    apply ext_inner_left 𝕜
    intro y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.adjoint_inner_right,
      LinearIsometry.coe_toLinearMap] using
      U.inner_map_map y x
  · rw [hQlin]
    change LinearMap.range (V.subtype ∘ₗ b.repr.symm.toLinearEquiv.toLinearMap) = V
    rw [LinearMap.range_comp_of_range_eq_top _ b.repr.symm.toLinearEquiv.range,
      Submodule.range_subtype]

/-- A column-space orthonormal basis acts as the identity on the original columns. -/
theorem mul_conjTranspose_mul_of_range_eq
    (H : Matrix (Fin N) (Fin K) 𝕜) {d : ℕ} (Q : Matrix (Fin N) (Fin d) 𝕜)
    (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin) :
    Q * Qᴴ * H = H := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := (hrange ▸ LinearMap.mem_range_self H.toEuclideanLin x)
  simp only [toLpLin_mul_same, LinearMap.comp_apply]
  rw [← hy]
  have heq : Q * Qᴴ * Q = Q := by rw [Matrix.mul_assoc, hQ, Matrix.mul_one]
  simpa only [toLpLin_mul_same, LinearMap.comp_apply] using
    congrArg (fun M => M.toEuclideanLin y) heq

/-- The generalized inverse projection fixes every column of a column-space basis. -/
theorem mul_mul_of_range_eq
    (H : Matrix (Fin N) (Fin K) 𝕜) (G : Matrix (Fin K) (Fin N) 𝕜)
    (hH : H * G * H = H) {d : ℕ} (Q : Matrix (Fin N) (Fin d) 𝕜)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin) :
    H * G * Q = Q := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  have hx : Q.toEuclideanLin x ∈ LinearMap.range H.toEuclideanLin := by
    rw [← hrange]
    exact LinearMap.mem_range_self _ x
  obtain ⟨y, hy⟩ := hx
  simp only [toLpLin_mul_same, LinearMap.comp_apply]
  rw [← hy]
  simpa only [toLpLin_mul_same, LinearMap.comp_apply] using
    congrArg (fun M => M.toEuclideanLin y) hH

/-- Characteristic-polynomial reduction using only a generalized inverse whose
left projection is Hermitian. Extra core zeros are retained in the second factor. -/
theorem charpoly_pseudoSimilar_of_range_eq
    (A : Matrix (Fin N) (Fin N) 𝕜) (H : Matrix (Fin N) (Fin K) 𝕜)
    (G : Matrix (Fin K) (Fin N) 𝕜) (hH : H * G * H = H)
    (hHG : (H * G).IsHermitian) {d : ℕ} (Q : Matrix (Fin N) (Fin d) 𝕜)
    (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range H.toEuclideanLin)
    (hdK : d ≤ K) :
    (G * A * H).charpoly = X ^ (K - d) * (Qᴴ * A * Q).charpoly := by
  have hproj := mul_conjTranspose_mul_of_range_eq H Q hQ hrange
  have hfix := mul_mul_of_range_eq H G hH Q hrange
  have hfix' : Qᴴ * (H * G) = Qᴴ := by
    have := congrArg conjTranspose hfix
    simpa only [conjTranspose_mul, hHG.eq] using this
  have hleft : (G * A * Q) * (Qᴴ * H) = G * A * H := by
    calc
      (G * A * Q) * (Qᴴ * H) = G * A * (Q * Qᴴ * H) := by
        simp only [Matrix.mul_assoc]
      _ = G * A * H := by rw [hproj]
  have hright : (Qᴴ * H) * (G * A * Q) = Qᴴ * A * Q := by
    calc
      (Qᴴ * H) * (G * A * Q) = (Qᴴ * (H * G)) * A * Q := by
        simp only [Matrix.mul_assoc]
      _ = Qᴴ * A * Q := by rw [hfix']
  simpa only [hleft, hright, Fintype.card_fin] using
    charpoly_mul_comm_of_le (G * A * Q) (Qᴴ * H) (by simpa using hdK)

/-- Pseudo-similarity has the characteristic polynomial of a Hermitian compression,
with `K - H.rank` additional structural zero factors, and the core spectrum
satisfies both Cauchy separation bounds in decreasing order. -/
theorem pseudoSimilar_eigenvalues_interlace
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ (Q : Matrix (Fin N) (Fin H.rank) 𝕜) (hdN : H.rank ≤ N),
      Qᴴ * Q = 1 ∧
      (pseudoSimilar H A).charpoly = X ^ (K - H.rank) * (Qᴴ * A * Q).charpoly ∧
      ∀ k : Fin H.rank,
        sortedEigenvalues A hA ⟨N - H.rank + k, by have := k.isLt; lia⟩ ≤
          sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ∧
        sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ≤
          sortedEigenvalues A hA (Fin.castLE hdN k) := by
  obtain ⟨Q, hQ, hrange⟩ := exists_orthonormalColumns_range H
  have hdN : H.rank ≤ N := by simpa only [Fintype.card_fin] using H.rank_le_card_height
  have hdK : H.rank ≤ K := by simpa only [Fintype.card_fin] using H.rank_le_card_width
  obtain ⟨hH, hHG⟩ := pseudoSimilar_penrose H
  refine ⟨Q, hdN, hQ, ?_, sortedEigenvalues_compression_bounds A hA Q hQ hdN⟩
  exact charpoly_pseudoSimilar_of_range_eq A H _ hH hHG Q hQ hrange hdK

/-- The complete characteristic polynomial, with the structural zeros separated
from the ordered eigenvalues of the Hermitian core. -/
theorem pseudoSimilar_charpoly_eq_prod
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (H : Matrix (Fin N) (Fin K) 𝕜) :
    ∃ Q : Matrix (Fin N) (Fin H.rank) 𝕜,
      Qᴴ * Q = 1 ∧
      (pseudoSimilar H A).charpoly = X ^ (K - H.rank) *
        ∏ k : Fin H.rank, (X - C (sortedEigenvalues (Qᴴ * A * Q)
          (isHermitian_conjTranspose_mul_mul Q hA) k : 𝕜)) := by
  obtain ⟨Q, _, hQ, hchar, _⟩ := pseudoSimilar_eigenvalues_interlace A hA H
  exact ⟨Q, hQ, hchar.trans (congrArg (X ^ (K - H.rank) * ·)
    (charpoly_eq_prod_sortedEigenvalues _ (isHermitian_conjTranspose_mul_mul Q hA)))⟩

end RealRooted
