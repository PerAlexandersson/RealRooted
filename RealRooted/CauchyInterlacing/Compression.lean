module

public import RealRooted.CauchyInterlacing
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Interlacing under orthonormal compression

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2511_15868/Basic.lean`, from Julio Guillen-Garcia,
Manuel F. Fernández and Roberto Gallardo-Cava, "Generalizing the Eigenvalue
Interlacing Theorem to Pseudo-Similarity Transformations", arXiv:2511.15868.

We use RealRooted's decreasing `sortedEigenvalues` throughout. The proof uses
Tau Ceti's operator-level Courant–Fischer compression bounds.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace RealRooted

variable {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}

/-- Factor the characteristic polynomial using RealRooted's decreasing eigenvalues. -/
theorem charpoly_eq_prod_sortedEigenvalues
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian) :
    A.charpoly = ∏ k, (Polynomial.X - Polynomial.C (sortedEigenvalues A hA k : 𝕜)) := by
  rw [hA.splits_charpoly.eq_prod_roots_of_monic (charpoly_monic A),
    sortedEigenvalues_charpoly_roots A hA]
  simp only [Multiset.map_map, Function.comp_def, Finset.prod]

/-- The eigenvalues of an orthonormal compression lie between the corresponding
upper and lower eigenvalues of the original Hermitian matrix. -/
theorem sortedEigenvalues_compression_interlace
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (Q : Matrix (Fin N) (Fin d) 𝕜) (hQ : Qᴴ * Q = 1) (hdN : d ≤ N) (k : Fin d) :
    sortedEigenvalues A hA ⟨k.1 + (N - d), by lia⟩ ≤
        sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ∧
      sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ≤
        sortedEigenvalues A hA (Fin.castLE hdN k) := by
  let E : EuclideanSpace 𝕜 (Fin d) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin N) :=
    LinearMap.isometryOfInner Q.toEuclideanLin fun x y => by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      change inner 𝕜 x ((Qᴴ.toEuclideanLin ∘ₗ Q.toEuclideanLin) y) = inner 𝕜 x y
      rw [← toLpLin_mul_same, hQ, toLpLin_one, LinearMap.id_apply]
  have hform : ∀ x, inner 𝕜 ((Qᴴ * A * Q).toEuclideanLin x) x =
      inner 𝕜 (A.toEuclideanLin (E x)) (E x) := by
    intro x
    rw [toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rfl
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  have hS := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_mul Q hA)
  let j := finCongr (Fintype.card_fin d).symm k
  have hcard : Fintype.card (Fin d) ≤ Fintype.card (Fin N) := by simpa using hdN
  have hu : Fin.castLE hcard j =
      finCongr (Fintype.card_fin N).symm (Fin.castLE hdN k) := by
    ext
    rfl
  have hl : Fin.cast (Nat.add_sub_of_le hcard)
      (j.addNat (Fintype.card (Fin N) - Fintype.card (Fin d))) =
      finCongr (Fintype.card_fin N).symm ⟨k.1 + (N - d), by lia⟩ := by
    ext
    simp [j]
  constructor
  · simpa only [sortedEigenvalues, IsHermitian.eigenvalues₀, hl] using
      hT.eigenvalues_le_eigenvalues_of_isometry' hS finrank_euclideanSpace
        finrank_euclideanSpace E hform hcard j
  · simpa only [sortedEigenvalues, IsHermitian.eigenvalues₀, hu] using
      hT.eigenvalues_le_eigenvalues_of_isometry hS finrank_euclideanSpace
        finrank_euclideanSpace E hform hcard j

end RealRooted
