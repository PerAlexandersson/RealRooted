module

public import RealRooted.CauchyInterlacing

import RealRooted.CauchyInterlacing.Submatrix

/-!
# Spectral separation for Hermitian compressions

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2511_15868/PseudoSimilarity.lean` and
`PaperLib/Analysis/Matrix/Interlacing.lean`.
Paper: Julio Guillen-Garcia, Manuel F. Fernández and Roberto Gallardo-Cava,
*Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity Transformations*,
arXiv:2511.15868.

We use the existing decreasing `sortedEigenvalues` and `courant_fischer` API.
An injective linear map preserving Rayleigh quotients gives both separation bounds;
coordinate selection and arbitrary matrices with orthonormal columns are instances.
-/

public section

open Matrix Polynomial

namespace RealRooted

variable {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}

/-- The characteristic polynomial factors over the existing decreasing eigenvalue list. -/
theorem charpoly_eq_prod_sortedEigenvalues
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian) :
    A.charpoly = ∏ k : Fin N, (X - C (sortedEigenvalues A hA k : 𝕜)) := by
  rw [hA.splits_charpoly.eq_prod_roots_of_monic A.charpoly_monic,
    sortedEigenvalues_charpoly_roots A hA, Multiset.map_map]
  rfl

/-- The upper spectral separation bound for a Rayleigh-preserving linear embedding. -/
theorem sortedEigenvalues_le_of_rayleigh_embedding
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (B : Matrix (Fin d) (Fin d) 𝕜) (hB : B.IsHermitian)
    (E : (Fin d → 𝕜) →ₗ[𝕜] (Fin N → 𝕜)) (hE : Function.Injective E)
    (hR : ∀ x, rayleigh B x = rayleigh A (E x)) (hdN : d ≤ N) (k : Fin d) :
    sortedEigenvalues B hB k ≤ sortedEigenvalues A hA (Fin.castLE hdN k) := by
  obtain ⟨W, hWcard, hW⟩ := (courant_fischer 𝕜 B hB k).1
  have hcard : Module.finrank 𝕜 (W.map E) = (k : ℕ) + 1 := by
    rw [← hWcard]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective E hE W).symm
  obtain ⟨z, hz, hz0, hzR⟩ :=
    (courant_fischer 𝕜 A hA (Fin.castLE hdN k)).2 (W.map E) hcard
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
  refine (hW x hx ?_).trans ?_
  · exact fun hx0 => hz0 (hx0 ▸ map_zero E)
  · simpa only [hR] using hzR

/-- The lower spectral separation bound for a Rayleigh-preserving linear embedding. -/
theorem le_sortedEigenvalues_of_rayleigh_embedding
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (B : Matrix (Fin d) (Fin d) 𝕜) (hB : B.IsHermitian)
    (E : (Fin d → 𝕜) →ₗ[𝕜] (Fin N → 𝕜)) (hE : Function.Injective E)
    (hR : ∀ x, rayleigh B x = rayleigh A (E x)) (hdN : d ≤ N) (k : Fin d) :
    sortedEigenvalues A hA ⟨N - d + k, by have := k.isLt; lia⟩ ≤
      sortedEigenvalues B hB k := by
  have hdim : Module.finrank 𝕜 (LinearMap.range E) = d := by
    rw [LinearMap.finrank_range_of_inj hE]
    simp only [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨W, hWdim, hW⟩ :=
    (courant_fischer 𝕜 A hA ⟨N - d + k, by have := k.isLt; lia⟩).1
  have hbound : (k : ℕ) + 1 ≤ Module.finrank 𝕜 (W ⊓ LinearMap.range E : Submodule 𝕜 _) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range E)
    have hle : Module.finrank 𝕜 (W ⊔ LinearMap.range E : Submodule 𝕜 _) ≤ N := by
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        Submodule.finrank_le (W ⊔ LinearMap.range E)
    rw [hWdim, hdim] at hadd
    lia
  obtain ⟨T, hTle, hTdim⟩ :=
    exists_submodule_le_finrank_eq (W ⊓ LinearMap.range E) (k + 1) hbound
  have hmap : (T.comap E).map E = T :=
    Submodule.map_comap_eq_self <| le_trans hTle inf_le_right
  have hcomap : Module.finrank 𝕜 (T.comap E) = (k : ℕ) + 1 := by
    calc
      Module.finrank 𝕜 (T.comap E) = Module.finrank 𝕜 ((T.comap E).map E) :=
        LinearEquiv.finrank_eq (Submodule.equivMapOfInjective E hE (T.comap E))
      _ = (k : ℕ) + 1 := by rw [hmap, hTdim]
  obtain ⟨x, hx, hx0, hxR⟩ := (courant_fischer 𝕜 B hB k).2 (T.comap E) hcomap
  refine (hW (E x) (hTle hx).1 ?_).trans ?_
  · exact fun hz => hx0 (hE (hz.trans (map_zero E).symm))
  · simpa only [hR] using hxR

/-- Coordinate selection is a special case of the general compression bound.
The conclusion is exactly `sortedEigenvalues_submatrix_le`. -/
theorem sortedEigenvalues_submatrix_le_of_rayleigh_embedding
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (f : Fin d → Fin N) (hf : Function.Injective f) (k : Fin d) :
    sortedEigenvalues (A.submatrix f f) (hA.submatrix f) k ≤
      sortedEigenvalues A hA
        (Fin.castLE (by simpa using Fintype.card_le_of_injective f hf) k) :=
  sortedEigenvalues_le_of_rayleigh_embedding A hA _ (hA.submatrix f)
    (embedSubmatrixₗ f hf) (embedSubmatrixₗ_injective f hf)
    (rayleigh_submatrix_embedSubmatrix A f hf) _ k

/-- Orthonormal columns preserve the Rayleigh quotient under compression. -/
theorem rayleigh_compression (A : Matrix (Fin N) (Fin N) 𝕜)
    (Q : Matrix (Fin N) (Fin d) 𝕜) (hQ : Qᴴ * Q = 1) (x : Fin d → 𝕜) :
    rayleigh (Qᴴ * A * Q) x = rayleigh A (Q *ᵥ x) := by
  have hstar : star (Q *ᵥ x) = star x ᵥ* Qᴴ := star_mulVec Q x
  have hnorm : star (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = star x ⬝ᵥ x := by
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]
  rw [rayleigh, rayleigh, hnorm, hstar]
  congr 2
  simp only [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul,
    Matrix.mul_assoc]

/-- Both separation inequalities for an arbitrary Hermitian compression, in the
library's decreasing eigenvalue order. -/
theorem sortedEigenvalues_compression_bounds
    (A : Matrix (Fin N) (Fin N) 𝕜) (hA : A.IsHermitian)
    (Q : Matrix (Fin N) (Fin d) 𝕜) (hQ : Qᴴ * Q = 1) (hdN : d ≤ N) (k : Fin d) :
    sortedEigenvalues A hA ⟨N - d + k, by have := k.isLt; lia⟩ ≤
      sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ∧
    sortedEigenvalues (Qᴴ * A * Q) (isHermitian_conjTranspose_mul_mul Q hA) k ≤
      sortedEigenvalues A hA (Fin.castLE hdN k) := by
  have hinj : Function.Injective Q.mulVecLin := by
    intro x y hxy
    have := congrArg (fun z => Qᴴ *ᵥ z) hxy
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using this
  exact ⟨le_sortedEigenvalues_of_rayleigh_embedding A hA _
      (isHermitian_conjTranspose_mul_mul Q hA) Q.mulVecLin hinj
      (rayleigh_compression A Q hQ) hdN k,
    sortedEigenvalues_le_of_rayleigh_embedding A hA _
      (isHermitian_conjTranspose_mul_mul Q hA) Q.mulVecLin hinj
      (rayleigh_compression A Q hQ) hdN k⟩

end RealRooted
