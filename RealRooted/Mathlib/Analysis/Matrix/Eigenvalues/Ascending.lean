/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Ascending Hermitian eigenvalues

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Sources: `PaperLib/Analysis/Matrix/Interlacing.lean` and
`PaperLib/Analysis/Matrix/HermitianSpectralCount.lean`.
Used for Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
The ascending enumeration is the reversal of Mathlib's existing sorted eigenvalues.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
  [Fintype n] [DecidableEq n]

/-- Nondecreasing enumeration of the eigenvalues of a Hermitian matrix, repeated by multiplicity,
obtained by reversing `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def IsHermitian.eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Fin (Fintype.card n) → ℝ := fun i ↦ hA.eigenvalues₀ i.rev

theorem IsHermitian.eigenvaluesInc_def {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i = hA.eigenvalues₀ i.rev := rfl

@[simp, grind =]
theorem IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀ {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i.rev = hA.eigenvalues₀ i := by
  simp only [eigenvaluesInc_def, Fin.rev_rev]

/-- The ascending eigenvalue enumeration of a Hermitian matrix is monotone (nondecreasing). -/
theorem IsHermitian.eigenvaluesInc_mono {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Monotone hA.eigenvaluesInc := fun _ _ hij ↦ hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Ascending eigenvalues depend only on the matrix, not on the proof of Hermiticity. -/
theorem IsHermitian.eigenvaluesInc_congr {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvaluesInc = hB.eigenvaluesInc := by
  subst h; rfl

/-- For a real diagonal matrix indexed by `Fin k` with monotone diagonal entries `d`, the
ascending eigenvalue enumeration recovers `d`. -/
theorem IsHermitian.eigenvaluesInc_diagonal {k : ℕ} {d : Fin k → ℝ} (hd : Monotone d)
    (hD : (diagonal fun i : Fin k ↦ (d i : 𝕜)).IsHermitian) (i : Fin (Fintype.card (Fin k))) :
    hD.eigenvaluesInc i = d (Fin.cast (Fintype.card_fin k) i) := by
  set D : Matrix (Fin k) (Fin k) 𝕜 := diagonal fun r ↦ (d r : 𝕜)
  set w := (EuclideanSpace.basisFun (Fin k) 𝕜).reindex
    ((finCongr (Fintype.card_fin k)).symm.trans Fin.revPerm)
  set μ : Fin (Fintype.card (Fin k)) → ℝ := fun r ↦ d (Fin.cast (Fintype.card_fin k) r.rev)
  have hw : ∀ r, D.toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (Fin.cast (Fintype.card_fin k) r.rev) (1 : 𝕜) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]; ext a
    simp only [toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul,
      D, diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    split_ifs <;> simp
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hD) finrank_euclideanSpace w
    (fun _ _ hrs ↦ hd (by simpa only [Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hrs)) hw
  simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using congrFun heq i.rev


/-- Casting a real symmetric matrix to an `RCLike` scalar field `𝕜` via `algebraMap ℝ 𝕜` yields a
Hermitian matrix. -/
theorem IsHermitian.map_algebraMap_real {𝕜 n : Type*} [RCLike 𝕜] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : (A.map (algebraMap ℝ 𝕜)).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, map_apply, RCLike.algebraMap_eq_ofReal, RCLike.star_def,
    RCLike.conj_ofReal]
  exact congrArg RCLike.ofReal (congrFun (congrFun hA.eq i) j)


private lemma multiset_map_eigenvalues_eq_of_charpoly {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {d : m → ℝ} (hchar : A.charpoly = ∏ j : m, (Polynomial.X - Polynomial.C (d j : 𝕜))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hroots : A.charpoly.roots = Multiset.map (RCLike.ofReal ∘ d) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmap := congrArg (Multiset.map (RCLike.re (K := 𝕜)))
    (hA.roots_charpoly_eq_eigenvalues.symm.trans hroots)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using hmap


/-- Casting a real symmetric matrix to an `RCLike` field `𝕜` preserves its sorted decreasing
eigenvalue list `eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues₀ = hA.eigenvalues₀ := by
  have hchar : (A.map (algebraMap ℝ 𝕜)).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i : 𝕜)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [RCLike.algebraMap_eq_ofReal]
  have hmult := multiset_map_eigenvalues_eq_of_charpoly (hA.map_algebraMap_real (𝕜 := 𝕜)) hchar
  have hsort : List.ofFn (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues₀ =
      List.ofFn hA.eigenvalues₀ := by
    rw [← (hA.map_algebraMap_real (𝕜 := 𝕜)).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      (hA.map_algebraMap_real (𝕜 := 𝕜)).roots_charpoly_eq_eigenvalues,
      hA.roots_charpoly_eq_eigenvalues]
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, hmult]
  exact List.ofFn_injective hsort

/-- Casting a real symmetric matrix to an `RCLike` field `𝕜` preserves its matrix-indexed
eigenvalue function `eigenvalues`. -/
theorem IsHermitian.eigenvalues_map_algebraMap_real {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvalues = hA.eigenvalues := by
  ext i
  exact congrFun (hA.eigenvalues₀_map_algebraMap_real (𝕜 := 𝕜)) _


/-- Unitary congruence preserves the ascending spectrum. -/
theorem IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary {A U : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hU : Uᴴ * U = 1) (i : Fin (Fintype.card n)) :
    (isHermitian_conjTranspose_mul_mul U hA).eigenvaluesInc i = hA.eigenvaluesInc i := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hc : (Uᴴ * A * U).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have he : (isHermitian_conjTranspose_mul_mul U hA).eigenvalues₀ = hA.eigenvalues₀ := by
    apply List.ofFn_injective
    rw [← (isHermitian_conjTranspose_mul_mul U hA).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀, hc]
  exact congrFun he i.rev

end Matrix
