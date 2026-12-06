module

public import RealRooted.Mathlib.Analysis.Matrix.Eigenvalues.Ascending
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Inverse spectral interlacing: Definitions

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/Defs.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Topology

namespace RealRooted.LeiteTomei

section MatrixHelpers

private lemma reindex_mul_same {α β R : Type*} [Fintype α]
    [Fintype β] [Semiring R] (e : α ≃ β) (A B : Matrix α α R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma trace_reindex_same {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (e : α ≃ β) (A : Matrix α α R) : (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma trace_fromBlocks {α β R : Type*} [Fintype α] [Fintype β] [AddCommMonoid R]
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

private lemma norm_sq_coe_eq_sum {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ((‖v‖ ^ 2 : ℝ) : 𝕜) = ∑ i : Fin n, v i * star (v i) := by
  have hn : ((‖v‖ ^ 2 : ℝ) : 𝕜) = ⟪v, v⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hn, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', RCLike.star_def, mul_comm]

end MatrixHelpers

section MatrixConstructions

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Rank-one Hermitian perturbation `S + v ⊗ v`, acting as `u ↦ S u + ⟪v, u⟫_𝕜 • v`. -/
def rankOnePerturb (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  S + Matrix.vecMulVec v.ofLp (star v.ofLp)

theorem rankOnePerturb_def (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    rankOnePerturb S v = S + Matrix.vecMulVec v.ofLp (star v.ofLp) := rfl

/-- The rank-one perturbation `S + v ⊗ v` of a Hermitian matrix `S` is Hermitian. -/
theorem isHermitian_rankOnePerturb {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) : (rankOnePerturb S v).IsHermitian := by
  rw [rankOnePerturb_def, IsHermitian, conjTranspose_add, hS.eq]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Trace of `rankOnePerturb S v`. -/
@[simp, grind =]
theorem trace_rankOnePerturb (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) :
    (rankOnePerturb S v).trace = S.trace + ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [rankOnePerturb_def, Matrix.trace_add, norm_sq_coe_eq_sum]
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply]

/-- Unitary conjugation of `rankOnePerturb S v`. -/
theorem rankOnePerturb_conjTranspose_mul_mul {S Q : Matrix (Fin n) (Fin n) 𝕜}
    (v : EuclideanSpace 𝕜 (Fin n)) :
    Qᴴ * rankOnePerturb S v * Q =
      rankOnePerturb (Qᴴ * S * Q) (Qᴴ.toEuclideanLin v) := by
  rw [rankOnePerturb_def, rankOnePerturb_def, Matrix.mul_add, Matrix.add_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
    RCLike.star_def]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hss : (starRingEnd 𝕜) ((starRingEnd 𝕜) (Q a j)) = Q a j := star_star (Q a j)
  rw [hss]
  ring

/-- The `(n + 1) × (n + 1)` bordered Hermitian matrix `T(v, c)` with top-left block `S`,
right border column `v`, bottom border row `vᴴ`, and corner entry `c`. -/
def borderedMatrix (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n))
    (c : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks S (Matrix.of fun i _ ↦ v i) (Matrix.of fun _ j ↦ star (v j))
      (Matrix.of fun _ _ ↦ (c : 𝕜)))

theorem borderedMatrix_def (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n))
    (c : ℝ) :
    borderedMatrix S v c = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks S (Matrix.of fun i _ ↦ v i) (Matrix.of fun _ j ↦ star (v j))
        (Matrix.of fun _ _ ↦ (c : 𝕜))) := rfl

/-- The bordered matrix `T(v, c)` of a Hermitian matrix `S` and real `c` is Hermitian. -/
theorem isHermitian_borderedMatrix {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    (borderedMatrix S v c).IsHermitian := by
  rw [borderedMatrix_def, IsHermitian, Matrix.conjTranspose_reindex]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose, hS.eq]
  congr 1 <;> ext _ _ <;> simp

/-- Restricting `borderedMatrix S v c` to its top-left `n × n` principal submatrix recovers `S`. -/
@[simp, grind =]
theorem borderedMatrix_submatrix_castSucc (S : Matrix (Fin n) (Fin n) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    (borderedMatrix S v c).submatrix Fin.castSucc Fin.castSucc = S := by
  ext i j
  rw [borderedMatrix_def, Matrix.submatrix_apply, Matrix.reindex_apply]
  have hcast : finSumFinEquiv.symm (Fin.castSucc i) = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; rfl
  have hcast' : finSumFinEquiv.symm (Fin.castSucc j) = Sum.inl j := by
    rw [Equiv.symm_apply_eq]; rfl
  simp [hcast, hcast']

/-- Trace of `borderedMatrix S v c`. -/
@[simp, grind =]
theorem trace_borderedMatrix (S : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n))
    (c : ℝ) : (borderedMatrix S v c).trace = S.trace + (c : 𝕜) := by
  rw [borderedMatrix_def, trace_reindex_same, trace_fromBlocks]
  simp [Matrix.trace, Matrix.diag]

/-- Trace of the square of `borderedMatrix S v c`. -/
@[simp, grind =]
theorem trace_borderedMatrix_sq (S : Matrix (Fin n) (Fin n) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    (borderedMatrix S v c * borderedMatrix S v c).trace =
      (S * S).trace + ((2 * ‖v‖ ^ 2 + c ^ 2 : ℝ) : 𝕜) := by
  rw [borderedMatrix_def, reindex_mul_same, trace_reindex_same, Matrix.fromBlocks_multiply,
    trace_fromBlocks, Matrix.trace_add, Matrix.trace_add]
  have hv2 := norm_sq_coe_eq_sum v
  have h1 : (Matrix.of (fun i (_ : Fin 1) ↦ v i) *
      Matrix.of (fun (_ : Fin 1) j ↦ star (v j))).trace = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hv2]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have h2 : (Matrix.of (fun (_ : Fin 1) j ↦ star (v j)) *
      Matrix.of (fun i (_ : Fin 1) ↦ v i)).trace = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hv2]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_comm]
  have h3 : (Matrix.of (fun (_ _ : Fin 1) ↦ (c : 𝕜)) *
      Matrix.of (fun (_ _ : Fin 1) ↦ (c : 𝕜))).trace = ((c ^ 2 : ℝ) : 𝕜) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  rw [h1, h2, h3]
  push_cast
  ring

/-- Block-unitary matrix extending `Q : Matrix (Fin n) (Fin n) 𝕜` by `1` on the border index. -/
def extendUnitary (Q : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Q 0 0 1)

theorem extendUnitary_mem_unitaryGroup {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    extendUnitary Q ∈ Matrix.unitaryGroup (Fin (n + 1)) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff] at hQ ⊢
  change extendUnitary Q * (extendUnitary Q)ᴴ = 1
  rw [extendUnitary, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
    reindex_mul_same, Matrix.fromBlocks_multiply]
  have hQ' : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using hQ
  simp [hQ']

/-- Block-unitary conjugation of `borderedMatrix S v c`. -/
theorem borderedMatrix_conjTranspose_mul_mul {S Q : Matrix (Fin n) (Fin n) 𝕜}
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    (extendUnitary Q)ᴴ * borderedMatrix S v c * extendUnitary Q =
      borderedMatrix (Qᴴ * S * Q) (Qᴴ.toEuclideanLin v) c := by
  rw [extendUnitary, borderedMatrix_def, borderedMatrix_def, Matrix.conjTranspose_reindex,
    reindex_mul_same, reindex_mul_same, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  · ext i j
    change ∑ k : Fin n, star (v.ofLp k) * Q k j =
      star (∑ k : Fin n, star (Q k j) * v.ofLp k)
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', star_star, mul_comm]

end MatrixConstructions

section EigenvaluesAndTrace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

private lemma eigenvaluesInc_eq_eigenvalues_equiv {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
      hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        (Fin.cast (Fintype.card_fin n).symm i).rev) := by
  rw [IsHermitian.eigenvaluesInc_def, hA.eigenvalues_apply_equivOfCardEq]

/-- Sum of ascending eigenvalues equals the real part of the trace. -/
theorem sum_eigenvaluesInc_eq_trace {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∑ i : Fin n, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) =
      RCLike.re A.trace := by
  have hsum_real : ∑ i : Fin n, hA.eigenvalues i = RCLike.re A.trace := by
    have htr := congrArg RCLike.re hA.trace_eq_sum_eigenvalues
    simpa [map_sum] using htr.symm
  rw [← hsum_real]
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
  calc ∑ i : Fin n, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
      = ∑ i : Fin n, hA.eigenvalues (e i) :=
        Finset.sum_congr rfl fun i _ ↦ eigenvaluesInc_eq_eigenvalues_equiv hA i
    _ = ∑ i : Fin n, hA.eigenvalues i := Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Sum of squared ascending eigenvalues equals the real part of the trace of `A * A`. -/
theorem sum_sq_eigenvaluesInc_eq_trace_sq {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∑ i : Fin n, (hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) ^ 2 =
      RCLike.re (A * A).trace := by
  have hspec := hA.spectral_theorem
  let U : Matrix (Fin n) (Fin n) 𝕜 := hA.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜 := hA.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have htr : (A * A).trace =
      (Matrix.diagonal (fun i ↦ ((hA.eigenvalues i) ^ 2 : 𝕜))).trace := by
    conv_lhs => rw [hspec]
    change ((U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) *
      (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ)).trace = _
    have hmul : (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) *
        (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ) =
        U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      congr 2
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [sq]
  have hsum_real : ∑ i : Fin n, (hA.eigenvalues i) ^ 2 = RCLike.re (A * A).trace := by
    have htr' := congrArg RCLike.re htr
    simpa [Matrix.trace_diagonal, map_sum] using htr'.symm
  rw [← hsum_real]
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
  calc ∑ i : Fin n, (hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) ^ 2
      = ∑ i : Fin n, (hA.eigenvalues (e i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [eigenvaluesInc_eq_eigenvalues_equiv hA i]; rfl
    _ = ∑ i : Fin n, (hA.eigenvalues i) ^ 2 := Fintype.sum_equiv e _ _ fun _ ↦ rfl

end EigenvaluesAndTrace

section OrthantAndPolytopes

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- `IsEigenbasisMatrix S Q lam` states that `Q` is unitary and `Qᴴ * S * Q = diagonal lam`, i.e.,
the columns of `Q` form an orthonormal eigenbasis of `S` with real eigenvalues `lam`. -/
def IsEigenbasisMatrix (S Q : Matrix (Fin n) (Fin n) 𝕜) (lam : Fin n → ℝ) : Prop :=
  Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧
    Qᴴ * S * Q = Matrix.diagonal (fun i ↦ (lam i : 𝕜))

theorem IsEigenbasisMatrix.unitary {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (h : IsEigenbasisMatrix S Q lam) : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 := h.1

theorem IsEigenbasisMatrix.conjTranspose_mul_mul {S Q : Matrix (Fin n) (Fin n) 𝕜}
    {lam : Fin n → ℝ} (h : IsEigenbasisMatrix S Q lam) :
    Qᴴ * S * Q = Matrix.diagonal (fun i ↦ (lam i : 𝕜)) := h.2

theorem IsEigenbasisMatrix.isHermitian {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (h : IsEigenbasisMatrix S Q lam) : S.IsHermitian := by
  have hQ1 : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp h.1)
  have hS : S = Q * Matrix.diagonal (fun i ↦ (lam i : 𝕜)) * Qᴴ := by
    calc S = (Q * Qᴴ) * S * (Q * Qᴴ) := by simp [hQ1]
      _ = Q * (Qᴴ * S * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ (lam i : 𝕜)) * Qᴴ := by rw [h.2]
  rw [hS, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij, RCLike.star_def, RCLike.conj_ofReal]

/-- Isometric `ℝ`-linear embedding `ℝⁿ → 𝕜ⁿ` sending `p ↦ Q p`. -/
def orthantCoordMap (Q : Matrix (Fin n) (Fin n) 𝕜) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace 𝕜 (Fin n) where
  toFun p := Q.toEuclideanLin (WithLp.toLp 2 fun i ↦ (p i : 𝕜))
  map_add' p q := by
    have h : (WithLp.toLp 2 fun i ↦ ((p + q) i : 𝕜)) =
        (WithLp.toLp 2 fun i ↦ (p i : 𝕜)) + (WithLp.toLp 2 fun i ↦ (q i : 𝕜)) := by
      ext i; simp
    rw [h, map_add]
  map_smul' r p := by
    have h : (WithLp.toLp 2 fun i ↦ ((r • p) i : 𝕜)) =
        (r : 𝕜) • (WithLp.toLp 2 fun i ↦ (p i : 𝕜)) := by
      ext i; simp
    rw [h, map_smul, RingHom.id_apply]
    ext i
    simp
  norm_map' p := by
    have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hQ)
    let pK : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i ↦ (p i : 𝕜)
    have hnorm : ‖Q.toEuclideanLin pK‖ ^ 2 = ‖p‖ ^ 2 := by
      have hin : ⟪Q.toEuclideanLin pK, Q.toEuclideanLin pK⟫_𝕜 = ⟪pK, pK⟫_𝕜 := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : Qᴴ.toEuclideanLin (Q.toEuclideanLin pK) = pK := by
          ext i
          change (Qᴴ *ᵥ (Q *ᵥ pK.ofLp)) i = pK.ofLp i
          rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
        rw [hcomp]
      have hre : ‖pK‖ ^ 2 = ‖p‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, pK]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      have h1 : ((‖Q.toEuclideanLin pK‖ ^ 2 : ℝ) : 𝕜) =
          ⟪Q.toEuclideanLin pK, Q.toEuclideanLin pK⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      have h2 : ((‖pK‖ ^ 2 : ℝ) : 𝕜) = ⟪pK, pK⟫_𝕜 := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      rw [← hre]
      exact RCLike.ofReal_injective (h1.trans (hin.trans h2.symm))
    change ‖Q.toEuclideanLin pK‖ = ‖p‖
    nlinarith [norm_nonneg (Q.toEuclideanLin pK), norm_nonneg p]

/-- The standard nonnegative orthant in `ℝⁿ`. -/
def stdOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ i : Fin n, 0 ≤ p i}

/-- The `i`-th boundary face `{p ∈ 𝒪_I | p_i = 0}` of the standard orthant. -/
def orthantFace (n : ℕ) (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p ∈ stdOrthant n | p i = 0}

theorem mem_stdOrthant_iff (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ stdOrthant n ↔ ∀ i : Fin n, 0 ≤ p i := Iff.rfl

theorem isClosed_stdOrthant (n : ℕ) : IsClosed (stdOrthant n) := by
  have : stdOrthant n = ⋂ i : Fin n, {p : EuclideanSpace ℝ (Fin n) | 0 ≤ p i} := by
    ext p; simp [stdOrthant]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous

theorem convex_stdOrthant (n : ℕ) : Convex ℝ (stdOrthant n) := by
  intro p hp q hq a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))

/-- The interior of the standard orthant consists of vectors with strictly positive coordinates. -/
theorem interior_stdOrthant (n : ℕ) :
    interior (stdOrthant n) = {p : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < p i} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have hpre : stdOrthant n = e ⁻¹' Set.univ.pi (fun _ ↦ Set.Ici (0 : ℝ)) := by
    ext p
    simp only [stdOrthant, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Set.mem_Ici, forall_true_left]
    rfl
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext p
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, interior_Ici, Set.mem_Ioi,
    forall_true_left, Set.mem_ofPred_eq]
  rfl

/-- The frontier of the standard orthant consists of points in it with at least one zero entry. -/
theorem frontier_stdOrthant (n : ℕ) :
    frontier (stdOrthant n) = {p ∈ stdOrthant n | ∃ i : Fin n, p i = 0} := by
  rw [(isClosed_stdOrthant n).frontier_eq, interior_stdOrthant]
  ext p
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, stdOrthant, not_forall, not_lt]
  constructor
  · rintro ⟨hp, i, hi⟩
    exact ⟨hp, i, le_antisymm hi (hp i)⟩
  · rintro ⟨hp, i, hi⟩
    exact ⟨hp, i, hi.le⟩

theorem frontier_stdOrthant_eq_iUnion (n : ℕ) :
    frontier (stdOrthant n) = ⋃ i : Fin n, orthantFace n i := by
  rw [frontier_stdOrthant]
  ext p
  simp [orthantFace]

/-- The interlacing parallelotope `𝒫_F = [λ_0, λ_1] × ... × [λ_{n-1}, ∞)`. -/
def polytopeF (lam : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {μ | ∀ i : Fin n, lam i ≤ μ i ∧ ∀ h : i.1 + 1 < n, μ i ≤ lam ⟨i.1 + 1, h⟩}

/-- The interlacing parallelotope `𝒫_G = (-∞, λ_0] × [λ_0, λ_1] × ... × [λ_{n-1}, ∞)`. -/
def polytopeG (lam : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {μ | ∀ i : Fin n, μ i.castSucc ≤ lam i ∧ lam i ≤ μ i.succ}

theorem isClosed_polytopeF (lam : Fin n → ℝ) : IsClosed (polytopeF lam) := by
  have : polytopeF lam = ⋂ i : Fin n,
      ({μ : EuclideanSpace ℝ (Fin n) | lam i ≤ μ i} ∩
       ⋂ h : i.1 + 1 < n, {μ : EuclideanSpace ℝ (Fin n) | μ i ≤ lam ⟨i.1 + 1, h⟩}) := by
    ext μ; simp [polytopeF]
  rw [this]
  refine isClosed_iInter fun i ↦
    (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
      (isClosed_iInter fun h ↦ isClosed_le (EuclideanSpace.proj i).continuous continuous_const)

theorem convex_polytopeF (lam : Fin n → ℝ) : Convex ℝ (polytopeF lam) := by
  intro μ hμ ν hν a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, fun hi ↦ ?_⟩
  · calc lam i = (a + b) * lam i := by rw [hab, one_mul]
      _ = a * lam i + b * lam i := add_mul _ _ _
      _ ≤ a * μ i + b * ν i :=
        add_le_add (mul_le_mul_of_nonneg_left (hμ i).1 ha) (mul_le_mul_of_nonneg_left (hν i).1 hb)
  · calc a * μ i + b * ν i ≤ a * lam ⟨i.1 + 1, hi⟩ + b * lam ⟨i.1 + 1, hi⟩ :=
        add_le_add (mul_le_mul_of_nonneg_left ((hμ i).2 hi) ha)
          (mul_le_mul_of_nonneg_left ((hν i).2 hi) hb)
      _ = (a + b) * lam ⟨i.1 + 1, hi⟩ := (add_mul _ _ _).symm
      _ = lam ⟨i.1 + 1, hi⟩ := by rw [hab, one_mul]

theorem isClosed_polytopeG (lam : Fin n → ℝ) : IsClosed (polytopeG lam) := by
  have : polytopeG lam = ⋂ i : Fin n,
      ({μ : EuclideanSpace ℝ (Fin (n + 1)) | μ i.castSucc ≤ lam i} ∩
       {μ : EuclideanSpace ℝ (Fin (n + 1)) | lam i ≤ μ i.succ}) := by
    ext μ; simp [polytopeG]
  rw [this]
  refine isClosed_iInter fun i ↦
    (isClosed_le (EuclideanSpace.proj i.castSucc).continuous continuous_const).inter
    (isClosed_le continuous_const (EuclideanSpace.proj i.succ).continuous)

theorem convex_polytopeG (lam : Fin n → ℝ) : Convex ℝ (polytopeG lam) := by
  intro μ hμ ν hν a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc a * μ i.castSucc + b * ν i.castSucc ≤ a * lam i + b * lam i :=
        add_le_add (mul_le_mul_of_nonneg_left (hμ i).1 ha) (mul_le_mul_of_nonneg_left (hν i).1 hb)
      _ = (a + b) * lam i := (add_mul _ _ _).symm
      _ = lam i := by rw [hab, one_mul]
  · calc lam i = (a + b) * lam i := by rw [hab, one_mul]
      _ = a * lam i + b * lam i := add_mul _ _ _
      _ ≤ a * μ i.succ + b * ν i.succ :=
        add_le_add (mul_le_mul_of_nonneg_left (hμ i).2 ha) (mul_le_mul_of_nonneg_left (hν i).2 hb)

/-- Interior of `polytopeF lam` when `lam` is strictly monotone. -/
theorem interior_polytopeF {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    interior (polytopeF lam) =
      {μ : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin n, lam i < μ i ∧ ∀ h : i.1 + 1 < n, μ i < lam ⟨i.1 + 1, h⟩} := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let s : Fin n → Set ℝ := fun i ↦
    if h : i.1 + 1 < n then Set.Icc (lam i) (lam ⟨i.1 + 1, h⟩) else Set.Ici (lam i)
  have hpre : polytopeF lam = e ⁻¹' Set.univ.pi s := by
    ext μ
    simp only [polytopeF, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, s, e]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h <;> simp [h]
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext μ
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq, e]
  refine forall_congr' fun i ↦ ?_
  dsimp only [s]
  split_ifs with h
  · have hlt : lam i < lam ⟨i.1 + 1, h⟩ := hlam (by simp [Fin.lt_def])
    rw [interior_Icc]
    simp [h]
  · rw [interior_Ici]
    simp [h]

/-- Frontier of `polytopeF lam` when `lam` is strictly monotone. -/
theorem frontier_polytopeF {lam : Fin n → ℝ} (hlam : StrictMono lam) :
    frontier (polytopeF lam) =
      {μ ∈ polytopeF lam |
        ∃ i : Fin n, μ i = lam i ∨ ∃ h : i.1 + 1 < n, μ i = lam ⟨i.1 + 1, h⟩} := by
  rw [(isClosed_polytopeF lam).frontier_eq, interior_polytopeF hlam]
  ext μ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_and, not_lt]
  constructor
  · rintro ⟨hμ, i, hi⟩
    refine ⟨hμ, i, ?_⟩
    by_cases hlt : lam i < μ i
    · obtain ⟨h, hle⟩ := hi hlt
      exact Or.inr ⟨h, le_antisymm ((hμ i).2 h) hle⟩
    · exact Or.inl (le_antisymm (le_of_not_gt hlt) (hμ i).1)
  · rintro ⟨hμ, i, heq | ⟨h, heq⟩⟩
    · exact ⟨hμ, i, fun hlt ↦ absurd heq hlt.ne'⟩
    · exact ⟨hμ, i, fun _ ↦ ⟨h, heq.symm.le⟩⟩

private lemma mem_polytopeG_iff_pi (lam : Fin n → ℝ) (μ : EuclideanSpace ℝ (Fin (n + 1))) :
    μ ∈ polytopeG lam ↔
      ∀ j : Fin (n + 1),
        (∀ h : j.1 < n, μ j ≤ lam ⟨j.1, h⟩) ∧
        (∀ h : 0 < j.1, lam ⟨j.1 - 1, by lia⟩ ≤ μ j) := by
  constructor
  · intro hμ j
    refine ⟨fun hj ↦ (hμ ⟨j.1, hj⟩).1, fun hj ↦ ?_⟩
    have hidx : (⟨j.1 - 1, by lia⟩ : Fin n).succ = j := Fin.ext (by simp; lia)
    simpa [hidx] using (hμ ⟨j.1 - 1, by lia⟩).2
  · intro h i
    refine ⟨(h i.castSucc).1 i.2, ?_⟩
    have hi := (h i.succ).2 (Nat.succ_pos i.1)
    have hsucc : (i.succ : ℕ) = i.1 + 1 := Fin.val_succ i
    have hidx : (⟨i.succ.1 - 1, by lia⟩ : Fin n) = i := Fin.ext (by simp)
    simpa [hidx] using hi

/-- Interior of `polytopeG lam` when `lam` is strictly monotone. -/
theorem interior_polytopeG {lam : Fin n → ℝ} :
    interior (polytopeG lam) =
      {μ : EuclideanSpace ℝ (Fin (n + 1)) |
        ∀ i : Fin n, μ i.castSucc < lam i ∧ lam i < μ i.succ} := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ (Fin (n + 1) → ℝ) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph
  let s : Fin (n + 1) → Set ℝ := fun j ↦
    {x : ℝ | (∀ h : j.1 < n, x ≤ lam ⟨j.1, h⟩) ∧
      (∀ h : 0 < j.1, lam ⟨j.1 - 1, by lia⟩ ≤ x)}
  have hs_int : ∀ j : Fin (n + 1), interior (s j) =
      {x : ℝ | (∀ h : j.1 < n, x < lam ⟨j.1, h⟩) ∧
        (∀ h : 0 < j.1, lam ⟨j.1 - 1, by lia⟩ < x)} := fun j ↦ by
    by_cases h0 : (0 : ℕ) < j.1 <;> by_cases hn : j.1 < n
    · have hsj : s j = Set.Icc (lam ⟨j.1 - 1, by lia⟩) (lam ⟨j.1, hn⟩) := by
        ext x
        simp only [s, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 h0, h1 hn⟩, fun ⟨h2, h1⟩ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩⟩
      rw [hsj, interior_Icc]
      ext x
      simp only [Set.mem_Ioo, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h2, h1⟩ ↦ ⟨fun _ ↦ h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2 h0, h1 hn⟩⟩
    · have hsj : s j = Set.Ici (lam ⟨j.1 - 1, by lia⟩) := by
        ext x
        simp only [s, Set.mem_ofPred_eq, Set.mem_Ici]
        exact ⟨fun ⟨_, h2⟩ ↦ h2 h0, fun h2 ↦ ⟨fun h ↦ absurd h hn, fun _ ↦ h2⟩⟩
      rw [hsj, interior_Ici]
      ext x
      simp only [Set.mem_Ioi, Set.mem_ofPred_eq]
      exact ⟨fun h2 ↦ ⟨fun h ↦ absurd h hn, fun _ ↦ h2⟩, fun ⟨_, h2⟩ ↦ h2 h0⟩
    · have hsj : s j = Set.Iic (lam ⟨j.1, hn⟩) := by
        ext x
        simp only [s, Set.mem_ofPred_eq, Set.mem_Iic]
        exact ⟨fun ⟨h1, _⟩ ↦ h1 hn, fun h1 ↦ ⟨fun _ ↦ h1, fun h ↦ absurd h h0⟩⟩
      rw [hsj, interior_Iic]
      ext x
      simp only [Set.mem_Iio, Set.mem_ofPred_eq]
      exact ⟨fun h1 ↦ ⟨fun _ ↦ h1, fun h ↦ absurd h h0⟩, fun ⟨h1, _⟩ ↦ h1 hn⟩
    · have hsj : s j = Set.univ := by
        ext x
        simp only [s, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun h ↦ absurd h hn, fun h ↦ absurd h h0⟩
      rw [hsj, interior_univ]
      ext x
      simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
      exact ⟨fun h ↦ absurd h hn, fun h ↦ absurd h h0⟩
  have hpre : polytopeG lam = e ⁻¹' Set.univ.pi s := by
    ext μ
    simpa [s, e, Set.mem_preimage, Set.mem_pi, Set.mem_univ] using mem_polytopeG_iff_pi lam μ
  rw [hpre, ← e.preimage_interior, interior_pi_set Set.finite_univ]
  ext μ
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, hs_int,
    Set.mem_ofPred_eq, e]
  constructor
  · intro h i
    refine ⟨(h i.castSucc).1 i.2, ?_⟩
    have hi := (h i.succ).2 (Nat.succ_pos i.1)
    have hsucc : (i.succ : ℕ) = i.1 + 1 := Fin.val_succ i
    have hidx : (⟨i.succ.1 - 1, by lia⟩ : Fin n) = i := Fin.ext (by simp)
    simpa [hidx] using hi
  · intro h j
    refine ⟨fun hj ↦ (h ⟨j.1, hj⟩).1, fun hj ↦ ?_⟩
    have hj' : 0 < (j : ℕ) := hj
    have hidx : (⟨j.1 - 1, by lia⟩ : Fin n).succ = j := Fin.ext (by simp; lia)
    simpa [hidx] using (h ⟨j.1 - 1, by lia⟩).2

/-- Frontier of `polytopeG lam` when `lam` is strictly monotone. -/
theorem frontier_polytopeG {lam : Fin n → ℝ} :
    frontier (polytopeG lam) =
      {μ ∈ polytopeG lam | ∃ i : Fin n, μ i.castSucc = lam i ∨ μ i.succ = lam i} := by
  rw [(isClosed_polytopeG lam).frontier_eq, interior_polytopeG]
  ext μ
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_and, not_lt]
  constructor
  · rintro ⟨hμ, i, hi⟩
    refine ⟨hμ, i, ?_⟩
    by_cases hlt : μ i.castSucc < lam i
    · exact Or.inr (le_antisymm (hi hlt) (hμ i).2)
    · exact Or.inl (le_antisymm (hμ i).1 (le_of_not_gt hlt))
  · rintro ⟨hμ, i, heq | heq⟩
    · exact ⟨hμ, i, fun hlt ↦ absurd heq hlt.ne⟩
    · exact ⟨hμ, i, fun _ ↦ heq.le⟩

end OrthantAndPolytopes

section SpectralMaps

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The spectral map `F̂(v) = σ_o(S + v ⊗ v)`. -/
def mapF (S : Matrix (Fin n) (Fin n) 𝕜) (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (isHermitian_rankOnePerturb hS v).eigenvaluesInc
    (Fin.cast (Fintype.card_fin n).symm i)

/-- The spectral map `Ĝ(v, c) = σ_o(T(v, c))`. -/
def mapG (S : Matrix (Fin n) (Fin n) 𝕜) (hS : S.IsHermitian)
    (vc : EuclideanSpace 𝕜 (Fin n) × ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ (isHermitian_borderedMatrix hS vc.1 vc.2).eigenvaluesInc
    (Fin.cast (Fintype.card_fin (n + 1)).symm i)

/-- Diagonal real model `tildeF p = σ_o(diag lam + p ⊗ p)`. -/
def tildeF (lam : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  mapF (Matrix.diagonal lam) (Matrix.isHermitian_diagonal lam) p

/-- Diagonal real model `tildeG (p, c) = σ_o(T_diag(p, c))`. -/
def tildeG (lam : Fin n → ℝ) (pc : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  mapG (Matrix.diagonal lam) (Matrix.isHermitian_diagonal lam) pc

@[simp, grind =]
theorem mapF_apply (S : Matrix (Fin n) (Fin n) 𝕜) (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (i : Fin n) :
    mapF S hS v i = (isHermitian_rankOnePerturb hS v).eigenvaluesInc
      (Fin.cast (Fintype.card_fin n).symm i) := rfl

@[simp, grind =]
theorem mapG_apply (S : Matrix (Fin n) (Fin n) 𝕜) (hS : S.IsHermitian)
    (vc : EuclideanSpace 𝕜 (Fin n) × ℝ) (i : Fin (n + 1)) :
    mapG S hS vc i = (isHermitian_borderedMatrix hS vc.1 vc.2).eigenvaluesInc
      (Fin.cast (Fintype.card_fin (n + 1)).symm i) := rfl

theorem tildeF_def (lam : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    tildeF lam p = mapF (Matrix.diagonal lam) (Matrix.isHermitian_diagonal lam) p := rfl

theorem tildeG_def (lam : Fin n → ℝ) (pc : EuclideanSpace ℝ (Fin n) × ℝ) :
    tildeG lam pc = mapG (Matrix.diagonal lam) (Matrix.isHermitian_diagonal lam) pc := rfl

/-- Sum of eigenvalues of `mapF S hS v` equals `re(tr S) + ‖v‖^2`. -/
theorem sum_mapF {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ∑ i : Fin n, mapF S hS v i = RCLike.re S.trace + ‖v‖ ^ 2 := by
  have h1 := sum_eigenvaluesInc_eq_trace (isHermitian_rankOnePerturb hS v)
  rw [trace_rankOnePerturb, map_add, RCLike.ofReal_re] at h1
  exact h1

/-- Sum of eigenvalues of `mapG S hS (v, c)` equals `re(tr S) + c`. -/
theorem sum_mapG {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    ∑ i : Fin (n + 1), mapG S hS (v, c) i = RCLike.re S.trace + c := by
  have h1 := sum_eigenvaluesInc_eq_trace (isHermitian_borderedMatrix hS v c)
  rw [trace_borderedMatrix, map_add, RCLike.ofReal_re] at h1
  exact h1

/-- Norm squared of `mapG S hS (v, c)` equals `re(tr(S^2)) + 2 * ‖v‖^2 + c^2`. -/
theorem norm_sq_mapG {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian)
    (v : EuclideanSpace 𝕜 (Fin n)) (c : ℝ) :
    ‖mapG S hS (v, c)‖ ^ 2 = RCLike.re (S * S).trace + 2 * ‖v‖ ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]
  have h1 := sum_sq_eigenvaluesInc_eq_trace_sq (isHermitian_borderedMatrix hS v c)
  rw [trace_borderedMatrix_sq, map_add, RCLike.ofReal_re] at h1
  change ∑ i : Fin (n + 1), (mapG S hS (v, c) i) ^ 2 = _
  simp only [mapG_apply]
  linarith

private lemma real_cast_rankOnePerturb (lam : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (rankOnePerturb (Matrix.diagonal lam) p).map (algebraMap ℝ 𝕜) =
      rankOnePerturb (Matrix.diagonal fun i ↦ (lam i : 𝕜))
        (WithLp.toLp 2 fun i ↦ (p i : 𝕜)) := by
  ext i j
  simp only [rankOnePerturb_def, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_trivial, RCLike.algebraMap_eq_ofReal, map_add,
    map_mul]
  split_ifs <;> simp

private lemma real_cast_borderedMatrix (lam : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (c : ℝ) :
    (borderedMatrix (Matrix.diagonal lam) p c).map (algebraMap ℝ 𝕜) =
      borderedMatrix (Matrix.diagonal fun i ↦ (lam i : 𝕜))
        (WithLp.toLp 2 fun i ↦ (p i : 𝕜)) c := by
  ext i j
  simp only [borderedMatrix_def, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [Matrix.fromBlocks, RCLike.algebraMap_eq_ofReal]
  simp [Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma eigenvaluesInc_map_algebraMap_real {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (hA.map_algebraMap_real (𝕜 := 𝕜)).eigenvaluesInc = hA.eigenvaluesInc := by
  ext i
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def,
    hA.eigenvalues₀_map_algebraMap_real]

/-- Reduction of `mapF S hS` to `tildeF lam` along an eigenbasis `Q`. -/
theorem mapF_orthantCoordMap {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hSQ : IsEigenbasisMatrix S Q lam) (p : EuclideanSpace ℝ (Fin n)) :
    mapF S hSQ.isHermitian (orthantCoordMap Q hSQ.unitary p) = tildeF lam p := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hSQ.unitary)
  have hvec : Qᴴ.toEuclideanLin (orthantCoordMap Q hSQ.unitary p) =
      WithLp.toLp 2 (fun i ↦ (p i : 𝕜)) := by
    ext i
    change (Qᴴ *ᵥ (Q *ᵥ fun j ↦ (p j : 𝕜))) i = (p i : 𝕜)
    rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hconj : Qᴴ * rankOnePerturb S (orthantCoordMap Q hSQ.unitary p) * Q =
      (rankOnePerturb (Matrix.diagonal lam) p).map (algebraMap ℝ 𝕜) := by
    rw [rankOnePerturb_conjTranspose_mul_mul, hSQ.conjTranspose_mul_mul, hvec,
      real_cast_rankOnePerturb]
  ext i
  rw [mapF_apply, tildeF_def, mapF_apply]
  have heq := (isHermitian_rankOnePerturb hSQ.isHermitian
    (orthantCoordMap Q hSQ.unitary p)).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQQ
    (Fin.cast (Fintype.card_fin n).symm i)
  rw [← heq]
  have hcast := congrFun (eigenvaluesInc_map_algebraMap_real (𝕜 := 𝕜)
    (isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) p))
    (Fin.cast (Fintype.card_fin n).symm i)
  rw [← hcast]
  exact congrFun (IsHermitian.eigenvaluesInc_congr hconj _ _) _

/-- Reduction of `mapG S hS` to `tildeG lam` along an eigenbasis `Q`. -/
theorem mapG_orthantCoordMap {S Q : Matrix (Fin n) (Fin n) 𝕜} {lam : Fin n → ℝ}
    (hSQ : IsEigenbasisMatrix S Q lam) (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    mapG S hSQ.isHermitian (orthantCoordMap Q hSQ.unitary p, c) = tildeG lam (p, c) := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hSQ.unitary)
  have hQ' : (extendUnitary Q)ᴴ * extendUnitary Q = 1 := by
    simpa [star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp (extendUnitary_mem_unitaryGroup hSQ.unitary))
  have hvec : Qᴴ.toEuclideanLin (orthantCoordMap Q hSQ.unitary p) =
      WithLp.toLp 2 (fun i ↦ (p i : 𝕜)) := by
    ext i
    change (Qᴴ *ᵥ (Q *ᵥ fun j ↦ (p j : 𝕜))) i = (p i : 𝕜)
    rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have hconj : (extendUnitary Q)ᴴ *
      borderedMatrix S (orthantCoordMap Q hSQ.unitary p) c * extendUnitary Q =
      (borderedMatrix (Matrix.diagonal lam) p c).map (algebraMap ℝ 𝕜) := by
    rw [borderedMatrix_conjTranspose_mul_mul, hSQ.conjTranspose_mul_mul, hvec,
      real_cast_borderedMatrix]
  ext i
  rw [mapG_apply, tildeG_def, mapG_apply]
  have heq := (isHermitian_borderedMatrix hSQ.isHermitian
    (orthantCoordMap Q hSQ.unitary p) c).eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQ'
    (Fin.cast (Fintype.card_fin (n + 1)).symm i)
  rw [← heq]
  have hcast := congrFun (eigenvaluesInc_map_algebraMap_real (𝕜 := 𝕜)
    (isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) p c))
    (Fin.cast (Fintype.card_fin (n + 1)).symm i)
  rw [← hcast]
  exact congrFun (IsHermitian.eigenvaluesInc_congr hconj _ _) _

/-- Continuity of `mapF S hS`. -/
@[fun_prop]
theorem continuous_mapF {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    Continuous (mapF S hS) := by
  let g : EuclideanSpace 𝕜 (Fin n) → {A : Matrix (Fin n) (Fin n) 𝕜 // A.IsHermitian} :=
    fun v ↦ ⟨rankOnePerturb S v, isHermitian_rankOnePerturb hS v⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    simp only [rankOnePerturb_def, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    exact continuous_const.add
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) i).comp continuous_id).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) j).comp continuous_id)))
  have hcont : Continuous (fun v ↦
      (g v).2.eigenvalues₀ : EuclideanSpace 𝕜 (Fin n) → Fin (Fintype.card (Fin n)) → ℝ) :=
    Matrix.continuous_eigenvalues₀.comp hg
  refine (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  simp only [IsHermitian.eigenvaluesInc_def]
  exact (continuous_apply _).comp hcont

/-- Continuity of `mapG S hS`. -/
@[fun_prop]
theorem continuous_mapG {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    Continuous (mapG S hS) := by
  let g : EuclideanSpace 𝕜 (Fin n) × ℝ →
      {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 // A.IsHermitian} :=
    fun vc ↦ ⟨borderedMatrix S vc.1 vc.2, isHermitian_borderedMatrix hS vc.1 vc.2⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
    have hrow : Continuous (fun vc : EuclideanSpace 𝕜 (Fin n) × ℝ ↦
        (borderedMatrix S vc.1 vc.2 i j : 𝕜)) := by
      cases hi : finSumFinEquiv.symm i with
      | inl i1 =>
        cases hj : finSumFinEquiv.symm j with
        | inl j1 =>
          have heq : (fun vc : EuclideanSpace 𝕜 (Fin n) × ℝ ↦ borderedMatrix S vc.1 vc.2 i j) =
              fun _ ↦ S i1 j1 := by
            funext vc
            simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
          rw [heq]; exact continuous_const
        | inr j2 =>
          have heq : (fun vc : EuclideanSpace 𝕜 (Fin n) × ℝ ↦ borderedMatrix S vc.1 vc.2 i j) =
              fun vc ↦ vc.1 i1 := by
            funext vc
            simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
          rw [heq]; exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) i1).comp continuous_fst
      | inr i2 =>
        cases hj : finSumFinEquiv.symm j with
        | inl j1 =>
          have heq : (fun vc : EuclideanSpace 𝕜 (Fin n) × ℝ ↦ borderedMatrix S vc.1 vc.2 i j) =
              fun vc ↦ star (vc.1 j1) := by
            funext vc
            simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
          rw [heq]
          exact continuous_star.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ 𝕜) j1).comp continuous_fst)
        | inr j2 =>
          have heq : (fun vc : EuclideanSpace 𝕜 (Fin n) × ℝ ↦ borderedMatrix S vc.1 vc.2 i j) =
              fun vc ↦ (vc.2 : 𝕜) := by
            funext vc
            simp [borderedMatrix_def, Matrix.reindex_apply, hi, hj, Matrix.fromBlocks]
          rw [heq]; exact RCLike.continuous_ofReal.comp continuous_snd
    exact hrow
  have hcont : Continuous (fun vc ↦
      (g vc).2.eigenvalues₀ :
        EuclideanSpace 𝕜 (Fin n) × ℝ → Fin (Fintype.card (Fin (n + 1))) → ℝ) :=
    Matrix.continuous_eigenvalues₀.comp hg
  refine (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  simp only [IsHermitian.eigenvaluesInc_def]
  exact (continuous_apply _).comp hcont

/-- Continuity of `tildeF lam`. -/
@[fun_prop]
theorem continuous_tildeF (lam : Fin n → ℝ) : Continuous (tildeF lam) :=
  continuous_mapF (Matrix.isHermitian_diagonal lam)

/-- Continuity of `tildeG lam`. -/
@[fun_prop]
theorem continuous_tildeG (lam : Fin n → ℝ) : Continuous (tildeG lam) :=
  continuous_mapG (Matrix.isHermitian_diagonal lam)

/-- Every Hermitian matrix `S` admits an orthonormal eigenbasis matrix `Q` corresponding to its
ascending eigenvalue enumeration. -/
theorem exists_eigenbasisMatrix {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    ∃ Q : Matrix (Fin n) (Fin n) 𝕜,
      IsEigenbasisMatrix S Q
        (fun i ↦ hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) := by
  let e : Fin n ≃ Fin n :=
    (finCongr (Fintype.card_fin n).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))
  let P : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ if i = e j then 1 else 0
  let Q : Matrix (Fin n) (Fin n) 𝕜 := (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜) * P
  have hP : P ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    simp only [P, star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), one_mul]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), star_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      · have hne : j ≠ e (e.symm i) := fun h ↦ hij (hi.trans h.symm)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), star_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    · intro k _ hk
      have hne : i ≠ e k := fun h ↦ hk ((Equiv.symm_apply_eq e).mpr h).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
    Submonoid.mul_mem _ hS.eigenvectorUnitary.2 hP
  refine ⟨Q, hQ, ?_⟩
  let U : Matrix (Fin n) (Fin n) 𝕜 := hS.eigenvectorUnitary
  have hU := hS.eigenvectorUnitary.2
  have hUU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hspec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * Uᴴ := hS.spectral_theorem
  have hdiag : Uᴴ * S * U = Matrix.diagonal (fun i ↦ (hS.eigenvalues i : 𝕜)) := by
    calc Uᴴ * S * U
        = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * Uᴴ) * U := by
          conv_lhs => rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hS.eigenvalues i : 𝕜)) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
          rfl
  calc Qᴴ * S * Q
      = Pᴴ * (Uᴴ * S * U) * P := by
        simp only [Q, U, conjTranspose_mul, Matrix.mul_assoc]
    _ = Pᴴ * Matrix.diagonal (fun i ↦ (hS.eigenvalues i : 𝕜)) * P := by rw [hdiag]
    _ = Matrix.diagonal
          (fun i ↦ (hS.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) : 𝕜)) := by
        ext i j
        simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single (e j)]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, Finset.sum_eq_single (e i)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), star_one, one_mul]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              simp [e, eigenvaluesInc_eq_eigenvalues_equiv hS i]
            · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          · intro k _ hk
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), star_zero, zero_mul]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        · intro k _ hk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), mul_zero]
        · intro hi; exact (hi (Finset.mem_univ _)).elim

end SpectralMaps

end RealRooted.LeiteTomei
