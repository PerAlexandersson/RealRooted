module

public import RealRooted.Mathlib.Analysis.Matrix.Eigenvalues.Ascending
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import RealRooted.CauchyInterlacing.Inverse.Definitions
import RealRooted.CauchyInterlacing.Inverse.Forward

/-!
# Inverse spectral interlacing: BoundaryReduction

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2108_06285/BoundaryReduction.lean`.
Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing*
(published as *The geometry of spectral interlacing*), arXiv:2108.06285.
Only dependencies of the rank-one and bordered converse theorems are retained.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace RealRooted.LeiteTomei

section OrthantFaceCoordinates

/-- Embed `ℝⁿ` into `ℝⁿ⁺¹` by inserting `0` at coordinate `i`. -/
def insertZero {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (i.insertNth 0 q.ofLp)

/-- Project `ℝⁿ⁺¹` onto `ℝⁿ` by deleting coordinate `i`. -/
def removeIdx {n : ℕ} (i : Fin (n + 1)) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (i.removeNth p.ofLp)

@[simp, grind =]
theorem insertZero_apply_same {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) :
    insertZero i q i = 0 :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i 0 q.ofLp

@[simp, grind =]
theorem insertZero_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    insertZero i q (i.succAbove j) = q j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i 0 q.ofLp j

@[simp, grind =]
theorem removeIdx_apply {n : ℕ} (i : Fin (n + 1)) (p : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) :
    removeIdx i p j = p (i.succAbove j) := rfl

/-- Reconstruct a vector with zero `i`-th coordinate from `removeIdx i p`. -/
theorem insertZero_removeIdx_of_apply_eq_zero {n : ℕ} (i : Fin (n + 1))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p i = 0) :
    insertZero i (removeIdx i p) = p :=
  WithLp.ofLp_injective 2
    (Fin.insertNth_eq_iff (α := fun _ ↦ ℝ) (f := p.ofLp ∘ i.succAbove).mpr
      ⟨hp.symm, rfl⟩)

theorem insertZero_smul {n : ℕ} (i : Fin (n + 1)) (a : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    insertZero i (a • q) = a • insertZero i q := by
  ext j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k; simp

theorem inner_insertZero {n : ℕ} (i : Fin (n + 1)) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪insertZero i x, insertZero i y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem inner_single_insertZero {n : ℕ} (i : Fin (n + 1)) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i a, insertZero i x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp

theorem inner_insertZero_single {n : ℕ} (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n))
    (a : ℝ) :
    ⟪insertZero i x, EuclideanSpace.single i a⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma mem_orthantFace_iff {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ orthantFace n i ↔ p ∈ stdOrthant n ∧ p i = 0 := Iff.rfl

/-- A vector `insertZero i q` lies in the `i`-th boundary face of `stdOrthant (n + 1)` if and only
if `q` lies in `stdOrthant n`. -/
theorem insertZero_mem_orthantFace_iff {n : ℕ} (i : Fin (n + 1))
    (q : EuclideanSpace ℝ (Fin n)) :
    insertZero i q ∈ orthantFace (n + 1) i ↔ q ∈ stdOrthant n := by
  rw [mem_orthantFace_iff, mem_stdOrthant_iff, mem_stdOrthant_iff, Fin.forall_iff_succAbove i]
  simp only [insertZero_apply_same, le_refl, true_and, and_true, insertZero_apply_succAbove]

end OrthantFaceCoordinates

section EigenvalueInsertion

private lemma monotone_insertNth_of_split {m : ℕ} {μ' : Fin m → ℝ} (hμ' : Monotone μ')
    {c : ℝ} {k : Fin (m + 1)}
    (hk_lt : ∀ j : Fin m, (j : ℕ) < k.1 → μ' j ≤ c)
    (hk_ge : ∀ j : Fin m, k.1 ≤ (j : ℕ) → c ≤ μ' j) :
    Monotone (k.insertNth (α := fun _ ↦ ℝ) c μ') := by
  intro a b hab
  revert hab
  refine Fin.succAboveCases k ?_ ?_ a
  · refine Fin.succAboveCases k ?_ ?_ b
    · intro _; simp
    · intro j₂ hkb
      have hlt : k < k.succAbove j₂ := lt_of_le_of_ne hkb (Fin.succAbove_ne k j₂).symm
      have hj₂ : k.1 ≤ (j₂ : ℕ) := by
        by_contra hnot
        have hlt2 : (j₂ : ℕ) < k.1 := Nat.lt_of_not_le hnot
        have hval : (k.succAbove j₂ : ℕ) = j₂.1 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt2), Fin.val_castSucc]
        have : (k.succAbove j₂ : ℕ) < k.1 := by lia
        exact Nat.not_lt_of_ge (Fin.le_def.mp hlt.le) this
      simpa using hk_ge j₂ hj₂
  · intro j₁
    refine Fin.succAboveCases k ?_ ?_ b
    · intro hjb
      have hlt : k.succAbove j₁ < k := lt_of_le_of_ne hjb (Fin.succAbove_ne k j₁)
      have hj₁ : (j₁ : ℕ) < k.1 := by
        by_contra hnot
        have hle1 : k.1 ≤ (j₁ : ℕ) := Nat.le_of_not_lt hnot
        have hval : (k.succAbove j₁ : ℕ) = j₁.1 + 1 := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hle1), Fin.val_succ]
        have : k.1 < (k.succAbove j₁ : ℕ) := by lia
        exact Nat.not_lt_of_ge (Fin.le_def.mp hlt.le) this
      simpa using hk_lt j₁ hj₁
    · intro j₂ hj12
      have hle : j₁ ≤ j₂ := (Fin.strictMono_succAbove k).le_iff_le.mp hj12
      simpa using hμ' hle

private lemma toEuclideanLin_single_of_zero_col {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {i : Fin (m + 1)} {c : ℝ}
    (hcol : ∀ j, M j i = if j = i then c else 0) :
    M.toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) =
      c • EuclideanSpace.single i (1 : ℝ) := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single,
    PiLp.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcol a]

private lemma toEuclideanLin_insertZero_of_zero_row {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {i : Fin (m + 1)} {c : ℝ}
    (hrow : ∀ j, M i j = if j = i then c else 0) (x : EuclideanSpace ℝ (Fin m)) :
    M.toEuclideanLin (insertZero i x) =
      insertZero i ((M.submatrix i.succAbove i.succAbove).toEuclideanLin x) := by
  ext a
  have hsum : (M.toEuclideanLin (insertZero i x)) a =
      ∑ l : Fin m, M a (i.succAbove l) * x l := by
    change ∑ b : Fin (m + 1), M a b * insertZero i x b = _
    rw [Fin.sum_univ_succAbove _ i]
    simp [insertZero_apply_same, insertZero_apply_succAbove]
  rw [hsum]
  refine Fin.succAboveCases i ?_ ?_ a
  · simp only [insertZero_apply_same]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hrow (i.succAbove l), ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne i l)),
      zero_mul]
  · intro s
    simp only [insertZero_apply_succAbove, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]

/-- **Eigenvalue insertion for a symmetric matrix with a decoupled coordinate**: if row `i` and
column `i` of a real symmetric `(m + 1) × (m + 1)` matrix `M` vanish off the diagonal and have
diagonal entry `c`, then the ascending eigenvalues of `M` are obtained by inserting `c` at any
index `k` separating the ascending eigenvalues `μ'` of the principal submatrix `Mhat` into
`μ' j ≤ c` (`j < k`) and `c ≤ μ' j` (`k ≤ j`). -/
theorem eigenvaluesInc_insert_of_zero_rowCol {m : ℕ}
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : M.IsHermitian)
    (i : Fin (m + 1)) (c : ℝ)
    (hrow : ∀ j, M i j = if j = i then c else 0)
    (hcol : ∀ j, M j i = if j = i then c else 0)
    (k : Fin (m + 1))
    (hk_lt : ∀ j : Fin m, (j : ℕ) < k.1 →
      (hM.submatrix i.succAbove).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) ≤ c)
    (hk_ge : ∀ j : Fin m, k.1 ≤ (j : ℕ) →
      c ≤ (hM.submatrix i.succAbove).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j))
    (r : Fin (m + 1)) :
    hM.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm r) =
      k.insertNth (α := fun _ ↦ ℝ) c
        (fun j : Fin m ↦
          (hM.submatrix i.succAbove).eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)) r := by
  let Mhat : Matrix (Fin m) (Fin m) ℝ := M.submatrix i.succAbove i.succAbove
  have hMhat : Mhat.IsHermitian := hM.submatrix i.succAbove
  let μ' : Fin m → ℝ := fun j ↦ hMhat.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j)
  have hμ'_mono : Monotone μ' := fun _ _ hjl ↦ hMhat.eigenvaluesInc_mono (Fin.le_def.mpr hjl)
  let d : Fin (m + 1) → ℝ := k.insertNth (α := fun _ ↦ ℝ) c μ'
  have hd_mono : Monotone d := monotone_insertNth_of_split hμ'_mono hk_lt hk_ge
  let hThat := isSymmetric_toEuclideanLin_iff.mpr hMhat
  let bhat := hThat.eigenvectorBasis finrank_euclideanSpace
  let e_m : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    (finCongr (Fintype.card_fin m).symm).trans Fin.revPerm
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun j ↦ bhat (e_m j)
  have hu_on : Orthonormal ℝ u := bhat.orthonormal.comp e_m e_m.injective
  have hu_eig : ∀ j : Fin m, Mhat.toEuclideanLin (u j) = μ' j • u j := fun j ↦ by
    have hb := hThat.apply_eigenvectorBasis finrank_euclideanSpace (e_m j)
    have heig : hThat.eigenvalues finrank_euclideanSpace (e_m j) = μ' j := by
      simp only [μ', IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, e_m,
        Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply]
    simpa only [u, heig, RCLike.ofReal_real_eq_id, id_eq] using hb
  let ei : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i (1 : ℝ)
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    k.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1))) ei (fun j ↦ insertZero i (u j))
  have hv_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    refine Fin.succAboveCases k ?_ ?_ a
    · refine Fin.succAboveCases k ?_ ?_ b
      · simp [v, ei]
      · intro j₂
        have hne : k ≠ k.succAbove j₂ := (Fin.succAbove_ne k j₂).symm
        simp [v, ei, hne, inner_single_insertZero]
    · intro j₁
      refine Fin.succAboveCases k ?_ ?_ b
      · have hne : k.succAbove j₁ ≠ k := Fin.succAbove_ne k j₁
        simp [v, ei, hne, inner_insertZero_single]
      · intro j₂
        simp only [v, Fin.insertNth_apply_succAbove, inner_insertZero]
        have hinj : (k.succAbove j₁ = k.succAbove j₂) ↔ j₁ = j₂ :=
          (Fin.strictMono_succAbove k).injective.eq_iff
        simp only [hinj]
        exact orthonormal_iff_ite.mp hu_on j₁ j₂
  have hv_eig : ∀ s : Fin (m + 1), M.toEuclideanLin (v s) = d s • v s := fun s ↦ by
    by_cases hs : s = k
    · subst hs
      simp only [v, d, Fin.insertNth_apply_same]
      exact toEuclideanLin_single_of_zero_col hcol
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hs
      simp only [v, d, Fin.insertNth_apply_succAbove]
      rw [toEuclideanLin_insertZero_of_zero_row hrow (u j), hu_eig j, insertZero_smul]
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a s ↦ (v s).ofLp a
  have hQQ : Qᴴ * Q = 1 := by
    ext s₁ s₂
    have hin : (Qᴴ * Q) s₁ s₂ = ⟪v s₁, v s₂⟫_ℝ := by
      simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hin, orthonormal_iff_ite.mp hv_on s₁ s₂, Matrix.one_apply]
  have hQ_unitary : Q ∈ Matrix.unitaryGroup (Fin (m + 1)) ℝ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by simpa [star_eq_conjTranspose] using hQQ)
  have hMQ_mul : M * Q = Q * Matrix.diagonal d := by
    ext a s
    have hcol_s : (M * Q) a s = (M.toEuclideanLin (v s)).ofLp a := by
      simp [Q, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hcol_s, hv_eig s]
    simp [Q, Matrix.mul_diagonal, mul_comm]
  have hMQ : IsEigenbasisMatrix M Q d := by
    refine ⟨hQ_unitary, ?_⟩
    calc Qᴴ * M * Q = Qᴴ * (M * Q) := by rw [Matrix.mul_assoc]
      _ = Qᴴ * (Q * Matrix.diagonal d) := by rw [hMQ_mul]
      _ = (Qᴴ * Q) * Matrix.diagonal d := by rw [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hQQ, Matrix.one_mul]
  have heig_eq := eigenvaluesInc_of_eigenbasis hd_mono hMQ r
  have hcongr := congrFun (IsHermitian.eigenvaluesInc_congr rfl hM hMQ.isHermitian)
    (Fin.cast (Fintype.card_fin (m + 1)).symm r)
  exact hcongr.trans heig_eq

end EigenvalueInsertion

section TildeFRankOneBoundary

private lemma tildeF_mem_polytopeF_of_strictMono {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (p : EuclideanSpace ℝ (Fin n)) :
    tildeF lam p ∈ polytopeF lam :=
  tildeF_mem_polytopeF_of_mono hlam.monotone p

private lemma rankOnePerturb_diagonal_insertZero_row {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) :
    rankOnePerturb (Matrix.diagonal lam) (insertZero i q) i j = if j = i then lam i else 0 := by
  by_cases hij : j = i
  · subst hij
    simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_same]
  · simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_same, hij, Ne.symm hij]

private lemma rankOnePerturb_diagonal_insertZero_col {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) :
    rankOnePerturb (Matrix.diagonal lam) (insertZero i q) j i = if j = i then lam i else 0 := by
  by_cases hij : j = i
  · subst hij
    simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_same]
  · simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_same, hij]

private lemma rankOnePerturb_diagonal_insertZero_submatrix {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) :
    (rankOnePerturb (Matrix.diagonal lam) (insertZero i q)).submatrix i.succAbove i.succAbove =
      rankOnePerturb (Matrix.diagonal (lam ∘ i.succAbove)) q := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_succAbove]
  · have hab' : i.succAbove a ≠ i.succAbove b := (Fin.strictMono_succAbove i).injective.ne hab
    simp [rankOnePerturb_def, Matrix.vecMulVec_apply, insertZero_apply_succAbove, hab, hab']

private lemma tildeF_insertZero_eq_of_split {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (i k : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n))
    (hk_lt : ∀ j : Fin n, (j : ℕ) < k.1 → tildeF (lam ∘ i.succAbove) q j ≤ lam i)
    (hk_ge : ∀ j : Fin n, k.1 ≤ (j : ℕ) → lam i ≤ tildeF (lam ∘ i.succAbove) q j) :
    tildeF lam (insertZero i q) =
      WithLp.toLp 2 (k.insertNth (α := fun _ ↦ ℝ) (lam i) (tildeF (lam ∘ i.succAbove) q).ofLp) := by
  let M := rankOnePerturb (Matrix.diagonal lam) (insertZero i q)
  have hM : M.IsHermitian :=
    isHermitian_rankOnePerturb (Matrix.isHermitian_diagonal lam) (insertZero i q)
  have hsub := rankOnePerturb_diagonal_insertZero_submatrix lam i q
  have hμ'_j : ∀ j : Fin n,
      (hM.submatrix i.succAbove).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j) =
        (tildeF (lam ∘ i.succAbove) q).ofLp j := fun j ↦ by
    simp only [tildeF_def, mapF_apply]
    exact congrFun (IsHermitian.eigenvaluesInc_congr hsub _ _) _
  ext r
  simp only [tildeF_def, mapF_apply]
  rw [eigenvaluesInc_insert_of_zero_rowCol hM i (lam i)
    (fun j ↦ rankOnePerturb_diagonal_insertZero_row lam i j q)
    (fun j ↦ rankOnePerturb_diagonal_insertZero_col lam i j q) k
    (fun j hj ↦ by rw [hμ'_j j]; exact hk_lt j hj)
    (fun j hj ↦ by rw [hμ'_j j]; exact hk_ge j hj) r]
  have hμ'_fun : (fun j : Fin n ↦
      (hM.submatrix i.succAbove).eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)) =
      (tildeF (lam ∘ i.succAbove) q).ofLp := funext hμ'_j
  rw [hμ'_fun]
  simp only [tildeF_def]

/-- On the first orthant face (`i = 0`), `tildeF lam (insertZero 0 q)` fixes the smallest
eigenvalue `lam 0` and acts on the remaining coordinates via `tildeF (lam ∘ Fin.succ) q`. -/
theorem tildeF_insertZero_zero {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (q : EuclideanSpace ℝ (Fin n)) :
    tildeF lam (insertZero 0 q) =
      WithLp.toLp 2 (Fin.cons (lam 0) (tildeF (lam ∘ Fin.succ) q).ofLp) := by
  have hk_ge : ∀ j : Fin n, (0 : Fin (n + 1)).1 ≤ (j : ℕ) →
      lam 0 ≤ tildeF (lam ∘ (0 : Fin (n + 1)).succAbove) q j := fun j _ ↦ by
    have hmem : tildeF (lam ∘ Fin.succ) q ∈ polytopeF (lam ∘ Fin.succ) :=
      tildeF_mem_polytopeF_of_strictMono (hlam.comp Fin.strictMono_succ) q
    have hlow : (lam ∘ Fin.succ) j ≤ tildeF (lam ∘ Fin.succ) q j := (hmem j).1
    have h0le : lam 0 ≤ lam j.succ := hlam.monotone (Fin.zero_le j.succ)
    simpa [Fin.succAbove_zero] using h0le.trans hlow
  rw [tildeF_insertZero_eq_of_split 0 0 q (fun _ h ↦ absurd h (by simp)) hk_ge]
  ext r
  simp [Fin.insertNth_zero', Fin.succAbove_zero]

/-- `tildeF lam (insertZero 0 q)` lies in the facet `{μ ∈ polytopeF lam | μ 0 = lam 0}`. -/
theorem tildeF_insertZero_zero_mem {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (q : EuclideanSpace ℝ (Fin n)) :
    tildeF lam (insertZero 0 q) ∈ {μ ∈ polytopeF lam | μ 0 = lam 0} := by
  refine ⟨tildeF_mem_polytopeF_of_strictMono hlam (insertZero 0 q), ?_⟩
  rw [tildeF_insertZero_zero hlam q]
  simp

private lemma tildeF_insertZero_succ_split {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (hi : 0 < i.1) (q : EuclideanSpace ℝ (Fin n)) :
    let μ' := tildeF (lam ∘ i.succAbove) q
    (∀ j : Fin n, (j : ℕ) < i.1 - 1 → μ' j ≤ lam i) ∧
    (∀ j : Fin n, i.1 - 1 < (j : ℕ) → lam i ≤ μ' j) := by
  intro μ'
  let iPrev : Fin n := ⟨i.1 - 1, by lia⟩
  have hlamHat : StrictMono (lam ∘ i.succAbove) := hlam.comp (Fin.strictMono_succAbove i)
  have hmem : μ' ∈ polytopeF (lam ∘ i.succAbove) := tildeF_mem_polytopeF_of_strictMono hlamHat q
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj1 : j.1 + 1 < n := by lia
    have hup : μ' j ≤ (lam ∘ i.succAbove) ⟨j.1 + 1, hj1⟩ := (hmem j).2 hj1
    have hle : (⟨j.1 + 1, hj1⟩ : Fin n) ≤ iPrev := Fin.le_def.mpr (by dsimp [iPrev]; lia)
    have hprev_eq : i.succAbove iPrev = ⟨i.1 - 1, by lia⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [iPrev]; lia))]
      ext; rfl
    have hlt_i : (lam ∘ i.succAbove) iPrev < lam i := by
      simp only [Function.comp_apply, hprev_eq]
      exact hlam (Fin.lt_def.mpr (by dsimp; lia))
    exact hup.trans ((hlamHat.monotone hle).trans hlt_i.le)
  · have hsucc_lt : iPrev.1 + 1 < n := by dsimp [iPrev]; lia
    let iNext : Fin n := ⟨iPrev.1 + 1, hsucc_lt⟩
    have hnext_eq : i.succAbove iNext = ⟨i.1 + 1, by lia⟩ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [iNext, iPrev]; lia))]
      ext; dsimp [iNext, iPrev]; lia
    have hgt_i : lam i < (lam ∘ i.succAbove) iNext := by
      simp only [Function.comp_apply, hnext_eq]
      exact hlam (Fin.lt_def.mpr (by dsimp; lia))
    have hle : iNext ≤ j := Fin.le_def.mpr (by dsimp [iNext, iPrev]; lia)
    exact hgt_i.le.trans ((hlamHat.monotone hle).trans (hmem j).1)

/-- **Face creasing for `tildeF` (first branch, `i > 0`)**: when the `(i - 1)`-th reduced
eigenvalue is at most `lam i`, `lam i` is inserted at index `i`. -/
theorem tildeF_insertZero_succ_of_le {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (hi : 0 < i.1) (q : EuclideanSpace ℝ (Fin n))
    (hle : tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩ ≤ lam i) :
    tildeF lam (insertZero i q) =
      WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) (lam i) (tildeF (lam ∘ i.succAbove) q).ofLp) := by
  obtain ⟨hlt, hgt⟩ := tildeF_insertZero_succ_split hlam i hi q
  refine tildeF_insertZero_eq_of_split i i q (fun j hj ↦ ?_) (fun j hj ↦ hgt j (by lia))
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hj) with hj' | hj'
  · exact hlt j hj'
  · have hjeq : j = ⟨i.1 - 1, by lia⟩ := Fin.ext hj'
    simpa [hjeq] using hle

/-- Membership of `tildeF lam (insertZero i q)` in `{μ ∈ polytopeF lam | μ i = lam i}` in the
first creasing branch (`i > 0`). -/
theorem tildeF_insertZero_succ_of_le_mem {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (hi : 0 < i.1) (q : EuclideanSpace ℝ (Fin n))
    (hle : tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩ ≤ lam i) :
    tildeF lam (insertZero i q) ∈ {μ ∈ polytopeF lam | μ i = lam i} := by
  refine ⟨tildeF_mem_polytopeF_of_strictMono hlam (insertZero i q), ?_⟩
  rw [tildeF_insertZero_succ_of_le hlam i hi q hle]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (lam i) _

/-- **Face creasing for `tildeF` (second branch, `i > 0`)**: when `lam i` is at most the
`(i - 1)`-th reduced eigenvalue, `lam i` is inserted at index `i - 1`. -/
theorem tildeF_insertZero_succ_of_ge {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (hi : 0 < i.1) (q : EuclideanSpace ℝ (Fin n))
    (hge : lam i ≤ tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩) :
    tildeF lam (insertZero i q) =
      WithLp.toLp 2 ((⟨i.1 - 1, by lia⟩ : Fin (n + 1)).insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeF (lam ∘ i.succAbove) q).ofLp) := by
  obtain ⟨hlt, hgt⟩ := tildeF_insertZero_succ_split hlam i hi q
  refine tildeF_insertZero_eq_of_split i ⟨i.1 - 1, by lia⟩ q
    (fun j hj ↦ hlt j hj) (fun j hj ↦ ?_)
  rcases Nat.eq_or_lt_of_le hj with hj' | hj'
  · have hjeq : j = ⟨i.1 - 1, by lia⟩ := Fin.ext hj'.symm
    simpa [hjeq] using hge
  · exact hgt j hj'

/-- Membership of `tildeF lam (insertZero i q)` in
`{μ ∈ polytopeF lam | μ ⟨i.1 - 1, _⟩ = lam i}` in the second creasing branch (`i > 0`). -/
theorem tildeF_insertZero_succ_of_ge_mem {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (hi : 0 < i.1) (q : EuclideanSpace ℝ (Fin n))
    (hge : lam i ≤ tildeF (lam ∘ i.succAbove) q ⟨i.1 - 1, by lia⟩) :
    tildeF lam (insertZero i q) ∈
      {μ ∈ polytopeF lam | μ ⟨i.1 - 1, by lia⟩ = lam i} := by
  refine ⟨tildeF_mem_polytopeF_of_strictMono hlam (insertZero i q), ?_⟩
  rw [tildeF_insertZero_succ_of_ge hlam i hi q hge]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (⟨i.1 - 1, by lia⟩ : Fin (n + 1)) (lam i) _

end TildeFRankOneBoundary

section TildeGBorderedBoundary

private lemma tildeG_mem_polytopeG_of_strictMono {n : ℕ} {lam : Fin n → ℝ}
    (hlam : StrictMono lam) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    tildeG lam (q, c) ∈ polytopeG lam := by
  let D := Matrix.diagonal lam
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal lam
  have hfwd := cauchy_interlacing_forward hD q c
  have heig : (fun i : Fin n ↦ hD.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)) = lam := by
    ext i
    rw [hD.eigenvaluesInc_diagonal hlam.monotone]
    rfl
  simpa only [tildeG_def, heig] using hfwd

private lemma borderedMatrix_apply_castSucc_castSucc {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) (r s : Fin m) :
    borderedMatrix S v c (Fin.castSucc r) (Fin.castSucc s) = S r s := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_castSucc_last {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) (r : Fin m) :
    borderedMatrix S v c (Fin.castSucc r) (Fin.last m) = v r := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_last_castSucc {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) (s : Fin m) :
    borderedMatrix S v c (Fin.last m) (Fin.castSucc s) = v s := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma borderedMatrix_apply_last_last {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    borderedMatrix S v c (Fin.last m) (Fin.last m) = c := by
  simp [borderedMatrix_def, Matrix.reindex_apply, Matrix.fromBlocks]

private lemma castSucc_succAbove_castSucc {n : ℕ} (i : Fin (n + 1)) (r : Fin n) :
    (Fin.castSucc i).succAbove (Fin.castSucc r) = Fin.castSucc (i.succAbove r) := by
  by_cases h : Fin.castSucc (Fin.castSucc r) < Fin.castSucc i
  · have hr : Fin.castSucc r < i := Fin.lt_def.mpr (Fin.lt_def.mp h)
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ hr]
  · have hle : Fin.castSucc i ≤ Fin.castSucc (Fin.castSucc r) := Fin.not_lt.mp h
    have hr : i ≤ Fin.castSucc r := Fin.le_def.mpr (Fin.le_def.mp hle)
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hr]
    rfl

private lemma castSucc_succAbove_last {n : ℕ} (i : Fin (n + 1)) :
    (Fin.castSucc i).succAbove (Fin.last n) = Fin.last (n + 1) := by
  have hle : Fin.castSucc i ≤ Fin.castSucc (Fin.last n) := Fin.le_def.mpr (by simp; lia)
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  rfl

private lemma borderedMatrix_diagonal_insertZero_row {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    borderedMatrix (Matrix.diagonal lam) (insertZero i q) c (Fin.castSucc i) j =
      if j = Fin.castSucc i then lam i else 0 := by
  refine Fin.lastCases ?_ ?_ j
  · simp [borderedMatrix_apply_castSucc_last, insertZero_apply_same,
      (Fin.castSucc_lt_last i).ne']
  · intro r
    by_cases hri : r = i
    · subst hri
      simp [borderedMatrix_apply_castSucc_castSucc]
    · have hne : Fin.castSucc r ≠ Fin.castSucc i := Fin.castSucc_inj.ne.mpr hri
      simp [borderedMatrix_apply_castSucc_castSucc, hne, Ne.symm hri]

private lemma borderedMatrix_diagonal_insertZero_col {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (j : Fin (n + 2)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    borderedMatrix (Matrix.diagonal lam) (insertZero i q) c j (Fin.castSucc i) =
      if j = Fin.castSucc i then lam i else 0 := by
  refine Fin.lastCases ?_ ?_ j
  · simp [borderedMatrix_apply_last_castSucc, insertZero_apply_same,
      (Fin.castSucc_lt_last i).ne']
  · intro r
    by_cases hri : r = i
    · subst hri
      simp [borderedMatrix_apply_castSucc_castSucc]
    · have hne : Fin.castSucc r ≠ Fin.castSucc i := Fin.castSucc_inj.ne.mpr hri
      simp [borderedMatrix_apply_castSucc_castSucc, hri, hne]

private lemma borderedMatrix_diagonal_insertZero_submatrix {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    (borderedMatrix (Matrix.diagonal lam) (insertZero i q) c).submatrix
        (Fin.castSucc i).succAbove (Fin.castSucc i).succAbove =
      borderedMatrix (Matrix.diagonal (lam ∘ i.succAbove)) q c := by
  ext a b
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · simp only [Matrix.submatrix_apply]
    rw [castSucc_succAbove_last]
    simp [borderedMatrix_apply_last_last]
  · intro s
    simp only [Matrix.submatrix_apply]
    rw [castSucc_succAbove_last, castSucc_succAbove_castSucc]
    simp [borderedMatrix_apply_last_castSucc, insertZero_apply_succAbove]
  · intro r
    simp only [Matrix.submatrix_apply]
    rw [castSucc_succAbove_last, castSucc_succAbove_castSucc]
    simp [borderedMatrix_apply_castSucc_last, insertZero_apply_succAbove]
  · intro r s
    simp only [Matrix.submatrix_apply]
    rw [castSucc_succAbove_castSucc, castSucc_succAbove_castSucc,
      borderedMatrix_apply_castSucc_castSucc, borderedMatrix_apply_castSucc_castSucc]
    by_cases hrs : r = s
    · subst hrs
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      rfl
    · have hrs' : i.succAbove r ≠ i.succAbove s := (Fin.strictMono_succAbove i).injective.ne hrs
      rw [Matrix.diagonal_apply_ne _ hrs'.symm, Matrix.diagonal_apply_ne _ (Ne.symm hrs)]

private lemma tildeG_insertZero_split {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    let μ' := tildeG (lam ∘ i.succAbove) (q, c)
    (∀ j : Fin (n + 1), (j : ℕ) < i.1 → μ' j ≤ lam i) ∧
    (∀ j : Fin (n + 1), i.1 < (j : ℕ) → lam i ≤ μ' j) := by
  intro μ'
  have hlamHat : StrictMono (lam ∘ i.succAbove) := hlam.comp (Fin.strictMono_succAbove i)
  have hmem : μ' ∈ polytopeG (lam ∘ i.succAbove) :=
    tildeG_mem_polytopeG_of_strictMono hlamHat q c
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · let r : Fin n := ⟨j.1, by lia⟩
    have hjr : j = r.castSucc := Fin.ext rfl
    have hsucc_eq : i.succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [r]; lia))
    have hlt_i : (lam ∘ i.succAbove) r < lam i := by
      simp only [Function.comp_apply, hsucc_eq]
      exact hlam (Fin.lt_def.mpr (by dsimp [r]; lia))
    rw [hjr]
    exact (hmem r).1.trans hlt_i.le
  · let r : Fin n := ⟨j.1 - 1, by lia⟩
    have hjr : j = r.succ := Fin.ext (by dsimp [r]; lia)
    have hsucc_eq : i.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp [r]; lia))
    have hgt_i : lam i < (lam ∘ i.succAbove) r := by
      simp only [Function.comp_apply, hsucc_eq]
      exact hlam (Fin.lt_def.mpr (by dsimp [r]; lia))
    rw [hjr]
    exact hgt_i.le.trans (hmem r).2

private lemma tildeG_insertZero_eq_of_split {n : ℕ} {lam : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) (k : Fin (n + 2)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hk_lt : ∀ j : Fin (n + 1), (j : ℕ) < k.1 → tildeG (lam ∘ i.succAbove) (q, c) j ≤ lam i)
    (hk_ge : ∀ j : Fin (n + 1), k.1 ≤ (j : ℕ) → lam i ≤ tildeG (lam ∘ i.succAbove) (q, c) j) :
    tildeG lam (insertZero i q, c) =
      WithLp.toLp 2 (k.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeG (lam ∘ i.succAbove) (q, c)).ofLp) := by
  let M := borderedMatrix (Matrix.diagonal lam) (insertZero i q) c
  have hM : M.IsHermitian :=
    isHermitian_borderedMatrix (Matrix.isHermitian_diagonal lam) (insertZero i q) c
  have hsub := borderedMatrix_diagonal_insertZero_submatrix lam i q c
  have hμ'_j : ∀ j : Fin (n + 1),
      (hM.submatrix (Fin.castSucc i).succAbove).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (n + 1)).symm j) =
        (tildeG (lam ∘ i.succAbove) (q, c)).ofLp j := fun j ↦ by
    simp only [tildeG_def, mapG_apply]
    exact congrFun (IsHermitian.eigenvaluesInc_congr hsub _ _) _
  ext r
  simp only [tildeG_def, mapG_apply]
  rw [eigenvaluesInc_insert_of_zero_rowCol hM (Fin.castSucc i) (lam i)
    (fun j ↦ borderedMatrix_diagonal_insertZero_row lam i j q c)
    (fun j ↦ borderedMatrix_diagonal_insertZero_col lam i j q c) k
    (fun j hj ↦ by rw [hμ'_j j]; exact hk_lt j hj)
    (fun j hj ↦ by rw [hμ'_j j]; exact hk_ge j hj) r]
  have hμ'_fun : (fun j : Fin (n + 1) ↦
      (hM.submatrix (Fin.castSucc i).succAbove).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (n + 1)).symm j)) =
      (tildeG (lam ∘ i.succAbove) (q, c)).ofLp := funext hμ'_j
  rw [hμ'_fun]
  simp only [tildeG_def]

/-- **Face creasing for `tildeG` (first branch)**: when `μ' i ≤ lam i`, `lam i` is inserted at
index `i.succ`. -/
theorem tildeG_insertZero_of_le {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hle : tildeG (lam ∘ i.succAbove) (q, c) i ≤ lam i) :
    tildeG lam (insertZero i q, c) =
      WithLp.toLp 2 (i.succ.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeG (lam ∘ i.succAbove) (q, c)).ofLp) := by
  obtain ⟨hlt, hgt⟩ := tildeG_insertZero_split hlam i q c
  refine tildeG_insertZero_eq_of_split i i.succ q c (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Fin.val_succ] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
    · exact hlt j hj'
    · have hjeq : j = i := Fin.ext hj'
      simpa [hjeq] using hle
  · simp only [Fin.val_succ] at hj
    exact hgt j (Nat.lt_of_succ_le hj)

/-- Membership of `tildeG lam (insertZero i q, c)` in `{μ ∈ polytopeG lam | μ i.succ = lam i}`
in the first creasing branch. -/
theorem tildeG_insertZero_of_le_mem {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hle : tildeG (lam ∘ i.succAbove) (q, c) i ≤ lam i) :
    tildeG lam (insertZero i q, c) ∈ {μ ∈ polytopeG lam | μ i.succ = lam i} := by
  refine ⟨tildeG_mem_polytopeG_of_strictMono hlam (insertZero i q) c, ?_⟩
  rw [tildeG_insertZero_of_le hlam i q c hle]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i.succ (lam i) _

/-- **Face creasing for `tildeG` (second branch)**: when `lam i ≤ μ' i`, `lam i` is inserted at
index `i.castSucc`. -/
theorem tildeG_insertZero_of_ge {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hge : lam i ≤ tildeG (lam ∘ i.succAbove) (q, c) i) :
    tildeG lam (insertZero i q, c) =
      WithLp.toLp 2 (i.castSucc.insertNth (α := fun _ ↦ ℝ) (lam i)
        (tildeG (lam ∘ i.succAbove) (q, c)).ofLp) := by
  obtain ⟨hlt, hgt⟩ := tildeG_insertZero_split hlam i q c
  refine tildeG_insertZero_eq_of_split i i.castSucc q c (fun j hj ↦ hlt j hj) (fun j hj ↦ ?_)
  simp only [Fin.val_castSucc] at hj
  rcases Nat.eq_or_lt_of_le hj with hj' | hj'
  · have hjeq : j = i := Fin.ext hj'.symm
    simpa [hjeq] using hge
  · exact hgt j hj'

/-- Membership of `tildeG lam (insertZero i q, c)` in `{μ ∈ polytopeG lam | μ i.castSucc = lam i}`
in the second creasing branch. -/
theorem tildeG_insertZero_of_ge_mem {n : ℕ} {lam : Fin (n + 1) → ℝ} (hlam : StrictMono lam)
    (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (hge : lam i ≤ tildeG (lam ∘ i.succAbove) (q, c) i) :
    tildeG lam (insertZero i q, c) ∈ {μ ∈ polytopeG lam | μ i.castSucc = lam i} := by
  refine ⟨tildeG_mem_polytopeG_of_strictMono hlam (insertZero i q) c, ?_⟩
  rw [tildeG_insertZero_of_ge hlam i q c hge]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i.castSucc (lam i) _

end TildeGBorderedBoundary

/-- Reinserting a deleted coordinate recovers the original Euclidean vector. -/
theorem insertNth_removeIdx_of_apply_eq {m : ℕ} (k : Fin (m + 1))
    {μ : EuclideanSpace ℝ (Fin (m + 1))} {c : ℝ} (hk : μ k = c) :
    WithLp.toLp 2 (k.insertNth (α := fun _ ↦ ℝ) c (removeIdx k μ).ofLp) = μ :=
  WithLp.ofLp_injective 2
    ((Fin.insertNth_eq_iff (α := fun _ ↦ ℝ)).mpr ⟨hk.symm, rfl⟩)

/-- Equal insertions in adjacent slots determine the same remaining coordinates. -/
theorem eq_of_insertNth_castSucc_eq_succ {m : ℕ} (k₀ : Fin m) (c : ℝ)
    {x y : Fin m → ℝ}
    (h : k₀.castSucc.insertNth (α := fun _ ↦ ℝ) c x =
      k₀.succ.insertNth (α := fun _ ↦ ℝ) c y) : x = y := by
  ext j
  by_cases hjk : j = k₀
  · subst hjk
    have h1 := congrFun h j.castSucc
    have h2 := congrFun h j.succ
    have hs1 : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
    have hs2 : j.succ.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    rw [Fin.insertNth_apply_same, ← hs2, Fin.insertNth_apply_succAbove] at h1
    rw [← hs1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h2
    exact h2.trans h1
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 := congrFun h j.castSucc
      have hlt_nat : j.1 < k₀.1 := Fin.lt_def.mp hlt
      have hs1 : k₀.castSucc.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt k₀.castSucc j (Fin.lt_def.mpr (by simp; lia))
      have hs2 : k₀.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt k₀.succ j (Fin.lt_def.mpr (by simp; lia))
      conv_lhs at h1 => rw [← hs1, Fin.insertNth_apply_succAbove]
      conv_rhs at h1 => rw [← hs2, Fin.insertNth_apply_succAbove]
      exact h1
    · have h1 := congrFun h j.succ
      have hgt_nat : k₀.1 < j.1 := Fin.lt_def.mp hgt
      have hs1 : k₀.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc k₀.castSucc j (Fin.le_def.mpr (by simp; lia))
      have hs2 : k₀.succ.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc k₀.succ j (Fin.le_def.mpr (by simp; lia))
      conv_lhs at h1 => rw [← hs1, Fin.insertNth_apply_succAbove]
      conv_rhs at h1 => rw [← hs2, Fin.insertNth_apply_succAbove]
      exact h1

/-- Insertions in either of two adjacent slots determine the same remaining vector. -/
theorem eq_of_insertNth_pair_eq {m : ℕ} (k₀ : Fin m) (c : ℝ)
    {k k' : Fin (m + 1)}
    (hk : k = k₀.castSucc ∨ k = k₀.succ) (hk' : k' = k₀.castSucc ∨ k' = k₀.succ)
    {x y : Fin m → ℝ}
    (h : k.insertNth (α := fun _ ↦ ℝ) c x = k'.insertNth (α := fun _ ↦ ℝ) c y) :
    x = y := by
  rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
  · ext j
    simpa using congrFun h (k₀.castSucc.succAbove j)
  · exact eq_of_insertNth_castSucc_eq_succ k₀ c h
  · exact (eq_of_insertNth_castSucc_eq_succ k₀ c h.symm).symm
  · ext j
    simpa using congrFun h (k₀.succ.succAbove j)


end RealRooted.LeiteTomei
