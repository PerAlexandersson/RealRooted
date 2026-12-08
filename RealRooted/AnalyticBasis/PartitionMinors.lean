/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import RealRooted.AnalyticBasis.Basic
import RealRooted.AnalyticBasis.Schur
public import TauCeti.Combinatorics.Young.BetaNumbers
import Mathlib.Tactic.Ring

/-!
# Partition minors of coefficient matrices and Wronskians

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source: `Papers/arxiv_2601_19998/Defs.lean`.
Reference: Pablo Díaz and Esmeralda Mainar, *Total Positivity of Analytic Bases
through Symmetric Functions*, arXiv:2601.19998. The source preprint is
copyright © 2026 Pablo Díaz and Esmeralda Mainar, CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/); no endorsement is implied.

The paper's term “TP” means nonnegative minors. We use `IsTotallyNonnegSystemOn`
and the existing `Matrix.IsTotallyNonnegRect` predicate throughout.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace RealRooted.AnalyticBasis

/-- Strictly increasing embedding `Fin j ↪o ℕ` selecting the columns
`μ.rowLen (j - 1 - c) + c` (0-indexed version of `λ_j + 1, …, λ_1 + j`). -/
def partitionColEmb (j : ℕ) (μ : YoungDiagram) : Fin j ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun c ↦ μ.rowLen (j - 1 - c.1) + c.1) fun a b hab ↦ by
    have hrow : μ.rowLen (j - 1 - a.1) ≤ μ.rowLen (j - 1 - b.1) :=
      μ.rowLen_anti _ _ (by lia)
    change a.1 < b.1 at hab
    change μ.rowLen (j - 1 - a.1) + a.1 < μ.rowLen (j - 1 - b.1) + b.1
    lia

/-- Entry formula for `partitionColEmb`. -/
@[simp, grind =]
theorem partitionColEmb_apply (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c = μ.rowLen (j - 1 - c.1) + c.1 :=
  rfl

/-- For the empty partition, `partitionColEmb j ⊥` is the canonical inclusion into `ℕ`. -/
theorem partitionColEmb_bot (j : ℕ) (c : Fin j) :
    partitionColEmb j ⊥ c = c.1 := by
  simp

/-- `partitionColEmb j μ c` coincides with the beta-number `μ.betaNumber j (j - 1 - c)`. -/
theorem partitionColEmb_eq_betaNumber (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c = μ.betaNumber j (j - 1 - c.1) := by
  rw [partitionColEmb_apply, YoungDiagram.betaNumber_def]
  congr 1
  lia

/-- Upper bound `partitionColEmb j μ c ≤ μ.rowLen 0 + c`. -/
theorem partitionColEmb_le (j : ℕ) (μ : YoungDiagram) (c : Fin j) :
    partitionColEmb j μ c ≤ μ.rowLen 0 + c.1 := by
  have hrow : μ.rowLen (j - 1 - c.1) ≤ μ.rowLen 0 := μ.rowLen_anti 0 _ (Nat.zero_le _)
  rw [partitionColEmb_apply]
  lia

/-- When `μ.rowLen 0 + j ≤ n`, every column index in `partitionColEmb j μ` lies below `n`. -/
theorem partitionColEmb_lt {n j : ℕ} {μ : YoungDiagram} (hμ : μ.rowLen 0 + j ≤ n) (c : Fin j) :
    partitionColEmb j μ c < n :=
  lt_of_le_of_lt (partitionColEmb_le j μ c) (by lia)

/-- Order embedding `Fin j ↪o Fin n` selecting the partition columns `λ_j + 1, …, λ_1 + j` inside
`Fin n` when `μ.rowLen 0 + j ≤ n`. -/
def partitionFinColEmb {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    Fin j ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨partitionColEmb j μ c, partitionColEmb_lt hμ c⟩)
    fun _ _ hab ↦ (partitionColEmb j μ).strictMono hab

/-- Definitional value of `partitionFinColEmb`. -/
theorem partitionFinColEmb_apply {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n)
    (c : Fin j) :
    partitionFinColEmb j μ hμ c = ⟨μ.rowLen (j - 1 - c.1) + c.1, partitionColEmb_lt hμ c⟩ :=
  rfl

/-- Natural-number value of `partitionFinColEmb`. -/
@[simp, grind =]
theorem val_partitionFinColEmb {n : ℕ} (j : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n)
    (c : Fin j) :
    (partitionFinColEmb j μ hμ c : ℕ) = μ.rowLen (j - 1 - c.1) + c.1 :=
  rfl

/-- For the empty partition, `partitionFinColEmb` agrees with `initialColEmb`. -/
@[simp]
theorem partitionFinColEmb_bot {n : ℕ} (j : ℕ) (hμ : (⊥ : YoungDiagram).rowLen 0 + j ≤ n) :
    partitionFinColEmb j ⊥ hμ = initialColEmb j (by simpa using hμ) := by
  ext c
  simp

/-- The `j × j` partition minor `B[i, λ]` of a matrix `B : Matrix (Fin n) ℕ R`, on rows
`i - j, …, i - 1` and partition columns `partitionColEmb j μ`. -/
noncomputable def infinitePartitionMinor {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) : R :=
  (B.submatrix (initialRowEmb j i hji hin) (partitionColEmb j μ)).det

/-- Definitional unfolding of `infinitePartitionMinor`. -/
theorem infinitePartitionMinor_def {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor B j i hji hin μ =
      (B.submatrix (initialRowEmb j i hji hin) (partitionColEmb j μ)).det :=
  rfl

/-- For `j = 0`, `infinitePartitionMinor` is `1`. -/
@[simp]
theorem infinitePartitionMinor_zero {n : ℕ} {R : Type*} [CommRing R] (B : Matrix (Fin n) ℕ R)
    (i : ℕ) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor B 0 i (Nat.zero_le i) hin μ = 1 := by
  simp [infinitePartitionMinor_def]

/-- If `B` vanishes from column `m` onward and `m < μ.rowLen 0 + j` with `0 < j`, then
`infinitePartitionMinor B j i hji hin μ = 0`. -/
theorem infinitePartitionMinor_eq_zero_of_cols_zero {n : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) ℕ R} {m : ℕ} (hB : ∀ r : Fin n, ∀ k : ℕ, m ≤ k → B r k = 0)
    {j i : ℕ} (hj : 0 < j) (hji : j ≤ i) (hin : i ≤ n) {μ : YoungDiagram}
    (hμ : m < μ.rowLen 0 + j) :
    infinitePartitionMinor B j i hji hin μ = 0 := by
  rw [infinitePartitionMinor_def]
  let c₀ : Fin j := ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩
  refine Matrix.det_eq_zero_of_column_eq_zero c₀ fun r ↦ ?_
  rw [Matrix.submatrix_apply]
  refine hB _ _ ?_
  simp only [partitionColEmb_apply, c₀, Nat.sub_self]
  lia

/-- Every `infinitePartitionMinor` of a totally nonnegative matrix is nonnegative. -/
theorem infinitePartitionMinor_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {B : Matrix (Fin n) ℕ R} (hB : B.IsTotallyNonnegRect) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (μ : YoungDiagram) :
    0 ≤ infinitePartitionMinor B j i hji hin μ :=
  hB (initialRowEmb j i hji hin).strictMono (partitionColEmb j μ).strictMono

/-- The `j × j` partition minor `A[i, λ]` of an `n × n` matrix `A`, for `j ≤ i ≤ n` and
`μ.rowLen 0 + j ≤ n`. -/
noncomputable def finitePartitionMinor {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram)
    (hμ : μ.rowLen 0 + j ≤ n) : R :=
  (A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ)).det

/-- Definitional unfolding of `finitePartitionMinor`. -/
theorem finitePartitionMinor_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor A j i hji hin μ hμ =
      (A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ)).det :=
  rfl

/-- For `j = 0`, `finitePartitionMinor` is `1`. -/
@[simp]
theorem finitePartitionMinor_zero {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : ℕ) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + 0 ≤ n) :
    finitePartitionMinor A 0 i (Nat.zero_le i) hin μ hμ = 1 := by
  simp [finitePartitionMinor_def]

/-- For the empty partition, `finitePartitionMinor` reduces to `initialMinor`. -/
@[simp]
theorem finitePartitionMinor_bot {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (hμ : (⊥ : YoungDiagram).rowLen 0 + j ≤ n) :
    finitePartitionMinor A j i hji hin ⊥ hμ = initialMinor A j i hji hin := by
  rw [finitePartitionMinor_def, initialMinor_def, partitionFinColEmb_bot]

/-- When `μ.rowLen 0 + j ≤ n`, `infinitePartitionMinor` agrees with `finitePartitionMinor` on
any matching `n × n` leading block. -/
theorem infinitePartitionMinor_eq_finitePartitionMinor {n : ℕ} {R : Type*} [CommRing R]
    {B : Matrix (Fin n) ℕ R} {A : Matrix (Fin n) (Fin n) R}
    (hBA : ∀ r c : Fin n, B r c.1 = A r c)
    (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    infinitePartitionMinor B j i hji hin μ = finitePartitionMinor A j i hji hin μ hμ := by
  rw [infinitePartitionMinor_def, finitePartitionMinor_def]
  congr 1
  ext r c
  exact hBA (initialRowEmb j i hji hin r) (partitionFinColEmb j μ hμ c)

/-- Right multiplication by a diagonal matrix scales `finitePartitionMinor` by the product of the
selected diagonal entries. -/
theorem finitePartitionMinor_mul_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (d : Fin n → R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor (A * Matrix.diagonal d) j i hji hin μ hμ =
      (∏ c : Fin j, d (partitionFinColEmb j μ hμ c)) *
        finitePartitionMinor A j i hji hin μ hμ := by
  rw [finitePartitionMinor_def, finitePartitionMinor_def]
  have hsub : (A * Matrix.diagonal d).submatrix (initialRowEmb j i hji hin)
        (partitionFinColEmb j μ hμ) =
      A.submatrix (initialRowEmb j i hji hin) (partitionFinColEmb j μ hμ) *
        Matrix.diagonal (fun c : Fin j ↦ d (partitionFinColEmb j μ hμ c)) := by
    ext r c
    simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- The factorial normalizing constant
`C_λ = λ_j! (λ_{j-1} + 1)! ⋯ (λ_1 + j - 1)! = ∏_{c < j} (μ.rowLen (j - 1 - c) + c)!`. -/
def partitionFactorialProd (j : ℕ) (μ : YoungDiagram) : ℕ :=
  ∏ c : Fin j, (μ.rowLen (j - 1 - c.1) + c.1).factorial

/-- Definitional unfolding of `partitionFactorialProd`. -/
theorem partitionFactorialProd_def (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ = ∏ c : Fin j, (μ.rowLen (j - 1 - c.1) + c.1).factorial :=
  rfl

/-- `partitionFactorialProd` written as the product over beta-numbers `(μ.betaNumber j r)!`. -/
theorem partitionFactorialProd_eq_prod_betaNumber (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ = ∏ r : Fin j, (μ.betaNumber j r.1).factorial := by
  rw [partitionFactorialProd_def]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun c ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev, YoungDiagram.betaNumber_def]
  rw [show j - (c.1 + 1) = j - 1 - c.1 by lia, show j - 1 - (j - 1 - c.1) = c.1 by lia]

/-- For `j = 0`, `partitionFactorialProd` is `1`. -/
@[simp]
theorem partitionFactorialProd_zero (μ : YoungDiagram) :
    partitionFactorialProd 0 μ = 1 := by
  simp [partitionFactorialProd_def]

/-- For `j = 1`, `partitionFactorialProd` is `(μ.rowLen 0)!`. -/
@[simp]
theorem partitionFactorialProd_one (μ : YoungDiagram) :
    partitionFactorialProd 1 μ = (μ.rowLen 0).factorial := by
  simp [partitionFactorialProd_def]

/-- `partitionFactorialProd j μ` is always strictly positive. -/
theorem partitionFactorialProd_pos (j : ℕ) (μ : YoungDiagram) :
    0 < partitionFactorialProd j μ :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- `partitionFactorialProd j μ` is never zero. -/
theorem partitionFactorialProd_ne_zero (j : ℕ) (μ : YoungDiagram) :
    partitionFactorialProd j μ ≠ 0 :=
  (partitionFactorialProd_pos j μ).ne'

/-- Cast to `ℝ`, `partitionFactorialProd j μ` is strictly positive. -/
theorem partitionFactorialProd_cast_pos (j : ℕ) (μ : YoungDiagram) :
    0 < (partitionFactorialProd j μ : ℝ) :=
  Nat.cast_pos.mpr (partitionFactorialProd_pos j μ)

/-- Over any characteristic-zero semiring, `(partitionFactorialProd j μ : R) ≠ 0`. -/
theorem partitionFactorialProd_cast_ne_zero {R : Type*} [Semiring R] [CharZero R]
    (j : ℕ) (μ : YoungDiagram) : (partitionFactorialProd j μ : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (partitionFactorialProd_ne_zero j μ)

/-- Right scaling by `diag(0!, 1!, …, (n-1)!)` multiplies `finitePartitionMinor` by `C_λ`. -/
theorem finitePartitionMinor_mul_diagonal_factorial {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n)
    (μ : YoungDiagram) (hμ : μ.rowLen 0 + j ≤ n) :
    finitePartitionMinor (A * Matrix.diagonal fun c : Fin n ↦ (c.1.factorial : R))
        j i hji hin μ hμ =
      (partitionFactorialProd j μ : R) * finitePartitionMinor A j i hji hin μ hμ := by
  rw [finitePartitionMinor_mul_diagonal]
  congr 1
  rw [partitionFactorialProd_def, Nat.cast_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp

/-- Every partition minor `W_{f, a}^t [i, λ]` of a totally nonnegative infinite Wronskian is
nonnegative. -/
theorem infinitePartitionMinor_wronskian_nonneg {n : ℕ} {f : Fin n → ℝ → ℝ} {a : ℝ}
    (hf : (infiniteWronskianAt f a).IsTotallyNonnegRect) (j i : ℕ) (hji : j ≤ i)
    (hin : i ≤ n) (μ : YoungDiagram) :
    0 ≤ infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ :=
  infinitePartitionMinor_nonneg hf.transpose j i hji hin μ

/-- Determinant formula for `W_{f, a}^t [i, λ]` in terms of iterated derivatives. -/
theorem infinitePartitionMinor_infiniteWronskianAt_transpose_eq_det {n : ℕ}
    (f : Fin n → ℝ → ℝ) (a : ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ =
      (Matrix.of fun r s : Fin j ↦
        iteratedDeriv (μ.rowLen (j - 1 - s.1) + s.1)
          (f ⟨i - j + r.1, by lia⟩) a).det := by
  rw [infinitePartitionMinor_def]
  congr 1

/-- Reversing the derivative orders from decreasing beta-numbers `μ.betaNumber j s` to increasing
partition column indices introduces the sign `(-1) ^ (j * (j - 1) / 2)`. -/
theorem det_betaNumber_iteratedDeriv_eq_sign_mul_infinitePartitionMinor {n : ℕ}
    (f : Fin n → ℝ → ℝ) (a : ℝ) (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) (μ : YoungDiagram) :
    (Matrix.of fun s r : Fin j ↦
        iteratedDeriv (μ.betaNumber j s.1) (f ⟨i - j + r.1, by lia⟩) a).det =
      (-1 : ℝ) ^ (j * (j - 1) / 2) *
        infinitePartitionMinor (infiniteWronskianAt f a)ᵀ j i hji hin μ := by
  rw [infinitePartitionMinor_infiniteWronskianAt_transpose_eq_det]
  conv_rhs => rw [← Matrix.det_transpose]
  have hsub :
      (Matrix.of fun s r : Fin j ↦
          iteratedDeriv (μ.betaNumber j s.1) (f ⟨i - j + r.1, by lia⟩) a) =
        ((Matrix.of fun r s : Fin j ↦
            iteratedDeriv (μ.rowLen (j - 1 - s.1) + s.1)
              (f ⟨i - j + r.1, by lia⟩) a)ᵀ).submatrix Fin.revPerm id := by
    ext s r
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      Fin.revPerm_apply, Fin.val_rev, YoungDiagram.betaNumber_def]
    rw [show j - (s.1 + 1) = j - 1 - s.1 by lia, show j - 1 - (j - 1 - s.1) = s.1 by lia]
  rw [hsub, Matrix.det_permute, sign_fin_revPerm]
  simp [Units.val_pow_eq_pow_val]

end RealRooted.AnalyticBasis
