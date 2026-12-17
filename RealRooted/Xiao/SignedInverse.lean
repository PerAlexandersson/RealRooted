module

public import RealRooted.BrandenLeite.WhitneyReduction
import RealRooted.Mathlib.LinearAlgebra.Matrix.JacobiComplementaryMinor

/-!
# The signed inverse of a lower unitriangular matrix

For a lower unitriangular matrix `R` indexed by `ℕ`, its inverse `R⁻¹` is again lower
unitriangular and is computed row by row (`unitriangularInverse`).  Conjugating it by
`D = diag((-1)^i)` gives the signed inverse `Q = D R⁻¹ D` (`signedInverse`).

This is the matrix of Lemma 3.4 in Qiqi Xiao, *Dual Chow polynomials of totally nonnegative
matrices and posets* (arXiv:2612.26829, https://arxiv.org/abs/2612.26829): `Q` is totally
nonnegative if and only if `R` is (`isTotallyNonneg_signedInverse_iff`).  The finite statement
is Jacobi's complementary minor identity (`Matrix.tn_inverse`, see Pinkus, *Totally positive
matrices*, pp. 4–6); for infinite matrices it is applied to every leading block.

## Main statements

* `LowerTriangularMatrix.sum_mul_unitriangularInverse`,
  `LowerTriangularMatrix.sum_unitriangularInverse_mul`: `R R⁻¹ = R⁻¹ R = 1`.
* `LowerTriangularMatrix.signedInverse_signedInverse`: the signed inverse is an involution.
* `LowerTriangularMatrix.isTotallyNonneg_signedInverse_iff`: Xiao, Lemma 3.4 (`Q` TN iff `R` TN).
* `LowerTriangularMatrix.isTotallyNonneg_reflection_iff`: Xiao, Lemma 3.4 (`R^∨` TN iff `R` TN,
  for a leading block).
-/

@[expose] public section

open Matrix BigOperators

namespace RealRooted.LowerTriangularMatrix

noncomputable section

variable {R : Type*} [CommRing R]

/-- The inverse of a lower unitriangular matrix, computed row by row from
`∑ₖ A i k * B k j = δᵢⱼ`.  Entries above the diagonal vanish automatically.  For a matrix that
is not lower unitriangular this is a formal expression without meaning. -/
def unitriangularInverse (A : LowerTriangularMatrix R) (i j : ℕ) : R :=
  if i = j then 1 else
    -∑ k : Fin i, if j ≤ (k : ℕ) then A i k * unitriangularInverse A k j else 0
termination_by i
decreasing_by exact k.isLt

/-- The defining row recursion of `unitriangularInverse`. -/
theorem unitriangularInverse_apply (A : LowerTriangularMatrix R) (i j : ℕ) :
    unitriangularInverse A i j =
      if i = j then 1 else
        -∑ k : Fin i, if j ≤ (k : ℕ) then A i k * unitriangularInverse A k j else 0 := by
  rw [unitriangularInverse]

/-- The diagonal entries of `unitriangularInverse` are `1`. -/
@[simp]
theorem unitriangularInverse_self (A : LowerTriangularMatrix R) (i : ℕ) :
    unitriangularInverse A i i = 1 := by
  rw [unitriangularInverse_apply, ite_eq_left rfl]

/-- The entries of `unitriangularInverse` above the diagonal vanish. -/
theorem unitriangularInverse_of_lt (A : LowerTriangularMatrix R) {i j : ℕ} (hij : i < j) :
    unitriangularInverse A i j = 0 := by
  rw [unitriangularInverse_apply, ite_eq_right hij.ne, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right ?_
  have := k.isLt
  lia

/-- The row-by-row inverse is lower unitriangular, for every input matrix. -/
theorem isLowerUnitriangular_unitriangularInverse (A : LowerTriangularMatrix R) :
    IsLowerUnitriangular (unitriangularInverse A) :=
  ⟨fun hij => unitriangularInverse_of_lt A hij, unitriangularInverse_self A⟩

/-- `A * unitriangularInverse A = 1` for a lower unitriangular `A`, row by row. -/
theorem sum_mul_unitriangularInverse {A : LowerTriangularMatrix R}
    (hA : IsLowerUnitriangular A) (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), A i k * unitriangularInverse A k j =
      if i = j then 1 else 0 := by
  rw [Finset.sum_range_succ, hA.diagonal, one_mul]
  by_cases hij : i = j
  · subst hij
    rw [unitriangularInverse_self, ite_eq_left rfl, add_eq_right]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [unitriangularInverse_of_lt A (Finset.mem_range.mp hk), mul_zero]
  · rw [unitriangularInverse_apply A i j, ite_eq_right hij, ite_eq_right hij,
      Fin.sum_univ_eq_sum_range (fun k => if j ≤ k then A i k * unitriangularInverse A k j
        else 0) i, ← sub_eq_add_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hjk
    · rfl
    · rw [unitriangularInverse_of_lt A (by lia), mul_zero]

/-- A leading block of a lower-triangular product only sees the leading blocks. -/
private theorem sum_fin_eq_sum_range {A B : LowerTriangularMatrix R}
    (hA : IsLowerTriangular A) {N i : ℕ} (hi : i < N) (j : ℕ) :
    ∑ k : Fin N, A i k * B k j = ∑ k ∈ Finset.range (i + 1), A i k * B k j := by
  rw [Fin.sum_univ_eq_sum_range (fun k => A i k * B k j) N]
  refine (Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
  · simp only [Finset.mem_range] at hk ⊢
    lia
  · rw [hA (by simpa using hk), zero_mul]

/-- The leading `N × N` block of a lower unitriangular matrix times the leading block of its
inverse is the identity. -/
theorem submatrix_mul_submatrix_unitriangularInverse {A : LowerTriangularMatrix R}
    (hA : IsLowerUnitriangular A) (N : ℕ) :
    (Matrix.of fun i j : Fin N => A i j) *
        (Matrix.of fun i j : Fin N => unitriangularInverse A i j) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
  rw [sum_fin_eq_sum_range hA.lower i.isLt, sum_mul_unitriangularInverse hA]
  simp [Fin.val_inj]

/-- `unitriangularInverse A * A = 1` for a lower unitriangular `A`, row by row. -/
theorem sum_unitriangularInverse_mul {A : LowerTriangularMatrix R}
    (hA : IsLowerUnitriangular A) (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), unitriangularInverse A i k * A k j =
      if i = j then 1 else 0 := by
  by_cases hji : j ≤ i
  · have hcomm := mul_eq_one_comm.mp (submatrix_mul_submatrix_unitriangularInverse hA
      (i + 1))
    have hentry := congrFun (congrFun hcomm ⟨i, by lia⟩) ⟨j, by lia⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at hentry
    rw [sum_fin_eq_sum_range (isLowerUnitriangular_unitriangularInverse A).lower
      (Nat.lt_succ_self i)] at hentry
    simpa [Fin.ext_iff] using hentry
  · rw [ite_eq_right (by lia)]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hA.lower (by simp only [Finset.mem_range] at hk; lia), mul_zero]

/-- A lower-triangular right inverse of a matrix with unit diagonal is its row-by-row
inverse. -/
theorem eq_unitriangularInverse_of_sum_mul {A B : LowerTriangularMatrix R}
    (hA : ∀ i, A i i = 1) (hB : IsLowerTriangular B)
    (h : ∀ i j, ∑ k ∈ Finset.range (i + 1), A i k * B k j = if i = j then 1 else 0) :
    B = unitriangularInverse A := by
  funext i j
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hrow := h i j
    rw [Finset.sum_range_succ, hA, one_mul] at hrow
    rw [unitriangularInverse_apply]
    split_ifs at hrow ⊢ with hij
    · subst hij
      have hs : ∑ k ∈ Finset.range i, A i k * B k i = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hB (Finset.mem_range.mp hk), mul_zero]
      linear_combination hrow - hs
    · have hs : (∑ k : Fin i,
            if j ≤ (k : ℕ) then A i k * unitriangularInverse A k j else 0) =
          ∑ k ∈ Finset.range i, A i k * B k j := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if j ≤ k then A i k * unitriangularInverse A k j
          else 0) i]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki := Finset.mem_range.mp hk
        split_ifs with hjk
        · rw [ih k hki]
        · rw [hB (by lia), mul_zero]
      linear_combination hrow + hs

/-- The signed inverse `D R⁻¹ D` of a lower unitriangular matrix, `D = diag((-1)^i)`:
the matrix `Q` of Xiao, Theorem 3.3 and Lemma 3.4 (arXiv:2612.26829). -/
def signedInverse (A : LowerTriangularMatrix R) : LowerTriangularMatrix R :=
  fun i j => (-1) ^ i * ((-1) ^ j * unitriangularInverse A i j)

/-- The entries of the signed inverse: `Qᵢⱼ = (-1)^i (-1)^j (R⁻¹)ᵢⱼ`. -/
theorem signedInverse_apply (A : LowerTriangularMatrix R) (i j : ℕ) :
    signedInverse A i j = (-1) ^ i * ((-1) ^ j * unitriangularInverse A i j) :=
  rfl

/-- The signed inverse is lower unitriangular. -/
theorem isLowerUnitriangular_signedInverse (A : LowerTriangularMatrix R) :
    IsLowerUnitriangular (signedInverse A) := by
  refine ⟨fun hij => ?_, fun i => ?_⟩
  · rw [signedInverse_apply, unitriangularInverse_of_lt A hij, mul_zero, mul_zero]
  · rw [signedInverse_apply, unitriangularInverse_self, mul_one, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]

/-- The signed inverse is an involution on lower unitriangular matrices. -/
theorem signedInverse_signedInverse {A : LowerTriangularMatrix R}
    (hA : IsLowerUnitriangular A) :
    signedInverse (signedInverse A) = A := by
  have hsq : ∀ k : ℕ, ((-1 : R) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hinv : (fun i j => (-1) ^ i * ((-1) ^ j * A i j)) =
      unitriangularInverse (signedInverse A) := by
    refine eq_unitriangularInverse_of_sum_mul (isLowerUnitriangular_signedInverse A).diagonal
      (fun hij => by rw [hA.lower hij, mul_zero, mul_zero]) fun i j => ?_
    have hrow := sum_unitriangularInverse_mul hA i j
    calc
      ∑ k ∈ Finset.range (i + 1),
          signedInverse A i k * ((-1) ^ k * ((-1) ^ j * A k j)) =
          (-1) ^ i * ((-1) ^ j *
            ∑ k ∈ Finset.range (i + 1), unitriangularInverse A i k * A k j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [signedInverse_apply]
        linear_combination ((-1) ^ i * (-1) ^ j * unitriangularInverse A i k * A k j) *
          hsq k
      _ = if i = j then 1 else 0 := by
        rw [hrow]
        split_ifs with hij
        · subst hij
          rw [mul_one, hsq]
        · rw [mul_zero, mul_zero]
  funext i j
  rw [signedInverse_apply, ← hinv]
  linear_combination ((-1) ^ j * (-1) ^ j * A i j) * hsq i + A i j * hsq j

section TotallyNonneg

/-- The signed inverse of a lower unitriangular totally nonnegative matrix is totally
nonnegative (Xiao, Lemma 3.4, one direction; Jacobi's identity on every leading block). -/
theorem isTotallyNonneg_signedInverse {A : LowerTriangularMatrix ℝ}
    (hunit : IsLowerUnitriangular A) (hA : Matrix.IsTotallyNonneg A) :
    Matrix.IsTotallyNonneg (signedInverse A) := by
  refine BrandenLeite.isTotallyNonneg_of_principalSections _ fun N => ?_
  exact Matrix.tn_inverse (BrandenLeite.principalSection A (N + 1))
    (BrandenLeite.principalSection (unitriangularInverse A) (N + 1))
    (submatrix_mul_submatrix_unitriangularInverse hunit (N + 1))
    (BrandenLeite.det_principalSection_eq_one hunit (N + 1))
    (BrandenLeite.principalSection_isTotallyNonneg hA (N + 1))

/-- Xiao, Lemma 3.4: for a lower unitriangular `R`, the signed inverse `D R⁻¹ D` is totally
nonnegative if and only if `R` is. -/
theorem isTotallyNonneg_signedInverse_iff {A : LowerTriangularMatrix ℝ}
    (hunit : IsLowerUnitriangular A) :
    Matrix.IsTotallyNonneg (signedInverse A) ↔ Matrix.IsTotallyNonneg A := by
  refine ⟨fun h => ?_, isTotallyNonneg_signedInverse hunit⟩
  simpa [signedInverse_signedInverse hunit] using
    isTotallyNonneg_signedInverse (isLowerUnitriangular_signedInverse A) h

/-- Xiao, Lemma 3.4 (reflection part): the reflection `R^∨ = J Rᵀ J` of the leading
`(n + 1) × (n + 1)` block, `(R^∨)ᵢⱼ = r_{n-j,n-i}`, is totally nonnegative if and only if the
block is. -/
theorem isTotallyNonneg_reflection_iff (A : LowerTriangularMatrix ℝ) (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) => A (n - j) (n - i)).IsTotallyNonneg ↔
      (BrandenLeite.principalSection A (n + 1)).IsTotallyNonneg := by
  have hrefl : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, M.IsTotallyNonneg →
      (Matrix.of fun i j : Fin (n + 1) => M j.rev i.rev).IsTotallyNonneg := fun M hM => by
    convert hM.transpose.finRev using 1
    ext i j
    simp [Matrix.reindex_apply]
  constructor
  · intro h
    convert hrefl _ h using 1
    ext i j
    simp only [Matrix.of_apply, Fin.val_rev, BrandenLeite.principalSection]
    congr 1 <;> lia
  · intro h
    convert hrefl _ h using 1
    ext i j
    simp [Fin.val_rev, BrandenLeite.principalSection]

end TotallyNonneg

end

end RealRooted.LowerTriangularMatrix
