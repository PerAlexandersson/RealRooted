module

public import RealRooted.BrandenVecchi.ChowTotallyNonneg
import RealRooted.BrandenLeite.SourceBorder

/-!
# Augmented Chow and Chow–Eulerian polynomials of lower-triangular matrices

Brändén and Vecchi, *Chow polynomials of totally nonnegative matrices and posets*
(arXiv:2509.17852), Corollary 3.2, characterize the Chow–Eulerian polynomials `Aₙ[R]` and the
augmented Chow polynomials `Gₙ[R]` of a lower unitriangular matrix `R` by `A₀ = 1`,
`Aₙ = t Sₙ(∑_{k<n} rₙₖ Aₖ)` and `Gₙ = ∑_{k≤n} rₙₖ Aₖ`.  These are `chowEulerian` and
`augmentedChowPolynomial`.

Let `R'` be `R` with a new initial row `(1, 0, 0, …)` and a new initial column
`(1, r₀₀, r₁₀, …)` (`augmentMatrix`).  Brändén–Vecchi (3.3) state `Gₙ[R] = Hₙ₊₁[R']`
(`augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix`); in the same way
`Aₙ[R] = dₙ₊₁[R']` for `n ≥ 1` (`chowEulerian_succ_eq_chowDerangement_augmentMatrix`), because
`d₁[R'] = 0` removes the duplicated first column.  Since `R'` is the source border
`[1 0; R e₀, R]`, it is totally nonnegative with `R` (`isTotallyNonneg_augmentMatrix`), and the
matrix endpoint of Theorem 4.18 for `R'` gives Theorem 4.19 of Brändén–Vecchi: for a lower
unitriangular totally nonnegative `R`, the polynomials `Gₙ` and `Aₙ` have nonnegative
coefficients and only real zeros, `Interl Gₙ Aₙ`, `Interl Gₙ Gₙ₊₁` and `Interl Aₙ Aₙ₊₁`
(for `n ≥ 1`).
This is Lemma 2.2 of Xiao, *Dual Chow polynomials of totally nonnegative matrices and posets*
(arXiv:2612.26829).
-/

@[expose] public section

open Polynomial BigOperators

namespace RealRooted.BrandenVecchi

noncomputable section

variable {R : Type*} [CommRing R]

/-- Brändén–Vecchi's matrix `R'`: `R` with a new initial row `(1, 0, 0, …)` and a new initial
column `(1, r₀₀, r₁₀, r₂₀, …)`. -/
def augmentMatrix (A : LowerTriangularMatrix R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => A i 0
  | i + 1, j + 1 => A i j

/-- The corner entry of `R'` is `1`. -/
@[simp] theorem augmentMatrix_zero_zero (A : LowerTriangularMatrix R) :
    augmentMatrix A 0 0 = 1 := rfl

/-- The new initial row of `R'` is `(1, 0, 0, …)`. -/
@[simp] theorem augmentMatrix_zero_succ (A : LowerTriangularMatrix R) (j : ℕ) :
    augmentMatrix A 0 (j + 1) = 0 := rfl

/-- The new initial column of `R'` repeats the first column of `R`. -/
@[simp] theorem augmentMatrix_succ_zero (A : LowerTriangularMatrix R) (i : ℕ) :
    augmentMatrix A (i + 1) 0 = A i 0 := rfl

/-- The trailing block of `R'` is `R`. -/
@[simp] theorem augmentMatrix_succ_succ (A : LowerTriangularMatrix R) (i j : ℕ) :
    augmentMatrix A (i + 1) (j + 1) = A i j := rfl

/-- The Chow–Eulerian polynomials of a lower-triangular matrix, by the recursion of
Brändén–Vecchi, Corollary 3.2: `A₀ = 1` and `Aₙ = X Sₙ(∑_{k<n} rₙₖ Aₖ)`. -/
def chowEulerian (A : LowerTriangularMatrix R) : ℕ → R[X]
  | 0 => 1
  | n + 1 =>
      X * Polynomial.chowS (n + 1) (∑ k : Fin (n + 1),
        C (A (n + 1) k) * chowEulerian A k)
  termination_by n => n
  decreasing_by exact k.isLt

/-- The augmented Chow polynomial `Gₙ = ∑_{k≤n} rₙₖ Aₖ` of a lower-triangular matrix
(Brändén–Vecchi, Corollary 3.2 (iv)). -/
def augmentedChowPolynomial (A : LowerTriangularMatrix R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (A n k) * chowEulerian A k

/-- The initial Chow–Eulerian polynomial is `1`. -/
@[simp]
theorem chowEulerian_zero (A : LowerTriangularMatrix R) : chowEulerian A 0 = 1 := by
  simp [chowEulerian]

/-- The defining successor recursion for the Chow–Eulerian polynomials. -/
theorem chowEulerian_succ (A : LowerTriangularMatrix R) (n : ℕ) :
    chowEulerian A (n + 1) =
      X * Polynomial.chowS (n + 1) (∑ k : Fin (n + 1),
        C (A (n + 1) k) * chowEulerian A k) := by
  simp [chowEulerian]

/-- The first Chow-derangement polynomial vanishes. -/
@[simp]
theorem chowDerangement_one (A : LowerTriangularMatrix R) : chowDerangement A 1 = 0 := by
  simp [chowDerangement_succ, chowS, reflect_C]

/-- `Aₙ[R] = dₙ₊₁[R']` for `n ≥ 1`. -/
theorem chowEulerian_succ_eq_chowDerangement_augmentMatrix (A : LowerTriangularMatrix R)
    (n : ℕ) :
    chowEulerian A (n + 1) = chowDerangement (augmentMatrix A) (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chowEulerian_succ, chowDerangement_succ]
    congr 2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n)]
    simp only [Fin.val_zero, Fin.val_succ, augmentMatrix_succ_zero,
      augmentMatrix_succ_succ, chowEulerian_zero, chowDerangement_zero, chowDerangement_one,
      mul_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih k k.isLt]

/-- Brändén–Vecchi (3.3): `Gₙ[R] = Hₙ₊₁[R']`. -/
theorem augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix
    (A : LowerTriangularMatrix R) (n : ℕ) :
    augmentedChowPolynomial A n = chowPolynomial (augmentMatrix A) (n + 1) := by
  rw [augmentedChowPolynomial, chowPolynomial_eq, Finset.sum_range_succ' _ (n + 1),
    Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
  simp only [zero_add, augmentMatrix_succ_zero, augmentMatrix_succ_succ, chowEulerian_zero,
    chowDerangement_zero, chowDerangement_one, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chowEulerian_succ_eq_chowDerangement_augmentMatrix]

/-- The augmented matrix of a lower unitriangular matrix is lower unitriangular. -/
theorem isLowerUnitriangular_augmentMatrix {A : LowerTriangularMatrix R}
    (hA : LowerTriangularMatrix.IsLowerUnitriangular A) :
    LowerTriangularMatrix.IsLowerUnitriangular (augmentMatrix A) := by
  refine ⟨fun {i j} hij => ?_, fun n => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · lia
    · rfl
    · lia
    · exact hA.lower (by lia)
  · rcases n with _ | n
    · rfl
    · exact hA.diagonal n

/-- The augmented matrix `R'` of a totally nonnegative matrix is totally nonnegative: its
leading blocks are the source borders `[1 0; R e₀, R]`. -/
theorem isTotallyNonneg_augmentMatrix {A : LowerTriangularMatrix ℝ}
    (hA : Matrix.IsTotallyNonneg A) :
    Matrix.IsTotallyNonneg (augmentMatrix A) := by
  refine BrandenLeite.isTotallyNonneg_of_principalSections _ fun N => ?_
  have hborder : BrandenLeite.principalSection (augmentMatrix A) (N + 2) =
      BrandenLeite.sourceBorder 1 (BrandenLeite.principalSection A (N + 1)) 1 := by
    ext i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
        simp [BrandenLeite.principalSection]
  have hsection : (BrandenLeite.principalSection (augmentMatrix A) (N + 2)).IsTotallyNonneg := by
    rw [hborder]
    exact BrandenLeite.sourceBorder_isTotallyNonneg zero_le_one
      (BrandenLeite.principalSection_isTotallyNonneg hA (N + 1)) Matrix.IsTotallyNonneg.one
  exact hsection.submatrix (Fin.strictMono_castSucc) (Fin.strictMono_castSucc)

section TotallyNonneg

variable {A : LowerTriangularMatrix ℝ}

/-- Brändén–Vecchi, Theorem 4.19: augmented Chow polynomials of lower-unitriangular totally
nonnegative matrices have nonnegative coefficients. -/
theorem augmentedChowPolynomial_nonnegCoeffs_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    HasNonnegCoeffs (augmentedChowPolynomial A n) := by
  rw [augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix]
  exact chowPolynomial_nonnegCoeffs_of_isTotallyNonneg (isLowerUnitriangular_augmentMatrix hunit)
    (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: augmented Chow polynomials of lower-unitriangular totally
nonnegative matrices are zero or split. -/
theorem augmentedChowPolynomial_eq_zero_or_splits_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    augmentedChowPolynomial A n = 0 ∨ (augmentedChowPolynomial A n).Splits := by
  rw [augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix]
  exact chowPolynomial_eq_zero_or_splits_of_isTotallyNonneg
    (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: Chow–Eulerian polynomials of lower-unitriangular totally
nonnegative matrices have nonnegative coefficients. -/
theorem chowEulerian_nonnegCoeffs_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    HasNonnegCoeffs (chowEulerian A n) := by
  rcases n with _ | n
  · simpa using hasNonnegCoeffs_one
  · rw [chowEulerian_succ_eq_chowDerangement_augmentMatrix]
    exact chowDerangement_nonnegCoeffs_of_isTotallyNonneg
      (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: Chow–Eulerian polynomials of lower-unitriangular totally
nonnegative matrices are zero or split. -/
theorem chowEulerian_eq_zero_or_splits_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    chowEulerian A n = 0 ∨ (chowEulerian A n).Splits := by
  rcases n with _ | n
  · exact Or.inr (by simp)
  · rw [chowEulerian_succ_eq_chowDerangement_augmentMatrix]
    exact chowDerangement_eq_zero_or_splits_of_isTotallyNonneg
      (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: in each row the augmented Chow polynomial interlaces the
Chow–Eulerian polynomial, `Interl Gₙ Aₙ`, with vanishing endpoints allowed. -/
theorem augmentedChowPolynomial_interl_chowEulerian_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (augmentedChowPolynomial A n) (chowEulerian A n) := by
  rcases n with _ | n
  · have h0 : augmentedChowPolynomial A 0 = 1 := by
      simp [augmentedChowPolynomial, hunit.diagonal 0]
    rw [h0, chowEulerian_zero]
    exact Interl.refl fun _ => Polynomial.Splits.one
  · rw [augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix,
      chowEulerian_succ_eq_chowDerangement_augmentMatrix]
    exact chowPolynomial_interl_chowDerangement_of_isTotallyNonneg
      (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: consecutive augmented Chow polynomials interlace,
`Interl Gₙ Gₙ₊₁`. -/
theorem augmentedChowPolynomial_interl_succ_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (augmentedChowPolynomial A n) (augmentedChowPolynomial A (n + 1)) := by
  rw [augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix,
    augmentedChowPolynomial_eq_chowPolynomial_augmentMatrix]
  exact chowPolynomial_interl_succ_of_isTotallyNonneg
    (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

/-- Brändén–Vecchi, Theorem 4.19: consecutive Chow–Eulerian polynomials interlace,
`Interl Aₙ Aₙ₊₁` for `n ≥ 1`. -/
theorem chowEulerian_interl_succ_of_isTotallyNonneg
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (chowEulerian A (n + 1)) (chowEulerian A (n + 2)) := by
  rw [chowEulerian_succ_eq_chowDerangement_augmentMatrix,
    chowEulerian_succ_eq_chowDerangement_augmentMatrix]
  exact chowDerangement_interl_succ_of_isTotallyNonneg
    (isLowerUnitriangular_augmentMatrix hunit) (isTotallyNonneg_augmentMatrix hA) _

end TotallyNonneg

end

end RealRooted.BrandenVecchi
