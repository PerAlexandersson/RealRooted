module

public import RealRooted.BrandenVecchi.ChowAugmented
public import RealRooted.Xiao.SignedInverse
import RealRooted.OperatorMatrix.Directed
import RealRooted.WagnerX.ListInterlacing
import RealRooted.GarloffWagner.SchurProductOriginStrict

/-!
# Dual Chow polynomials of totally nonnegative matrices

Qiqi Xiao, *Dual Chow polynomials of totally nonnegative matrices and posets*
(arXiv:2612.26829, https://arxiv.org/abs/2612.26829), Section 3.

For a lower unitriangular matrix `R`, Definition 3.1 defines the dual Chow polynomial `H*ₙ[R]`
and the dual right augmented Chow polynomial `F*ₙ[R]` as the `(0, n)` entries of the Chow
function and of the right augmented Chow function of the dual kernel `κ_R† = ε(I(κ_R))` on the
chain `{0 < 1 < ⋯}`, where `κ_R = g_R⁻¹ I(g_R)` and `(g_R)ᵢⱼ = r_{j,i}`.  RealRooted has no
incidence algebras; its matrix Chow polynomials are defined by the Brändén–Vecchi recursions.
We therefore define the dual polynomials through Xiao's Theorem 3.3: with `Q = D R⁻¹ D`
(`LowerTriangularMatrix.signedInverse`),

* `X * H*ₙ[R] = Aₙ[Q]` for `n ≥ 1` and `H*₀[R] = 1` (`dualChowPolynomial`,
  `X_mul_dualChowPolynomial_succ`),
* `F*ₙ[R] = Gₙ[Q]` (`dualAugmentedChowPolynomial`),

where `Aₙ` and `Gₙ` are the Chow–Eulerian and augmented Chow polynomials
(`BrandenVecchi.chowEulerian`, `BrandenVecchi.augmentedChowPolynomial`).  The agreement with the
incidence-algebra definition is Theorem 3.3 of the paper and is not formalized here.

## Main statements

Theorem 3.7: for a lower unitriangular totally nonnegative `R`,

* `isPFPolynomial_dualChowPolynomial`, `isPFPolynomial_dualAugmentedChowPolynomial`:
  `H*ₙ[R]` and `F*ₙ[R]` have nonnegative coefficients and only real (hence nonpositive) zeros;
* `dualChowPolynomial_interl_dualAugmentedChowPolynomial`: `Interl H*ₙ[R] F*ₙ[R]`;
* `dualChowPolynomial_interl_succ`: `Interl H*ₙ[R] H*ₙ₊₁[R]` for `n ≥ 1`;
* `dualAugmentedChowPolynomial_interl_succ`: `Interl F*ₙ[R] F*ₙ₊₁[R]` (for every `n`).

The proof follows the paper: `Q` is totally nonnegative by Lemma 3.4
(`LowerTriangularMatrix.isTotallyNonneg_signedInverse`), Lemma 2.2 (Brändén–Vecchi,
Theorem 4.19) applies to `Q`, and Lemma 2.1 moves the factor `X`.  All interlacings are the
zero-aware relation `Interl`.
-/

@[expose] public section

open Polynomial BigOperators RealRooted.BrandenVecchi

namespace RealRooted.Xiao

noncomputable section

variable {R : Type*} [CommRing R]

/-- Xiao's dual Chow polynomial `H*ₙ[R]` (Definition 3.1), in the form given by Theorem 3.3:
`H*₀ = 1` and `X * H*ₙ[R] = Aₙ[D R⁻¹ D]` for `n ≥ 1`. -/
def dualChowPolynomial (A : LowerTriangularMatrix R) : ℕ → R[X]
  | 0 => 1
  | n + 1 => Polynomial.chowS (n + 1) (∑ k : Fin (n + 1),
      C (LowerTriangularMatrix.signedInverse A (n + 1) k) *
        chowEulerian (LowerTriangularMatrix.signedInverse A) k)

/-- Xiao's dual right augmented Chow polynomial `F*ₙ[R]` (Definition 3.1), in the form given
by Theorem 3.3: `F*ₙ[R] = Gₙ[D R⁻¹ D]`. -/
def dualAugmentedChowPolynomial (A : LowerTriangularMatrix R) (n : ℕ) : R[X] :=
  augmentedChowPolynomial (LowerTriangularMatrix.signedInverse A) n

/-- `H*₀[R] = 1`. -/
@[simp]
theorem dualChowPolynomial_zero (A : LowerTriangularMatrix R) : dualChowPolynomial A 0 = 1 :=
  rfl

/-- Xiao, Theorem 3.3 (first identity, as a defining relation): `X * H*ₙ[R] = Aₙ[Q]` for
`n ≥ 1`, with `Q = D R⁻¹ D`. -/
theorem X_mul_dualChowPolynomial_succ (A : LowerTriangularMatrix R) (n : ℕ) :
    X * dualChowPolynomial A (n + 1) =
      chowEulerian (LowerTriangularMatrix.signedInverse A) (n + 1) := by
  rw [chowEulerian_succ]
  rfl

/-- Xiao, Theorem 3.3 (second identity, as a defining relation): `F*ₙ[R] = Gₙ[Q]`. -/
theorem dualAugmentedChowPolynomial_eq (A : LowerTriangularMatrix R) (n : ℕ) :
    dualAugmentedChowPolynomial A n =
      augmentedChowPolynomial (LowerTriangularMatrix.signedInverse A) n :=
  rfl

/-- `F*₀[R] = 1`. -/
@[simp]
theorem dualAugmentedChowPolynomial_zero (A : LowerTriangularMatrix R) :
    dualAugmentedChowPolynomial A 0 = 1 := by
  simp [dualAugmentedChowPolynomial, augmentedChowPolynomial,
    (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A).diagonal 0]

section TotallyNonneg

variable {A : LowerTriangularMatrix ℝ}

/-- Xiao, Theorem 3.7: the dual right augmented Chow polynomial of a lower unitriangular
totally nonnegative matrix has nonnegative coefficients and only real zeros. -/
theorem isPFPolynomial_dualAugmentedChowPolynomial
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    IsPFPolynomial (dualAugmentedChowPolynomial A n) :=
  IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
    (augmentedChowPolynomial_nonnegCoeffs_of_isTotallyNonneg
      (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
      (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) n)
    (augmentedChowPolynomial_eq_zero_or_splits_of_isTotallyNonneg
      (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
      (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) n)

/-- Xiao, Theorem 3.7: the dual Chow polynomial of a lower unitriangular totally nonnegative
matrix has nonnegative coefficients and only real zeros. -/
theorem isPFPolynomial_dualChowPolynomial
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    IsPFPolynomial (dualChowPolynomial A n) := by
  rcases n with _ | n
  · simpa using IsPFPolynomial.of_C_nonneg (zero_le_one' ℝ)
  · refine IsPFPolynomial.of_X_pow_mul (m := 1) ?_
    rw [pow_one, X_mul_dualChowPolynomial_succ]
    exact IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
      (chowEulerian_nonnegCoeffs_of_isTotallyNonneg
        (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
        (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) _)
      (chowEulerian_eq_zero_or_splits_of_isTotallyNonneg
        (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
        (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) _)

/-- Xiao, Theorem 3.7: for a lower unitriangular totally nonnegative matrix the dual Chow
polynomial interlaces the dual right augmented Chow polynomial, `Interl H*ₙ F*ₙ`. -/
theorem dualChowPolynomial_interl_dualAugmentedChowPolynomial
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (dualChowPolynomial A n) (dualAugmentedChowPolynomial A n) := by
  rcases n with _ | n
  · rw [dualChowPolynomial_zero, dualAugmentedChowPolynomial_zero]
    exact Interl.refl fun _ => Polynomial.Splits.one
  · rw [interl_iff_interl_X_mul (isPFPolynomial_dualChowPolynomial hunit hA _)
      (isPFPolynomial_dualAugmentedChowPolynomial hunit hA _), X_mul_dualChowPolynomial_succ]
    exact augmentedChowPolynomial_interl_chowEulerian_of_isTotallyNonneg
      (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
      (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) _

/-- Xiao, Theorem 3.7: consecutive dual Chow polynomials of a lower unitriangular totally
nonnegative matrix interlace, `Interl H*ₙ H*ₙ₊₁` for `n ≥ 1`. -/
theorem dualChowPolynomial_interl_succ
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (dualChowPolynomial A (n + 1)) (dualChowPolynomial A (n + 2)) := by
  refine Interl.of_mul_X_both ?_
  rw [X_mul_dualChowPolynomial_succ, X_mul_dualChowPolynomial_succ]
  exact chowEulerian_interl_succ_of_isTotallyNonneg
    (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
    (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) n

/-- Xiao, Theorem 3.7: consecutive dual right augmented Chow polynomials of a lower
unitriangular totally nonnegative matrix interlace, `Interl F*ₙ F*ₙ₊₁`. -/
theorem dualAugmentedChowPolynomial_interl_succ
    (hunit : LowerTriangularMatrix.IsLowerUnitriangular A)
    (hA : Matrix.IsTotallyNonneg A) (n : ℕ) :
    Interl (dualAugmentedChowPolynomial A n) (dualAugmentedChowPolynomial A (n + 1)) :=
  augmentedChowPolynomial_interl_succ_of_isTotallyNonneg
    (LowerTriangularMatrix.isLowerUnitriangular_signedInverse A)
    (LowerTriangularMatrix.isTotallyNonneg_signedInverse hunit hA) n

end TotallyNonneg

end

end RealRooted.Xiao
