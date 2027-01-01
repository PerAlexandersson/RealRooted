module

public import RealRooted.ArrayPolynomialDeterminantRecurrence
public import RealRooted.ArrayPolynomialSchur
import RealRooted.Mathlib.Algebra.Polynomial.Coeff
import RealRooted.Mathlib.LinearAlgebra.Matrix.TotallyNonneg.Mul
import RealRooted.TotallyNonnegPencil
public import RealRooted.ArrayPolynomialWeights
public import RealRooted.ArrayPolynomialDeterminant

@[expose] public section

open Matrix
open Polynomial

noncomputable section

namespace RealRooted

/-!
# Identification of the array determinant

This file identifies the lower-Hessenberg determinant recurrence with the
totally nonnegative determinant polynomial used for `A262704`.  The band matrix
`WeightedHessenberg.bandBase N d e` and its PF pencil `bandPencil_isPFPolynomial` work for
arbitrary positive scalings; `arrayBandBaseFin` is the case of the array scalings.
-/

/-- The weighted lower shift associated with a sequence of nonzero scale
factors. -/
def scaledLowerShiftFin (N : ℕ) (d : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j => if i.val = j.val + 1 then d i / d j else 0

lemma scaledLowerShiftFin_apply_succ (N r : ℕ)
    (d : Fin (N + 1) → ℝ) (hr : r + 1 < N + 1)
    (j : Fin (N + 1)) :
    scaledLowerShiftFin N d ⟨r + 1, hr⟩ j =
      if r = j.val then d ⟨r + 1, hr⟩ / d ⟨r, by lia⟩ else 0 := by
  by_cases h : r = j.val
  · have hj : j = (⟨r, by lia⟩ : Fin (N + 1)) := Fin.ext h.symm
    rw [hj]
    simp [scaledLowerShiftFin]
  · simp [scaledLowerShiftFin, h]

lemma scaledLowerShiftFin_mul_scaledLowerFin (N : ℕ)
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, d i ≠ 0) :
    scaledLowerShiftFin N d * scaledLowerFin N d = scaledLowerFin N d - 1 := by
  classical
  ext i k
  simp only [Matrix.mul_apply]
  rcases i with ⟨_ | r, hir⟩
  · by_cases hk : k = ⟨0, hir⟩
    · subst k
      simp [scaledLowerShiftFin, scaledLowerFin, hd]
    · have hk' : k ≠ (0 : Fin (N + 1)) := by simpa using hk
      simp [scaledLowerShiftFin, scaledLowerFin, hk', Ne.symm hk']
  · rw [Finset.sum_eq_single (⟨r, by lia⟩ : Fin (N + 1))]
    · by_cases hk : k.val = r + 1
      · obtain rfl : k = ⟨r + 1, hir⟩ := Fin.ext hk
        simp [scaledLowerShiftFin, scaledLowerFin, hd]
      · simp only [scaledLowerShiftFin, scaledLowerFin, Matrix.sub_apply, Matrix.one_apply,
          Matrix.of_apply, Fin.ext_iff, Fin.le_def, ite_true]
        split_ifs <;> first
          | lia
          | simp only [mul_zero, sub_self]
          | (rw [sub_zero]; field_simp [hd])
    · intro j _ hne
      have : r ≠ j.val := by simpa [Fin.ext_iff, eq_comm] using hne
      simp [scaledLowerShiftFin, this]
    · simp

/-- The unit lower-bidiagonal matrix that inverts a scaled lower-ones
matrix. -/
def scaledLowerDifferenceFin (N : ℕ) (d : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  1 - scaledLowerShiftFin N d

theorem scaledLowerDifferenceFin_mul_scaledLowerFin (N : ℕ)
    (d : Fin (N + 1) → ℝ) (hd : ∀ i, d i ≠ 0) :
    scaledLowerDifferenceFin N d * scaledLowerFin N d = 1 := by
  rw [scaledLowerDifferenceFin, sub_mul, one_mul,
    scaledLowerShiftFin_mul_scaledLowerFin N d hd]
  abel

namespace WeightedHessenberg

/-- The lower three-band matrix `(1 - S_d) (1 - S_e)` built from two arbitrary scalings, where
`S_d = scaledLowerShiftFin N d`.

Ported from real-rooted-oeis-proofs
(`ProofsOeis/Tactic/RowWeightedHessenbergMatrices.lean`). -/
def bandBase (N : ℕ) (d e : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  scaledLowerDifferenceFin N d * scaledLowerDifferenceFin N e

/-- The band matrix inverts the kernel.

Ported from real-rooted-oeis-proofs
(`ProofsOeis/Tactic/RowWeightedHessenbergMatrices.lean`). -/
theorem bandBase_mul_kernel (N : ℕ) (d e : Fin (N + 1) → ℝ)
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) :
    bandBase N d e * kernel N d e = 1 := by
  rw [bandBase, kernel, mul_assoc, ← mul_assoc (scaledLowerDifferenceFin N e),
    scaledLowerDifferenceFin_mul_scaledLowerFin N e he, one_mul,
    scaledLowerDifferenceFin_mul_scaledLowerFin N d hd]

/-- Ported from real-rooted-oeis-proofs
(`ProofsOeis/Tactic/RowWeightedHessenbergMatrices.lean`). -/
theorem bandBase_det (N : ℕ) (d e : Fin (N + 1) → ℝ)
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) :
    (bandBase N d e).det = 1 := by
  simpa [Matrix.det_mul, kernel_det N d e hd he] using
    congrArg Matrix.det (bandBase_mul_kernel N d e hd he)

/-- A factorization certificate for a three-band polynomial pencil.

Ported from real-rooted-oeis-proofs
(`ProofsOeis/Tactic/RowWeightedHessenbergMatrices.lean`). -/
theorem bandPencil_eq (N : ℕ) (d e : Fin (N + 1) → ℝ)
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) (δ : ℝ) :
    (bandBase N d e).map Polynomial.C +
        (Polynomial.X : ℝ[X]) • (upperBidiagonalFin N δ).map Polynomial.C =
      (bandBase N d e).map Polynomial.C *
        (1 + (Polynomial.X : ℝ[X]) •
          (kernel N d e * upperBidiagonalFin N δ).map Polynomial.C) := by
  rw [mul_add, mul_one, Algebra.mul_smul_comm]
  congr 1
  rw [Matrix.map_mul, ← mul_assoc, ← Matrix.map_mul, bandBase_mul_kernel N d e hd he]
  simp

/-- The band pencil has the normalized determinant of `kernel N d e * upperBidiagonalFin N δ`. -/
theorem det_bandPencil (N : ℕ) (d e : Fin (N + 1) → ℝ)
    (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0) (δ : ℝ) :
    ((bandBase N d e).map Polynomial.C +
        (Polynomial.X : ℝ[X]) • (upperBidiagonalFin N δ).map Polynomial.C).det =
      (1 + (Polynomial.X : ℝ[X]) •
        (kernel N d e * upperBidiagonalFin N δ).map Polynomial.C).det := by
  have h : ((bandBase N d e).map Polynomial.C).det = 1 :=
    (RingHom.map_det Polynomial.C _).symm.trans (by rw [bandBase_det N d e hd he, map_one])
  rw [bandPencil_eq N d e hd he δ, Matrix.det_mul, h, one_mul]

/-- Every positive pair of scale vectors gives a PF pencil, with no fixed choice of weights or
matrix size.

Ported from real-rooted-oeis-proofs
(`ProofsOeis/Tactic/RowWeightedHessenbergMatrices.lean`). -/
theorem bandPencil_isPFPolynomial (N : ℕ) (d e : Fin (N + 1) → ℝ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsPFPolynomial ((bandBase N d e).map Polynomial.C +
      (Polynomial.X : ℝ[X]) • (upperBidiagonalFin N δ).map Polynomial.C).det := by
  rw [det_bandPencil N d e (fun i => (hd i).ne') (fun i => (he i).ne') δ]
  exact ((kernel_isTotallyNonneg N d e hd he).mul
    (upperBidiagonalFin_isTotallyNonneg N δ hδ)).isPFPolynomial_det_one_add_X_smul

end WeightedHessenberg

lemma scaledLowerShiftFin_mul_apply_succ (N : ℕ)
    (d e : Fin (N + 1) → ℝ) (r : ℕ) (hr : r + 1 < N + 1)
    (j : Fin (N + 1)) :
    (scaledLowerShiftFin N d * scaledLowerShiftFin N e)
        ⟨r + 1, hr⟩ j =
      (d ⟨r + 1, hr⟩ / d ⟨r, by lia⟩) *
        (if r = j.val + 1 then e ⟨r, by lia⟩ / e j else 0) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨r, by lia⟩ : Fin (N + 1))]
  · simp [scaledLowerShiftFin]
  · intro k _ hne
    have : r ≠ k.val := fun h ↦ hne (Fin.ext h.symm)
    simp [scaledLowerShiftFin, this]
  · simp

/-- The two lower-bidiagonal factors whose inverse is `arrayKernelFin`. -/
def arrayBandBaseFin (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  scaledLowerDifferenceFin N arrayUScale *
    scaledLowerDifferenceFin N arrayVScale

theorem arrayBandBaseFin_mul_arrayKernelFin (N : ℕ) :
    arrayBandBaseFin N * arrayKernelFin N = 1 :=
  WeightedHessenberg.bandBase_mul_kernel N arrayUScale arrayVScale
    (fun i => (arrayUScale_pos i).ne') (fun i => (arrayVScale_pos i).ne')

/-- First lower-bidiagonal weight. -/
def arrayUWeight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))

/-- Second lower-bidiagonal weight. -/
def arrayVWeight (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)

lemma arrayUScale_succ_div (N r : ℕ) (hr : r + 1 < N + 1) :
    arrayUScale (N := N) ⟨r + 1, hr⟩ / arrayUScale (N := N) ⟨r, by lia⟩ =
      arrayUWeight (r + 2) := by
  unfold arrayUScale arrayUWeight
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.factorial_succ]
  push_cast
  rw [show (r : ℝ) + 2 - 1 = (r : ℝ) + 1 by ring]
  field_simp
  ring

lemma arrayVScale_succ_div (N r : ℕ) (hr : r + 1 < N + 1) :
    arrayVScale (N := N) ⟨r + 1, hr⟩ / arrayVScale (N := N) ⟨r, by lia⟩ =
      arrayVWeight (r + 2) := by
  unfold arrayVScale arrayVWeight
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.factorial_succ]
  push_cast
  rw [show (r : ℝ) + 2 - 1 = (r : ℝ) + 1 by ring]
  field_simp
  ring

lemma arrayUWeight_add_arrayVWeight (n : ℕ) (hn : 2 ≤ n) :
    arrayUWeight n + arrayVWeight n = alphaC n := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold arrayUWeight arrayVWeight alphaC
  field_simp
  ring

lemma arrayUWeight_mul_arrayVWeight_pred (n : ℕ) (hn : 3 ≤ n) :
    arrayUWeight n * arrayVWeight (n - 1) = betaC n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  unfold arrayUWeight arrayVWeight betaC
  rw [Nat.cast_sub (by lia), Nat.cast_one, show (n : ℝ) - 1 - 1 = n - 2 by ring]
  field_simp

lemma scaledLowerShiftFin_arrayUScale_apply_succ (N r : ℕ)
    (hr : r + 1 < N + 1) (j : Fin (N + 1)) :
    scaledLowerShiftFin N arrayUScale ⟨r + 1, hr⟩ j =
      if r = j.val then arrayUWeight (r + 2) else 0 := by
  simpa only [arrayUScale_succ_div N r hr] using
    scaledLowerShiftFin_apply_succ N r arrayUScale hr j

lemma scaledLowerShiftFin_arrayVScale_apply_succ (N r : ℕ)
    (hr : r + 1 < N + 1) (j : Fin (N + 1)) :
    scaledLowerShiftFin N arrayVScale ⟨r + 1, hr⟩ j =
      if r = j.val then arrayVWeight (r + 2) else 0 := by
  simpa only [arrayVScale_succ_div N r hr] using
    scaledLowerShiftFin_apply_succ N r arrayVScale hr j

lemma arrayBandBaseFin_apply (N : ℕ) (i j : Fin (N + 1)) :
    arrayBandBaseFin N i j =
      if i = j then 1
      else if i.val = j.val + 1 then -alphaC (i.val + 1)
      else if i.val = j.val + 2 then betaC (i.val + 1)
      else 0 := by
  classical
  simp only [arrayBandBaseFin, scaledLowerDifferenceFin, sub_mul, one_mul,
    mul_sub, mul_one]
  rcases i with ⟨_ | r, hir⟩
  · simp [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      scaledLowerShiftFin]
  · simp only [Matrix.sub_apply, Matrix.one_apply]
    rw [scaledLowerShiftFin_mul_apply_succ]
    rw [arrayUScale_succ_div N r hir,
      scaledLowerShiftFin_arrayUScale_apply_succ N r hir,
      scaledLowerShiftFin_arrayVScale_apply_succ N r hir]
    rcases j with ⟨j, hj⟩
    simp only [Fin.mk.injEq]
    have hα := arrayUWeight_add_arrayVWeight (r + 2) (by lia)
    rcases (by lia : r + 1 = j ∨ r = j ∨ r = j + 1 ∨
        (r + 1 ≠ j ∧ r ≠ j ∧ r ≠ j + 1)) with rfl | rfl | rfl | ⟨h1, h2, h3⟩
    · simp [show r ≠ r + 1 + 1 by lia]
    · simp
      linarith
    · simpa [show j + 1 + 1 ≠ j by lia, arrayVScale_succ_div N j (by lia)] using
        arrayUWeight_mul_arrayVWeight_pred (j + 3) (by lia)
    · simp [h1, h2, h3]

lemma arrayBandBaseFin_det (N : ℕ) : (arrayBandBaseFin N).det = 1 :=
  WeightedHessenberg.bandBase_det N arrayUScale arrayVScale
    (fun i => (arrayUScale_pos i).ne') (fun i => (arrayVScale_pos i).ne')

lemma arrayBandPolynomialMatrix_eq (N : ℕ) :
    (arrayBandBaseFin N).map Polynomial.C +
        (Polynomial.X : ℝ[X]) • (upperBidiagonalFin N 0).map Polynomial.C =
      lowerHessenbergTwo (fun n => Polynomial.C (alphaC n))
        (fun n => Polynomial.C (betaC n)) Polynomial.X (N + 1) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp [arrayBandBaseFin_apply, lowerHessenbergTwo,
]
  · have hji : j ≠ i := Ne.symm hij
    by_cases hsuper : j.val = i.val + 1
    · have hfalse1 : i.val ≠ i.val + 1 + 1 := by lia
      have hfalse2 : i.val ≠ i.val + 1 + 2 := by lia
      simp [arrayBandBaseFin_apply, lowerHessenbergTwo,
        hij, hsuper, hfalse1, hfalse2]
    · by_cases hsub : i.val = j.val + 1
      · have hsub2 : i.val ≠ j.val + 2 := by lia
        simp [arrayBandBaseFin_apply, lowerHessenbergTwo,
          hij, hsub]
        have hfalse : j.val ≠ j.val + 1 + 1 := by lia
        simp [hfalse]
      · by_cases hsub2 : i.val = j.val + 2
        · simp [arrayBandBaseFin_apply, lowerHessenbergTwo,
            hij, hsub2]
          have hfalse : j.val ≠ j.val + 2 + 1 := by lia
          simp [hfalse]
        · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp only [Matrix.add_apply, map_apply, Matrix.smul_apply,
            upperBidiagonalFin_apply, smul_eq_mul,
            lowerHessenbergTwo_apply, arrayBandBaseFin_apply, ite_eq_right hij,
            ite_eq_right hsub, ite_eq_right hsub2, ite_eq_right hji, ite_eq_right hsuper,
            ite_eq_right hval, map_zero, mul_zero, add_zero]

lemma arrayBandBaseFin_map_mul_arrayDetMatrix (N : ℕ) :
    (arrayBandBaseFin N).map Polynomial.C *
        (1 + (Polynomial.X : ℝ[X]) •
          (arrayKernelShiftFin N).map Polynomial.C) =
      (arrayBandBaseFin N).map Polynomial.C +
        (Polynomial.X : ℝ[X]) •
          (upperBidiagonalFin N 0).map Polynomial.C :=
  (WeightedHessenberg.bandPencil_eq N arrayUScale arrayVScale
    (fun i => (arrayUScale_pos i).ne') (fun i => (arrayVScale_pos i).ne') 0).symm

/-- The normalized array polynomial in its lower-Hessenberg determinant
form. -/
def arrayNormalizedDeterminant (n : ℕ) : ℝ[X] :=
  (lowerHessenbergTwo (fun m => Polynomial.C (alphaC m))
    (fun m => Polynomial.C (betaC m)) Polynomial.X n).det

lemma arrayNormalizedDeterminant_succ_eq (N : ℕ) :
    arrayNormalizedDeterminant (N + 1) = arrayDetPolynomialFin N := by
  rw [arrayNormalizedDeterminant, ← arrayBandPolynomialMatrix_eq]
  exact WeightedHessenberg.det_bandPencil N arrayUScale arrayVScale
    (fun i => (arrayUScale_pos i).ne') (fun i => (arrayVScale_pos i).ne') 0

theorem arrayNormalizedDeterminant_isPFPolynomial (n : ℕ) :
    IsPFPolynomial (arrayNormalizedDeterminant n) := by
  cases n with
  | zero => simpa [arrayNormalizedDeterminant] using IsPFPolynomial.one
  | succ N =>
      rw [arrayNormalizedDeterminant_succ_eq]
      exact arrayDetPolynomialFin_isPFPolynomial N

theorem arrayNormalizedDeterminant_recurrence (n : ℕ) :
    arrayNormalizedDeterminant (n + 3) =
      arrayNormalizedDeterminant (n + 2) +
        Polynomial.C (alphaC (n + 3)) * Polynomial.X *
          arrayNormalizedDeterminant (n + 1) +
        Polynomial.C (betaC (n + 3)) * Polynomial.X ^ 2 *
          arrayNormalizedDeterminant n :=
  lowerHessenbergTwo_det_recurrence
    (fun m => Polynomial.C (alphaC m))
    (fun m => Polynomial.C (betaC m)) Polynomial.X n

@[simp] theorem arrayNormalizedDeterminant_zero :
    arrayNormalizedDeterminant 0 = 1 := by
  simp [arrayNormalizedDeterminant]

@[simp] theorem arrayNormalizedDeterminant_one :
    arrayNormalizedDeterminant 1 = 1 := by
  simp [arrayNormalizedDeterminant, lowerHessenbergTwo]

@[simp] theorem arrayNormalizedDeterminant_two :
    arrayNormalizedDeterminant 2 = 1 + Polynomial.C (3 / 4) * Polynomial.X := by
  rw [arrayNormalizedDeterminant, Matrix.det_fin_two]
  norm_num [lowerHessenbergTwo, alphaC]

/-! ### Coefficient identification -/

/-- The factorial-normalized array polynomial, truncated at its natural
degree bound. -/
def arrayNormalizedCoefficientPolynomial (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (dNorm n k)

@[simp] theorem coeff_arrayNormalizedCoefficientPolynomial (n k : ℕ) :
    (arrayNormalizedCoefficientPolynomial n).coeff k =
      if k ≤ n then dNorm n k else 0 := by
  simpa only [arrayNormalizedCoefficientPolynomial, Nat.lt_succ_iff] using
    Polynomial.coeff_sum_range_monomial (dNorm n) (n + 1) k

lemma coeff_C_mul_X_pow_mul (a : ℝ) (r k : ℕ) (p : ℝ[X]) :
    (Polynomial.C a * Polynomial.X ^ r * p).coeff k =
      if r ≤ k then a * p.coeff (k - r) else 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> ring

lemma coeff_C_mul_X_mul (a : ℝ) (k : ℕ) (p : ℝ[X]) :
    (Polynomial.C a * Polynomial.X * p).coeff k =
      if 1 ≤ k then a * p.coeff (k - 1) else 0 := by
  simpa using coeff_C_mul_X_pow_mul a 1 k p

theorem arrayNormalizedCoefficientPolynomial_recurrence (m : ℕ) :
    arrayNormalizedCoefficientPolynomial (m + 3) =
      arrayNormalizedCoefficientPolynomial (m + 2) +
        Polynomial.C (alphaC (m + 3)) * Polynomial.X *
          arrayNormalizedCoefficientPolynomial (m + 1) +
        Polynomial.C (betaC (m + 3)) * Polynomial.X ^ 2 *
          arrayNormalizedCoefficientPolynomial m := by
  rw [show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp]
  ext k
  rcases k with _ | _ | l
  · simp
  · simp [coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul, dNorm_recurrence_one]
  · rcases lt_trichotomy l (m + 1) with hl | rfl | hl
    · simp [coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul, dNorm_recurrence_of_le m l (by lia),
        show l ≤ m by lia, show l ≤ m + 1 by lia]
    · simp [coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul, dNorm_self_eq_zero (m + 3) (by lia)]
    · simp [coeff_C_mul_X_mul, coeff_C_mul_X_pow_mul, show ¬l ≤ m + 1 by lia, show ¬l ≤ m by lia]

@[simp] theorem arrayNormalizedCoefficientPolynomial_zero :
    arrayNormalizedCoefficientPolynomial 0 = 1 := by
  norm_num [arrayNormalizedCoefficientPolynomial, dNorm, cWeight, eCube]

@[simp] theorem arrayNormalizedCoefficientPolynomial_one :
    arrayNormalizedCoefficientPolynomial 1 = 1 := by
  ext k
  rcases k with _ | _ | k
  · simp
  · simp [dNorm_self_eq_zero, Polynomial.coeff_one]
  · simp [show ¬k + 2 ≤ 1 by lia, Polynomial.coeff_one]

@[simp] theorem arrayNormalizedCoefficientPolynomial_two :
    arrayNormalizedCoefficientPolynomial 2 = 1 + Polynomial.C (3 / 4) * Polynomial.X := by
  have hone : dNorm 2 1 = 3 / 4 := by
    rw [dNorm_one_index, cWeight_one_index 2 (by lia)]
    norm_num
  ext k
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num [hone, Polynomial.coeff_one]
  · norm_num [dNorm_self_eq_zero, Polynomial.coeff_one]
  · simp [show ¬k + 3 ≤ 2 by lia, Polynomial.coeff_one]

theorem arrayNormalizedDeterminant_eq_coefficientPolynomial (n : ℕ) :
    arrayNormalizedDeterminant n = arrayNormalizedCoefficientPolynomial n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | _ | m
      · simp
      · simp
      · simp
      · rw [arrayNormalizedDeterminant_recurrence,
          arrayNormalizedCoefficientPolynomial_recurrence,
          ih (m + 2) (by lia), ih (m + 1) (by lia), ih m (by lia)]

@[simp] theorem coeff_arrayNormalizedDeterminant (n k : ℕ) :
    (arrayNormalizedDeterminant n).coeff k =
      if k ≤ n then dNorm n k else 0 := by
  rw [arrayNormalizedDeterminant_eq_coefficientPolynomial]
  exact coeff_arrayNormalizedCoefficientPolynomial n k

theorem coeff_arrayWeightedDeterminant (n k : ℕ) (hk : k ≤ n) :
    ((fallingSchur n)^[3] (arrayNormalizedDeterminant n)).coeff k = tArray n k := by
  rw [coeff_fallingSchur_iterate, coeff_arrayNormalizedDeterminant, ite_eq_left hk]
  exact (tArray_eq_descFactorial_pow_three_mul n k hk).symm

theorem arrayWeightedDeterminant_natDegree_le (n : ℕ) :
    ((fallingSchur n)^[3] (arrayNormalizedDeterminant n)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_fallingSchur_iterate, coeff_arrayNormalizedDeterminant,
    ite_eq_right (Nat.not_le.mpr hk)]
  ring

theorem coeff_zero_arrayWeightedDeterminant (n : ℕ) :
    ((fallingSchur n)^[3] (arrayNormalizedDeterminant n)).coeff 0 = 1 := by
  rw [coeff_fallingSchur_iterate, coeff_arrayNormalizedDeterminant,
    ite_eq_left (Nat.zero_le n)]
  simp

theorem arrayWeightedDeterminant_ne_zero (n : ℕ) :
    (fallingSchur n)^[3] (arrayNormalizedDeterminant n) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℝ[X] => p.coeff 0) h
  simp at this

end RealRooted
