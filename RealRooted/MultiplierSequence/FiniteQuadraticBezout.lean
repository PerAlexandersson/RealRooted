module

public import RealRooted.MultiplierSequence.FiniteQuadraticSuccessor
public import RealRooted.Bezoutian.MatrixBasics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rank-one Bézout matrices with failed coordinate PF

The unpublished manuscript “Quadratic Jensen caps and the successor no-cutoff
 theorem”, section 4, exhibits a positive semidefinite mixed Bézout matrix whose
coordinates both fail PF. Thus coordinate real-rootedness must remain a separate
hypothesis of a weak directed Bézout criterion; PSD alone cannot replace it.
The general weak criterion tracked by #1936 is not assumed here.
Source: <https://github.com/PerAlexandersson/RealRooted/issues/1938>.
-/

public section

open Polynomial Matrix

noncomputable section

namespace RealRooted.QuadraticMultiplier

/-- The successor kernel is the positive rank-one polynomial kernel, with the
factor `X - Y` retained to make the identity valid also on the diagonal. -/
theorem lateSuccessor_bezout_kernel (m : ℕ) (R : ℝ) (h : ℝ[X]) :
    (lateSuccessorRight m R h).map (C : ℝ →+* ℝ[X]) * C (lateSuccessorLeft m R h) -
      (lateSuccessorLeft m R h).map (C : ℝ →+* ℝ[X]) * C (lateSuccessorRight m R h) =
      (X - C (X : ℝ[X])) * C (C (3 * R)) *
        (diagonalOperator (fun k => (lateWeight m k : ℝ)) h).map C *
        C (diagonalOperator (fun k => (lateWeight m k : ℝ)) h) := by
  rw [lateSuccessorLeft_eq, lateSuccessorRight_eq]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
    Polynomial.map_ofNat, map_mul, map_add, map_ofNat]
  ring

/-- The constant row of the common-factor Bézoutian starts the coefficient induction. -/
private theorem bezoutEntry_linear_mul_zero (R : ℝ) (K : ℝ[X]) (j : ℕ) :
    bezoutEntry ((C R + C 2 * X) * K) ((C (2 * R) + X) * K) 0 j =
      3 * R * K.coeff 0 * K.coeff j := by
  simp only [bezoutEntry, Polynomial.bezoutEntry, bezoutSeqEntry,
    min_eq_left (Nat.zero_le j), zero_add, Finset.sum_range_one, Nat.sub_zero,
    add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
    mul_zero, add_zero]
  ring

/-- Telescoping the coefficient kernel yields its rank-one entries in every degree. -/
private theorem bezoutEntry_linear_mul (R : ℝ) (K : ℝ[X]) (i j : ℕ) :
    bezoutEntry ((C R + C 2 * X) * K) ((C (2 * R) + X) * K) i j =
      3 * R * K.coeff i * K.coeff j := by
  have hF (k : ℕ) : ((C (2 * R) + X) * K).coeff (k + 1) =
      (2 * R) * K.coeff (k + 1) + K.coeff k := by
    simp only [add_mul, coeff_add, coeff_C_mul, coeff_X_mul]
  have hG (k : ℕ) : ((C R + C 2 * X) * K).coeff (k + 1) =
      R * K.coeff (k + 1) + 2 * K.coeff k := by
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
  induction i generalizing j with
  | zero => exact bezoutEntry_linear_mul_zero R K j
  | succ i ih =>
      cases j with
      | zero =>
          rw [bezoutEntry.comm, bezoutEntry_linear_mul_zero]
          ring
      | succ j =>
          have ht := Polynomial.bezoutEntry.telescoping
            ((C R + C 2 * X) * K) ((C (2 * R) + X) * K) i (j + 1)
          change bezoutEntry _ _ i (j + 1 + 1) - bezoutEntry _ _ (i + 1) (j + 1) = _
            at ht
          rw [ih] at ht
          simp only [hF, hG] at ht
          linear_combination -ht

/-- The mixed Bézout matrix is a positive scalar times the coefficient outer product,
for arbitrary real input, with no real-rootedness assumption. -/
theorem lateSuccessor_bezoutMatrix_eq (n m : ℕ) (R : ℝ) (h : ℝ[X]) :
    bezoutMatrix n (lateSuccessorRight m R h) (lateSuccessorLeft m R h) =
      (3 * R) • vecMulVec
        (fun i : Fin n => (diagonalOperator (fun k => (lateWeight m k : ℝ)) h).coeff i)
        (fun i : Fin n => (diagonalOperator (fun k => (lateWeight m k : ℝ)) h).coeff i) := by
  rw [lateSuccessorLeft_eq, lateSuccessorRight_eq]
  ext i j
  change bezoutEntry _ _ i j = (3 * R) *
    ((diagonalOperator (fun k => (lateWeight m k : ℝ)) h).coeff i *
      (diagonalOperator (fun k => (lateWeight m k : ℝ)) h).coeff j)
  rw [bezoutEntry_linear_mul]
  ring

/-- A nonnegative parameter gives a positive semidefinite mixed Bézout matrix,
even when the common scalar factor has nonreal roots. -/
theorem lateSuccessor_bezoutMatrix_posSemidef (n m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (h : ℝ[X]) :
    (bezoutMatrix n (lateSuccessorRight m R h) (lateSuccessorLeft m R h)).PosSemidef := by
  rw [lateSuccessor_bezoutMatrix_eq]
  have hGram := posSemidef_vecMulVec_self_star
    (fun i : Fin n => (diagonalOperator (fun k => (lateWeight m k : ℝ)) h).coeff i)
  simp only [star_trivial] at hGram
  exact hGram.smul (mul_nonneg (by norm_num) hR)

/-- The first failed input gives a PSD mixed Bézout matrix and two coordinates
that fail PF. The size is the correct successor output cap, not a smaller truncation. -/
theorem lateSuccessor_posSemidef_not_isPF {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    IsPFPolynomial ((X + 1 : ℝ[X]) ^ (m + 1)) ∧
      (bezoutMatrix (m + 2)
        (lateSuccessorRight m R ((X + 1) ^ (m + 1)))
        (lateSuccessorLeft m R ((X + 1) ^ (m + 1)))).PosSemidef ∧
      ¬ IsPFPolynomial (lateSuccessorLeft m R ((X + 1) ^ (m + 1))) ∧
      ¬ IsPFPolynomial (lateSuccessorRight m R ((X + 1) ^ (m + 1))) := by
  exact ⟨(lateWeight_first_failure hm).1,
    lateSuccessor_bezoutMatrix_posSemidef _ _ hR.le _, lateSuccessor_first_failure hm R⟩

/-- Nonnegative coefficients and the correct output cap do not rescue the bare mixed
PSD test: both coordinates still have nonreal roots. -/
theorem lateSuccessor_posSemidef_not_splits {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ F G : ℝ[X], HasNonnegCoeffs F ∧ HasNonnegCoeffs G ∧
      F.natDegree ≤ m + 2 ∧ G.natDegree ≤ m + 2 ∧
      (bezoutMatrix (m + 2) G F).PosSemidef ∧ ¬ F.Splits ∧ ¬ G.Splits := by
  let h : ℝ[X] := (X + 1) ^ (m + 1)
  have hnn := lateSuccessor_hasNonnegCoeffs hm hR.le
    (lateWeight_first_failure hm).1.hasNonnegCoeffs
  have hdeg := lateSuccessor_natDegree_le m R h
  have hinput : h.natDegree ≤ m + 1 := natDegree_X_add_one_pow_le _
  refine ⟨lateSuccessorLeft m R h, lateSuccessorRight m R h, hnn.1, hnn.2,
    hdeg.1.trans (by lia), hdeg.2.trans (by lia),
    lateSuccessor_bezoutMatrix_posSemidef _ _ hR.le h,
    lateSuccessor_first_failure_not_splits hm R⟩

end RealRooted.QuadraticMultiplier
