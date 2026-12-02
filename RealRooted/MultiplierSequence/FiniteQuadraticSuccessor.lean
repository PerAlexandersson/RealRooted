module

public import RealRooted.MultiplierSequence.FiniteQuadraticCaps
public import RealRooted.MultiplierSequence.Bidiagonal
public import RealRooted.Basic.ProperPosition
import RealRooted.AffineProperPosition
import RealRooted.AffineFamily
import RealRooted.Interlacing.Euclid
import RealRooted.PFPolynomial
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Positive-determinant quadratic successors

The positive integer weights of the unpublished manuscript “Quadratic Jensen caps
and the successor no-cutoff theorem”, section 3, give ordered PF successors through
any prescribed cap and fail at the next degree. Both coordinates contain the same
scalar image, so their positive linear factors cannot remove its nonreal roots.
Source: <https://github.com/PerAlexandersson/RealRooted/issues/1938>.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.QuadraticMultiplier

/-- The witness weight evaluated at the preceding integer, including `k = 0`. -/
def latePreviousWeight (m k : ℕ) : ℤ :=
  (2 * (m : ℤ) - 1) * ((k : ℤ) ^ 2 - k) + (2 * m + 1)

/-- The preceding weight at zero uses the integer argument `-1`, not natural subtraction. -/
theorem latePreviousWeight_zero (m : ℕ) : latePreviousWeight m 0 = 2 * m + 1 := by
  simp [latePreviousWeight]

/-- Shifting the preceding weight recovers the original witness. -/
theorem latePreviousWeight_succ (m k : ℕ) :
    latePreviousWeight m (k + 1) = lateWeight m k := by
  simp only [latePreviousWeight, lateWeight, Nat.cast_add, Nat.cast_one]
  ring

/-- The preceding weight is also quadratic in the falling factorial basis. -/
theorem weight_eq_latePreviousWeight (m k : ℕ) :
    weight (2 * m - 1) 0 (2 * m + 1) k = (latePreviousWeight m k : ℝ) := by
  simp only [weight, latePreviousWeight, Int.cast_add, Int.cast_mul, Int.cast_sub,
    Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  ring

/-- The boundary weight and every preceding weight are strictly positive. -/
theorem latePreviousWeight_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < latePreviousWeight m k := by
  cases k with
  | zero => rw [latePreviousWeight_zero]; positivity
  | succ k => rw [latePreviousWeight_succ]; exact lateWeight_pos hm k

/-- The four full-support coefficient weights of the paired successor. -/
def lateSuccessorWeights (m k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![2 * lateWeight m k, latePreviousWeight m k],
    ![lateWeight m k, 2 * latePreviousWeight m k]]

/-- All four coefficient sequences consist of strictly positive integers. -/
theorem lateSuccessorWeights_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (i j : Fin 2) :
    0 < lateSuccessorWeights m k i j := by
  have hw := lateWeight_pos hm k
  have hp := latePreviousWeight_pos hm k
  fin_cases i <;> fin_cases j
  · exact mul_pos (by norm_num) hw
  · exact hp
  · exact hw
  · exact mul_pos (by norm_num) hp

/-- Every visible determinant is three times the product of adjacent integer weights. -/
theorem lateSuccessorWeights_det (m k : ℕ) :
    (lateSuccessorWeights m k).det = 3 * lateWeight m k * latePreviousWeight m k := by
  rw [Matrix.det_fin_two]
  change 2 * lateWeight m k * (2 * latePreviousWeight m k) -
    latePreviousWeight m k * lateWeight m k = _
  ring

/-- Strict positivity holds at every index, including the boundary index zero. -/
theorem lateSuccessorWeights_det_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < (lateSuccessorWeights m k).det := by
  rw [lateSuccessorWeights_det]
  exact mul_pos (mul_pos (by norm_num) (lateWeight_pos hm k)) (latePreviousWeight_pos hm k)

/-- The first coordinate of the coefficient-bidiagonal successor. -/
def lateSuccessorLeft (m : ℕ) (R : ℝ) (h : ℝ[X]) : ℝ[X] :=
  bidiagonalOperator (fun k => R * (lateSuccessorWeights m k 0 0 : ℝ))
    (fun k => (lateSuccessorWeights m (k + 1) 0 1 : ℝ)) h

/-- The second coordinate of the coefficient-bidiagonal successor. -/
def lateSuccessorRight (m : ℕ) (R : ℝ) (h : ℝ[X]) : ℝ[X] :=
  bidiagonalOperator (fun k => R * (lateSuccessorWeights m k 1 0 : ℝ))
    (fun k => (lateSuccessorWeights m (k + 1) 1 1 : ℝ)) h

/-- The first coordinate retains the entire scalar image as a factor. -/
theorem lateSuccessorLeft_eq (m : ℕ) (R : ℝ) (h : ℝ[X]) :
    lateSuccessorLeft m R h =
      (C (2 * R) + X) * diagonalOperator (fun k => (lateWeight m k : ℝ)) h := by
  simp only [lateSuccessorLeft, lateSuccessorWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, latePreviousWeight_succ, Int.cast_mul, Int.cast_ofNat]
  ext k
  cases k with
  | zero =>
      simp only [coeff_bidiagonalOperator_zero, add_mul, coeff_add, coeff_C_mul,
        coeff_X_mul_zero, add_zero, coeff_diagonalOperator]
      ring
  | succ k =>
      simp only [coeff_bidiagonalOperator_succ, add_mul, coeff_add, coeff_C_mul,
        coeff_X_mul, coeff_diagonalOperator]
      ring

/-- The second coordinate has the other positive linear factor. -/
theorem lateSuccessorRight_eq (m : ℕ) (R : ℝ) (h : ℝ[X]) :
    lateSuccessorRight m R h =
      (C R + C 2 * X) * diagonalOperator (fun k => (lateWeight m k : ℝ)) h := by
  simp only [lateSuccessorRight, lateSuccessorWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one, latePreviousWeight_succ, Int.cast_mul, Int.cast_ofNat]
  ext k
  cases k with
  | zero =>
      simp only [coeff_bidiagonalOperator_zero, add_mul, mul_assoc, coeff_add, coeff_C_mul,
        coeff_X_mul_zero, add_zero, mul_zero, coeff_diagonalOperator]
  | succ k =>
      simp only [coeff_bidiagonalOperator_succ, add_mul, mul_assoc, coeff_add, coeff_C_mul,
        coeff_X_mul, coeff_diagonalOperator]

/-- The successor coordinates raise the input degree by at most one. -/
theorem lateSuccessor_natDegree_le (m : ℕ) (R : ℝ) (h : ℝ[X]) :
    (lateSuccessorLeft m R h).natDegree ≤ h.natDegree + 1 ∧
      (lateSuccessorRight m R h).natDegree ≤ h.natDegree + 1 := by
  exact ⟨natDegree_bidiagonalOperator_le _ _ _, natDegree_bidiagonalOperator_le _ _ _⟩

/-- The two successors preserve coefficient nonnegativity in every degree. -/
theorem lateSuccessor_hasNonnegCoeffs {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R)
    {h : ℝ[X]} (hh : HasNonnegCoeffs h) :
    HasNonnegCoeffs (lateSuccessorLeft m R h) ∧
      HasNonnegCoeffs (lateSuccessorRight m R h) := by
  exact ⟨hh.bidiagonalOperator
      (fun k => mul_nonneg hR (Int.cast_nonneg (lateSuccessorWeights_pos hm k 0 0).le))
      (fun k => Int.cast_nonneg (lateSuccessorWeights_pos hm (k + 1) 0 1).le),
    hh.bidiagonalOperator
      (fun k => mul_nonneg hR (Int.cast_nonneg (lateSuccessorWeights_pos hm k 1 0).le))
      (fun k => Int.cast_nonneg (lateSuccessorWeights_pos hm (k + 1) 1 1).le)⟩

/-- The polynomial Wronskian has the repository's nonpositive orientation. -/
theorem lateSuccessor_wronskian (m : ℕ) (R : ℝ) (h : ℝ[X]) :
    (lateSuccessorLeft m R h).derivative * lateSuccessorRight m R h -
      lateSuccessorLeft m R h * (lateSuccessorRight m R h).derivative =
      -C (3 * R) * (diagonalOperator (fun k => (lateWeight m k : ℝ)) h) ^ 2 := by
  rw [lateSuccessorLeft_eq, lateSuccessorRight_eq]
  simp only [derivative_mul, derivative_add, derivative_C, derivative_ofNat,
    derivative_X, zero_add, zero_mul, mul_one, map_mul, map_ofNat]
  ring

/-- Positive linear multiplication preserves PF and the directed comparison of the pair. -/
private theorem linear_pair_isPF_interl {R : ℝ} (hR : 0 < R) {K : ℝ[X]}
    (hK : IsPFPolynomial K) :
    IsPFPolynomial ((C (2 * R) + X) * K) ∧
      IsPFPolynomial ((C R + C 2 * X) * K) ∧
      Interl ((C (2 * R) + X) * K) ((C R + C 2 * X) * K) := by
  have hL : IsPFPolynomial (C (2 * R) + X) := by
    simpa only [add_comm] using isPFPolynomial_X_add_C (by positivity : 0 ≤ 2 * R)
  have hG : IsPFPolynomial (C R + C 2 * X) := by
    apply IsPFPolynomial.of_realRooted_nonneg
    · simpa only [add_comm] using
        hasNonnegCoeffs_affine_linear (by norm_num : (0 : ℝ) ≤ 2) hR.le
    · have hlin := isRealRooted_affine_factor (s := (2 : ℝ)) (t := R) (by norm_num)
      simpa only [add_comm] using hlin.2
  refine ⟨hL.mul hK, hG.mul hK, ?_⟩
  by_cases hK0 : K = 0
  · simp only [hK0, mul_zero]
    exact interl_zero_left 0
  have hlin := strictInterl_affine_linear_affine_linear_of_cross
    (u := (1 : ℝ)) (v := 2 * R) (U := 2) (V := R)
    (by norm_num) (by norm_num) (by linarith)
  have hmul := (hlin.mul_both_of_splits hK.splits hK0).toInterl
  simpa only [map_one, one_mul, mul_comm, add_comm] using hmul

/-- Every PF input through the prescribed cap has two PF coordinates in the required order. -/
theorem lateSuccessor_isPF_interl {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    {h : ℝ[X]} (hh : IsPFPolynomial h) (hdeg : h.natDegree ≤ m) :
    IsPFPolynomial (lateSuccessorLeft m R h) ∧
      IsPFPolynomial (lateSuccessorRight m R h) ∧
      Interl (lateSuccessorLeft m R h) (lateSuccessorRight m R h) := by
  rw [lateSuccessorLeft_eq, lateSuccessorRight_eq]
  exact linear_pair_isPF_interl hR
    (((lateWeight_isFinitePFMultiplierSequence_iff hm m).mpr le_rfl) hh hdeg)

/-- The first scalar failure does not split, since its coefficients remain nonnegative. -/
theorem lateWeight_first_failure_not_splits {m : ℕ} (hm : 1 ≤ m) :
    ¬ (diagonalOperator (fun k => (lateWeight m k : ℝ))
      ((X + 1) ^ (m + 1))).Splits := by
  intro hs
  apply (lateWeight_first_failure hm).2
  exact IsPFPolynomial.of_realRooted_nonneg
    ((lateWeight_first_failure hm).1.hasNonnegCoeffs.diagonalOperator
      (fun k => Int.cast_nonneg (lateWeight_pos hm k).le)) hs

/-- The positive linear factors cannot remove the first failed scalar image's nonreal roots. -/
theorem lateSuccessor_first_failure_not_splits {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    ¬ (lateSuccessorLeft m R ((X + 1) ^ (m + 1))).Splits ∧
      ¬ (lateSuccessorRight m R ((X + 1) ^ (m + 1))).Splits := by
  have hL : (C (2 * R) + X : ℝ[X]) ≠ 0 := by
    simpa only [add_comm] using X_add_C_ne_zero (2 * R)
  have hG : (C R + C 2 * X : ℝ[X]) ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hz
    norm_num at hc
  constructor
  · intro hs
    rw [lateSuccessorLeft_eq] at hs
    exact lateWeight_first_failure_not_splits hm
      ((splits_mul'.mp hs).2.resolve_right hL)
  · intro hs
    rw [lateSuccessorRight_eq] at hs
    exact lateWeight_first_failure_not_splits hm
      ((splits_mul'.mp hs).2.resolve_right hG)

/-- At the next cap both successor coordinates fail PF. -/
theorem lateSuccessor_first_failure {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    ¬ IsPFPolynomial (lateSuccessorLeft m R ((X + 1) ^ (m + 1))) ∧
      ¬ IsPFPolynomial (lateSuccessorRight m R ((X + 1) ^ (m + 1))) := by
  have hs := lateSuccessor_first_failure_not_splits hm R
  exact ⟨fun hp => hs.1 hp.splits, fun hp => hs.2 hp.splits⟩

/-- No proposed successor cap suffices, even for full-support positive integer quadratic
weights with strictly positive determinants at every index. The displayed definitions retain
the fixed second-order Weyl form and the two output coordinates. -/
theorem lateSuccessor_no_uniform_cap (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ∧
      (∀ k i j, 0 < lateSuccessorWeights m k i j) ∧
      (∀ k, 0 < (lateSuccessorWeights m k).det) ∧
      (∀ R : ℝ, 0 < R → ∀ h : ℝ[X], IsPFPolynomial h → h.natDegree ≤ n →
        IsPFPolynomial (lateSuccessorLeft m R h) ∧
          IsPFPolynomial (lateSuccessorRight m R h) ∧
          Interl (lateSuccessorLeft m R h) (lateSuccessorRight m R h)) ∧
      (∀ R : ℝ, 0 < R →
        ¬ IsPFPolynomial (lateSuccessorLeft m R ((X + 1) ^ (m + 1))) ∧
          ¬ IsPFPolynomial (lateSuccessorRight m R ((X + 1) ^ (m + 1)))) := by
  let m := n + 1
  have hm : 1 ≤ m := by dsimp only [m]; lia
  refine ⟨m, hm, by dsimp only [m]; lia, lateSuccessorWeights_pos hm,
    lateSuccessorWeights_det_pos hm, ?_, fun R _ => lateSuccessor_first_failure hm R⟩
  intro R hR h hh hdeg
  exact lateSuccessor_isPF_interl hm hR hh (hdeg.trans (by dsimp only [m]; lia))

end RealRooted.QuadraticMultiplier
