module

public import RealRooted.Combinatorics.BellCatalyticInterlacing
import RealRooted.Mathlib.RingTheory.Polynomial.Bernstein
import RealRooted.PosCombo
import Mathlib.Tactic

/-!
# Singleton immigration for threshold-Bell polynomials

The finite Bernstein expansion expresses singleton immigration as a nonnegative combination
of the canonical Pascal controls. Ordinary ordered-PF adjacency therefore implies the full
immigration interval of [issue #1990](https://github.com/PerAlexandersson/RealRooted/issues/1990).
-/

@[expose] public section

open Finset Polynomial

noncomputable section

namespace RealRooted

/-- The binomial transform marking independently immigrating singleton blocks by `t`. -/
def bellImmigration (j k : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ r ∈ range (k + 1), C ((k.choose r : ℝ) * t ^ r) * thresholdBell j (k - r)

/-- Nonnegative immigration preserves nonnegative coefficients. -/
theorem bellImmigration_hasNonnegCoeffs (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegCoeffs (bellImmigration j k t) := by
  apply hasNonnegCoeffs_finsetSum
  intro r _
  exact hasNonnegCoeffs_C_mul (mul_nonneg (by positivity) (pow_nonneg ht _))
    (thresholdBell_hasNonnegCoeffs j (k - r))

/-- Zero immigration recovers the original row. -/
@[simp] theorem bellImmigration_zero (j k : ℕ) :
    bellImmigration j k 0 = thresholdBell j k := by
  simp [bellImmigration, zero_pow_eq, apply_ite C, ite_mul]

/-- Unit immigration is the terminal Pascal control. -/
@[simp] theorem bellImmigration_one (j k : ℕ) :
    bellImmigration j k 1 = bellPascalState j k k := by
  simp [bellImmigration, bellPascalState]

private theorem sum_bernstein_eval_mul_choose (k r : ℕ) (hr : r ≤ k) (t : ℝ) :
    (∑ i ∈ range (k + 1), (bernsteinPolynomial ℝ k i).eval t * (i.choose r : ℝ)) =
      (k.choose r : ℝ) * t ^ r := by
  have hcoeff (i : ℕ) : Polynomial.bernsteinCoeff (X ^ r : ℝ[X]) k i =
      (i.choose r : ℝ) / (k.choose r : ℝ) := by
    simp only [Polynomial.bernsteinCoeff, coeff_X_pow, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_range]
    split_ifs with hri
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by lia)]
      simp
  have hexp := Polynomial.eq_sum_bernsteinPolynomial_of_natDegree_le
    (X ^ r : ℝ[X]) k (by simpa only [natDegree_X_pow] using hr)
  have h := congrArg (fun p : ℝ[X] => p.eval t) hexp
  simp only [hcoeff] at h
  simp only [eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
  have hkr : (k.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  calc
    _ = (k.choose r : ℝ) * ∑ i ∈ range (k + 1),
        ((i.choose r : ℝ) / (k.choose r : ℝ)) * (bernsteinPolynomial ℝ k i).eval t := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      field_simp
    _ = _ := by rw [← h]

/-- At unit immigration, the canonical catalytic endpoint is active plus remainder. -/
theorem bellImmigration_one_eq_active_remainder {j : ℕ} (hj : 2 ≤ j) (k : ℕ) :
    bellImmigration j k 1 = bellActive j k + bellRemainder j k := by
  rw [bellImmigration_one, bellPascalState_self hj]

/-- The finite Bernstein identity for singleton immigration. -/
theorem bellImmigration_eq_sum_bernstein (j k : ℕ) (t : ℝ) :
    bellImmigration j k t = ∑ i ∈ range (k + 1),
      C ((k.choose i : ℝ) * t ^ i * (1 - t) ^ (k - i)) * bellPascalState j k i := by
  have hext (i : ℕ) (hi : i ∈ range (k + 1)) :
      (∑ r ∈ range (i + 1),
        C ((bernsteinPolynomial ℝ k i).eval t * (i.choose r : ℝ)) *
          thresholdBell j (k - r)) =
      ∑ r ∈ range (k + 1),
        C ((bernsteinPolynomial ℝ k i).eval t * (i.choose r : ℝ)) *
          thresholdBell j (k - r) := by
    apply sum_subset (range_mono (by have := mem_range.mp hi; lia))
    intro r _ hr
    have hc : i.choose r = 0 := Nat.choose_eq_zero_of_lt (by
      have := not_lt.mp (mt mem_range.mpr hr)
      lia)
    rw [hc]
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul]
  calc
    bellImmigration j k t = ∑ i ∈ range (k + 1),
        C ((bernsteinPolynomial ℝ k i).eval t) * bellPascalState j k i := by
      simp only [bellImmigration, bellPascalState, mul_sum, ← mul_assoc, ← C_mul]
      rw [sum_congr rfl hext, sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← sum_mul, ← map_sum,
        sum_bernstein_eval_mul_choose k r (by have := mem_range.mp hr; lia) t]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_one,
        eval_natCast]

/-- Ordinary adjacency implies the full singleton-immigration interval. -/
theorem bellImmigration_interl_of_adjacency {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1)))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Interl (bellImmigration j k t) (thresholdBell j (k + 1)) := by
  rw [bellImmigration_eq_sum_bernstein]
  apply Interl.finsetSum_right_of_nonneg
  · intro i hi
    exact (bellPascalState_interl_of_adjacency hj hadj k i
      (by have := mem_range.mp hi; lia)).C_mul_left_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht _))
        (pow_nonneg (sub_nonneg.mpr ht1) _))
  · intro i _
    exact hasNonnegCoeffs_C_mul
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht _))
        (pow_nonneg (sub_nonneg.mpr ht1) _)) (bellPascalState_hasNonnegCoeffs j k i)

/-- The entire singleton-immigration interval consists of PF polynomials. -/
theorem bellImmigration_isPFPolynomial_of_adjacency {j : ℕ} (hj : 3 ≤ j)
    (hadj : ∀ k, IsPFPolynomial (thresholdBell j k) ∧
      Interl (thresholdBell j k) (thresholdBell j (k + 1)))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPFPolynomial (bellImmigration j k t) := by
  apply IsPFPolynomial.of_nonnegCoeffs_eq_zero_or_splits
    (bellImmigration_hasNonnegCoeffs j k ht)
  by_cases hz : bellImmigration j k t = 0
  · exact Or.inl hz
  · exact Or.inr ((bellImmigration_interl_of_adjacency hj hadj k ht ht1).toStrictInterl_of_ne
      hz (thresholdBell_ne_zero (by lia) _)).1.2

end RealRooted
