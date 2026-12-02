module

public import RealRooted.ExponentialRows.SubstitutionRows
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic

/-!
# The cubic rows

For real `lam` and `s`, `cubicExponentialRow lam s n` is the insertion row with block weights
`1 ↦ lam + X`, `2 ↦ 2 s X`, `3 ↦ 6 X`, that is the polynomial
`n! [z^n] exp (lam z + t (z + s z ^ 2 + z ^ 3))` in the variable `t`. We prove the order-three
recurrence and the derivative identity of the rows, that they are monic of degree `n`, and that
their coefficients are nonnegative for `0 ≤ lam` and `0 ≤ s`.

Source: RealRooted #2415, comment of 29 November 2026,
https://github.com/PerAlexandersson/RealRooted/issues/2415#issuecomment-7263745721; ported from
https://github.com/silverdolphin863/realrooted-cubic-threshold (commit e6460452).
-/

@[expose] public section

open Polynomial

namespace RealRooted.ExponentialRows

/-- The block weights `1 ↦ lam + X`, `2 ↦ 2 s X`, `3 ↦ 6 X` and `r ↦ 0` for all other `r`. -/
noncomputable def cubicBlockWeights (lam s : ℝ) : ℕ → ℝ[X]
  | 1 => C lam + X
  | 2 => C (2 * s) * X
  | 3 => C 6 * X
  | _ => 0

/-- The insertion row with block weights `cubicBlockWeights lam s`. -/
noncomputable def cubicExponentialRow (lam s : ℝ) (n : ℕ) : ℝ[X] :=
  insertionRow (cubicBlockWeights lam s) n

/-- The block weights `cubicBlockWeights lam s` are the weights `affineBlockWeights A B` for
`A = lam X` and `B = X + s X ^ 2 + X ^ 3`. -/
theorem cubicBlockWeights_eq_affineBlockWeights (lam s : ℝ) :
    cubicBlockWeights lam s = affineBlockWeights (PowerSeries.C lam * PowerSeries.X)
      (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  funext n
  rcases n with _|_|_|_|n <;>
    simp [cubicBlockWeights, affineBlockWeights, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, PowerSeries.coeff_X_pow, Nat.factorial]

/-- The row `cubicExponentialRow lam s n` is the insertion row of `affineBlockWeights A B` for
`A = lam X` and `B = X + s X ^ 2 + X ^ 3`. -/
theorem cubicExponentialRow_eq_insertionRow (lam s : ℝ) (n : ℕ) :
    cubicExponentialRow lam s n = insertionRow
      (affineBlockWeights (PowerSeries.C lam * PowerSeries.X)
        (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) n := by
  rw [cubicExponentialRow, cubicBlockWeights_eq_affineBlockWeights]

/-- For `0 ≤ lam` and `0 ≤ s`, every row `cubicExponentialRow lam s n` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_cubicExponentialRow {lam s : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s) (n : ℕ) :
    HasNonnegCoeffs (cubicExponentialRow lam s n) := by
  apply hasNonnegCoeffs_insertionRow
  intro r
  rcases r with _|_|_|_|n
  · exact hasNonnegCoeffs_zero
  · exact (hasNonnegCoeffs_C hl).add hasNonnegCoeffs_X
  · exact hasNonnegCoeffs_C_mul (by positivity) hasNonnegCoeffs_X
  · exact hasNonnegCoeffs_C_mul (by norm_num) hasNonnegCoeffs_X
  · exact hasNonnegCoeffs_zero

/-- The row `cubicExponentialRow lam s 0` is `1`. -/
@[simp] theorem cubicExponentialRow_zero (lam s : ℝ) : cubicExponentialRow lam s 0 = 1 :=
  insertionRow_zero _

/-- The row `cubicExponentialRow lam s 1` is `lam + X`. -/
theorem cubicExponentialRow_one (lam s : ℝ) : cubicExponentialRow lam s 1 = C lam + X := by
  simp [cubicExponentialRow, insertionRow_succ, cubicBlockWeights]

/-- The row `cubicExponentialRow lam s 2` is `(lam + X) ^ 2 + 2 s X`. -/
theorem cubicExponentialRow_two (lam s : ℝ) :
    cubicExponentialRow lam s 2 = (C lam + X) ^ 2 + C (2 * s) * X := by
  simp [cubicExponentialRow, insertionRow_succ, cubicBlockWeights, Finset.sum_range_succ, pow_two]

/-- Order-three recurrence of the rows: `cubicExponentialRow lam s (n + 3)` is
`(lam + X) * cubicExponentialRow lam s (n + 2) + 2 s (n + 2) X * cubicExponentialRow lam s (n + 1)
+ 3 (n + 2) (n + 1) X * cubicExponentialRow lam s n`. -/
theorem cubicExponentialRow_add_three (lam s : ℝ) (n : ℕ) :
    cubicExponentialRow lam s (n + 3) = (C lam + X) * cubicExponentialRow lam s (n + 2) +
      C (2 * s * ((n : ℝ) + 2)) * X * cubicExponentialRow lam s (n + 1) +
      C (3 * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * X * cubicExponentialRow lam s n := by
  rw [cubicExponentialRow, insertionRow_succ]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [cubicBlockWeights, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, map_one, one_mul, Nat.sub_zero, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_cancel, Nat.reduceSubDiff]
  change _ = (C lam + X) * insertionRow _ (n + 2) + _ + _
  unfold cubicExponentialRow
  have hchoose : (((n + 2).choose 2 : ℕ) : ℝ) * 6 = 3 * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  simp only [← mul_assoc, ← map_mul] at *
  rw [hchoose]
  simp only [map_mul, map_add, map_ofNat, map_natCast]
  ring

private theorem natDegree_C_X_mul_bound (r : ℝ) (p : ℝ[X]) :
    (C r * X * p).natDegree ≤ 1 + p.natDegree := by
  rw [mul_assoc]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le ..).trans (by simp))

/-- The row `cubicExponentialRow lam s n` is monic of degree `n`. -/
theorem isMonicOfDegree_cubicExponentialRow (lam s : ℝ) (n : ℕ) :
    IsMonicOfDegree (cubicExponentialRow lam s n) n := by
  have hA : IsMonicOfDegree (C lam + X) 1 := by
    rw [add_comm]
    exact isMonicOfDegree_X_add_one _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|_|n
    · exact isMonicOfDegree_zero_iff.mpr (cubicExponentialRow_zero ..)
    · rw [cubicExponentialRow_one]
      exact hA
    · rw [cubicExponentialRow_two]
      apply (hA.pow 2).add_right
      exact (natDegree_C_mul_le ..).trans_lt (by simp)
    · rw [cubicExponentialRow_add_three]
      have h₂ := ih (n + 2) (by lia)
      have h₁ := ih (n + 1) (by lia)
      have h₀ := ih n (by lia)
      have htop : IsMonicOfDegree ((C lam + X) * cubicExponentialRow lam s (n + 2)) (n + 3) := by
        convert hA.mul h₂ using 1
        lia
      apply (htop.add_right _).add_right
      · have h := natDegree_C_X_mul_bound (3 * ((n : ℝ) + 2) * ((n : ℝ) + 1))
          (cubicExponentialRow lam s n)
        rw [h₀.natDegree_eq] at h
        lia
      · have h := natDegree_C_X_mul_bound (2 * s * ((n : ℝ) + 2))
          (cubicExponentialRow lam s (n + 1))
        rw [h₁.natDegree_eq] at h
        lia

/-- Every row `cubicExponentialRow lam s n` is monic. -/
theorem monic_cubicExponentialRow (lam s : ℝ) (n : ℕ) : (cubicExponentialRow lam s n).Monic :=
  (isMonicOfDegree_cubicExponentialRow lam s n).monic

/-- The row `cubicExponentialRow lam s n` has degree `n`. -/
theorem natDegree_cubicExponentialRow (lam s : ℝ) (n : ℕ) :
    (cubicExponentialRow lam s n).natDegree = n :=
  (isMonicOfDegree_cubicExponentialRow lam s n).natDegree_eq

/-- The derivative of `cubicExponentialRow lam s (n + 3)` is
`(n + 3) * cubicExponentialRow lam s (n + 2) + s (n + 3) (n + 2) * cubicExponentialRow lam s (n + 1)
+ (n + 3) (n + 2) (n + 1) * cubicExponentialRow lam s n`. -/
theorem derivative_cubicExponentialRow_add_three (lam s : ℝ) (n : ℕ) :
    (cubicExponentialRow lam s (n + 3)).derivative =
      C ((n : ℝ) + 3) * cubicExponentialRow lam s (n + 2) +
      C (s * ((n : ℝ) + 3) * ((n : ℝ) + 2)) * cubicExponentialRow lam s (n + 1) +
      C (((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1)) * cubicExponentialRow lam s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|_|_|n
    rotate_left 3
    · have h₂ := ih (n + 2) (by lia)
      have h₁ := ih (n + 1) (by lia)
      have h₀ := ih n (by lia)
      rw [cubicExponentialRow_add_three lam s (n + 3)]
      simp only [derivative_add, derivative_mul, derivative_X, derivative_C]
      rw [h₂, h₁, h₀]
      rw [cubicExponentialRow_add_three lam s (n + 2), cubicExponentialRow_add_three lam s (n + 1),
        cubicExponentialRow_add_three lam s n]
      simp only [map_add, map_mul, map_ofNat, map_natCast, Nat.cast_add, Nat.cast_ofNat,
        Nat.add_assoc, Nat.reduceAdd, map_one]
      ring
    · norm_num [cubicExponentialRow, insertionRow, cubicBlockWeights, Finset.sum_range_succ,
        derivative_mul, derivative_pow, map_mul, map_add, Nat.choose]
      simp only [Polynomial.C_ofNat]
      ring
    · norm_num [cubicExponentialRow, insertionRow, cubicBlockWeights, Finset.sum_range_succ,
        derivative_mul, derivative_pow, map_mul, map_add, Nat.choose]
      simp only [Polynomial.C_ofNat]
      ring
    · norm_num [cubicExponentialRow, insertionRow, cubicBlockWeights, Finset.sum_range_succ,
        derivative_mul, derivative_pow, map_mul, map_add, Nat.choose]
      simp only [Polynomial.C_ofNat]
      ring

/-- The row `cubicExponentialRow lam s n` is the factorial-scaled `n`-th coefficient of the formal
exponential of `lam z + t (z + s z ^ 2 + z ^ 3)` in the variable `t`. -/
theorem cubicExponentialRow_eq_factorialCoeff (lam s : ℝ) (n : ℕ) :
    cubicExponentialRow lam s n = factorialCoeff ((PowerSeries.exp ℝ[X]).subst
      (PowerSeries.map C (PowerSeries.C lam * PowerSeries.X) + PowerSeries.C X * PowerSeries.map C
        (PowerSeries.X + PowerSeries.C s * PowerSeries.X ^ 2 + PowerSeries.X ^ 3))) n := by
  rw [cubicExponentialRow_eq_insertionRow]
  exact insertionRow_affineBlockWeights_eq_exponential (by simp) (by simp) n

end RealRooted.ExponentialRows
