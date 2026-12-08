module

public import RealRooted.Basic.Coefficients
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic

/-!
# The numerator interval for the A275442 recurrence

Theorem 2 of the unpublished refereed manuscript «A275442 · SHORT-ROUTE-FOUND»
(December 2026) concerns the rows of `(1-gz²)/(1-z-z²-yz⁴)`, for `0 ≤ g ≤ 1`.
Here we establish their recurrence, degree, and coefficient properties.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A275442

open Polynomial

/-- The parameter family with generating function `(1-gz²)/(1-z-z²-yz⁴)`. -/
noncomputable def polynomial (g : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | 2 => C (2 - g)
  | 3 => C (3 - g)
  | n + 4 => polynomial g (n + 3) + polynomial g (n + 2) + X * polynomial g n

/-- Every row has nonnegative coefficients throughout the numerator interval. -/
theorem polynomial_hasNonnegCoeffs {g : ℝ} (hg : g ≤ 1) (n : ℕ) :
    HasNonnegCoeffs (polynomial g n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact hasNonnegCoeffs_one
    | 1 => exact hasNonnegCoeffs_one
    | 2 => exact hasNonnegCoeffs_C (by linarith)
    | 3 => exact hasNonnegCoeffs_C (by linarith)
    | k + 4 =>
      exact ((ih (k + 3) (by lia)).add (ih (k + 2) (by lia))).add
        (hasNonnegCoeffs_X.mul (ih k (by lia)))

/-- The constant coefficient is strictly positive in every row. -/
theorem polynomial_coeff_zero_pos {g : ℝ} (hg : g ≤ 1) (n : ℕ) :
    0 < (polynomial g n).coeff 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [polynomial]
    | 1 => norm_num [polynomial]
    | 2 => simpa only [polynomial, coeff_C_zero] using (show 0 < 2 - g by linarith)
    | 3 => simpa only [polynomial, coeff_C_zero] using (show 0 < 3 - g by linarith)
    | k + 4 =>
      simpa only [polynomial, coeff_add, coeff_X_mul_zero, add_zero] using
        add_pos (ih (k + 3) (by lia)) (ih (k + 2) (by lia))

/-- No row of the parameter family vanishes. -/
theorem polynomial_ne_zero {g : ℝ} (hg : g ≤ 1) (n : ℕ) : polynomial g n ≠ 0 := by
  intro h
  have hp := polynomial_coeff_zero_pos hg n
  simp only [h, coeff_zero, lt_self_iff_false] at hp

/-- The recurrence bounds the degree by one quarter of the rank. -/
theorem polynomial_natDegree_le (g : ℝ) (n : ℕ) : (polynomial g n).natDegree ≤ n / 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [polynomial]
    | 1 => simp [polynomial]
    | 2 => simp [polynomial]
    | 3 => simp [polynomial]
    | k + 4 =>
      have h0 := ih k (by lia)
      have h2 := ih (k + 2) (by lia)
      have h3 := ih (k + 3) (by lia)
      rw [polynomial]
      compute_degree
      lia

/-- The prospective leading coefficient is attained and is strictly positive. -/
theorem polynomial_coeff_quarter_pos {g : ℝ} (hg : g ≤ 1) (n : ℕ) :
    0 < (polynomial g n).coeff (n / 4) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [polynomial]
    | 1 => norm_num [polynomial]
    | 2 => simpa only [polynomial, Nat.reduceDiv, coeff_C_zero] using
        (show 0 < 2 - g by linarith)
    | 3 => simpa only [polynomial, Nat.reduceDiv, coeff_C_zero] using
        (show 0 < 3 - g by linarith)
    | k + 4 =>
      rw [polynomial, coeff_add, coeff_add, show (k + 4) / 4 = k / 4 + 1 by lia,
        coeff_X_mul]
      have h2 := polynomial_hasNonnegCoeffs hg (k + 2) (k / 4 + 1)
      have h3 := polynomial_hasNonnegCoeffs hg (k + 3) (k / 4 + 1)
      linarith [ih k (by lia)]

/-- Every row has exactly degree `n / 4`, including both numerator endpoints. -/
theorem polynomial_natDegree {g : ℝ} (hg : g ≤ 1) (n : ℕ) :
    (polynomial g n).natDegree = n / 4 := by
  exact Nat.le_antisymm (polynomial_natDegree_le g n)
    (le_natDegree_of_ne_zero (polynomial_coeff_quarter_pos hg n).ne')

/-- The leading coefficient of every row is strictly positive. -/
theorem polynomial_leadingCoeff_pos {g : ℝ} (hg : g ≤ 1) (n : ℕ) :
    0 < (polynomial g n).leadingCoeff := by
  rw [leadingCoeff, polynomial_natDegree hg]
  exact polynomial_coeff_quarter_pos hg n

/-- The scalar generating series of the parameter family. -/
noncomputable def generatingSeries (g y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (polynomial g n).eval y

/-- Coefficients of the series are exactly evaluations of the native recurrence rows. -/
theorem coeff_generatingSeries (g y : ℝ) (n : ℕ) :
    PowerSeries.coeff n (generatingSeries g y) = (polynomial g n).eval y := by
  exact PowerSeries.coeff_mk _ _

/-- The recurrence gives the exact rational generating function for all parameters. -/
theorem denominator_mul_generatingSeries (g y : ℝ) :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 -
      PowerSeries.C y * PowerSeries.X ^ 4) * generatingSeries g y =
        1 - PowerSeries.C g * PowerSeries.X ^ 2 := by
  ext n
  match n with
  | 0 => simp [generatingSeries, polynomial, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | 1 => simp [generatingSeries, polynomial, sub_mul, mul_assoc,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul]
  | 2 => simp [generatingSeries, polynomial, sub_mul, mul_assoc,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul]; ring
  | 3 => simp [generatingSeries, polynomial, sub_mul, mul_assoc,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C_mul]; ring
  | k + 4 =>
    simp [generatingSeries, sub_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul, polynomial, eval_add, eval_mul, eval_X]; ring

end RealRooted.Applications.OEIS.A275442
