/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A176331
public import RealRooted.PowerSeries.Narayana.GeneratingFunction
import RealRooted.PowerSeries.LagrangeGeometric
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# The quadratic generating function of the A176331 binomial model

Lagrange inversion identifies the existing binomial rows with the derivative
of a weighted Narayana composite plus a reflected reciprocal. Clearing unit
denominators gives equations (2) and (3) of RealRooted issue #2238.
-/

@[expose] public noncomputable section

namespace RealRooted.Applications.OEIS.A176331

open PowerSeries

/-- The reciprocal weight in the geometric-section Lagrange formula. -/
def kernelReciprocal : PowerSeries (Polynomial ℝ) :=
  Ring.inverse ((NarayanaSeries.kernel : PowerSeries (Polynomial ℝ)) + 1)

/-- The quadratic denominator `2-(1+x)t+xt²`. -/
def denominator : PowerSeries (Polynomial ℝ) :=
  2 - (1 + C Polynomial.X) * X + C Polynomial.X * X ^ 2

/-- The quadratic discriminant `1-2(1+x)t+(1-x)²t²`. -/
def discriminant : PowerSeries (Polynomial ℝ) :=
  1 - 2 * (1 + C Polynomial.X) * X + (1 - C Polynomial.X) ^ 2 * X ^ 2

/-- The linear numerator `3-(1+x)t`. -/
def numerator : PowerSeries (Polynomial ℝ) := 3 - (1 + C Polynomial.X) * X

/-- The square-root branch selected by the zero-constant Narayana series. -/
def squareRoot : PowerSeries (Polynomial ℝ) :=
  1 - (1 + C Polynomial.X) * X - 2 * C Polynomial.X * X * NarayanaSeries.series

/-- The generating function of the alternating binomial sections. -/
def generatingFunction : PowerSeries (Polynomial ℝ) :=
  derivative NarayanaSeries.series * subst NarayanaSeries.series kernelReciprocal +
    rescale (-1) kernelReciprocal

/-- The geometric denominator has the specified reciprocal. -/
theorem kernel_mul_kernelReciprocal :
    ((NarayanaSeries.kernel : PowerSeries (Polynomial ℝ)) + 1) * kernelReciprocal = 1 := by
  apply Ring.mul_inverse_cancel
  rw [isUnit_iff_constantCoeff]
  norm_num only [NarayanaSeries.kernel, map_add, map_mul, constantCoeff_one,
    constantCoeff_X, mul_zero, add_zero, one_mul]
  simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).map Polynomial.C

/-- The reflected reciprocal is exactly the reciprocal of the quadratic denominator. -/
theorem denominator_mul_rescale_kernelReciprocal :
    denominator * rescale (-1) kernelReciprocal = 1 := by
  have h := congrArg (rescale (-1 : Polynomial ℝ)) kernel_mul_kernelReciprocal
  have hc : rescale (-1 : Polynomial ℝ) (C Polynomial.X) = C Polynomial.X := by
    ext n
    simp only [coeff_rescale, coeff_C]
    split_ifs with hn
    · subst n; simp
    · simp
  have he : rescale (-1 : Polynomial ℝ) (NarayanaSeries.kernel + 1) = denominator := by
    simp only [NarayanaSeries.kernel, map_add, map_mul, map_one, rescale_neg_one_X, hc,
      denominator]
    ring
  rwa [map_mul, map_one, he] at h

/-- Lagrange inversion gives the diagonal of each finite alternating geometric section. -/
theorem coeff_generatingFunction_eq_section (n : ℕ) :
    coeff n generatingFunction = coeff n
      (∑ j ∈ Finset.range (n + 1),
        (-1 : PowerSeries (Polynomial ℝ)) ^ (n - j) * NarayanaSeries.kernel ^ j) := by
  apply coeff_lagrange_geometric
  · rw [isUnit_iff_constantCoeff]
    simp [NarayanaSeries.kernel]
  · exact NarayanaSeries.constantCoeff_series
  · have hs : HasSubst (NarayanaSeries.series : PowerSeries (Polynomial ℝ)) :=
      HasSubst.of_constantCoeff_zero' NarayanaSeries.constantCoeff_series
    have hone : subst (NarayanaSeries.series (A := ℝ))
        (1 : PowerSeries (Polynomial ℝ)) = 1 := by
      rw [← coe_substAlgHom (R := Polynomial ℝ) hs, map_one]
    simpa only [NarayanaSeries.kernel, subst_mul hs, subst_add hs, hone,
      subst_X hs, subst_C, ← C_apply, mul_assoc] using (NarayanaSeries.series_eq (A := ℝ))
  · exact kernel_mul_kernelReciprocal

/-- The generating function has exactly the existing binomial-model coefficients,
including positions above the support and the constant row. -/
theorem coeff_generatingFunction (n : ℕ) : coeff n generatingFunction = polynomial n := by
  rw [coeff_generatingFunction_eq_section]
  ext k
  have hterm (j : ℕ) :
      (coeff n ((-1 : PowerSeries (Polynomial ℝ)) ^ (n - j) *
        NarayanaSeries.kernel ^ j)).coeff k =
        if k ≤ n then
          (-1 : ℝ) ^ (n - j) * (j.choose (n - k) : ℝ) * (j.choose k : ℝ) else 0 := by
    have hs : (-1 : PowerSeries (Polynomial ℝ)) ^ (n - j) =
        C (Polynomial.C ((-1 : ℝ) ^ (n - j))) := by
      simp only [map_pow, map_neg, map_one]
    rw [hs, coeff_C_mul, Polynomial.coeff_C_mul,
      NarayanaSeries.coeff_coeff_kernel_pow]
    split_ifs <;> ring
  simp only [map_sum, Polynomial.finsetSum_coeff, hterm]
  by_cases hk : k ≤ n
  · simp only [ite_eq_left hk, coeff_polynomial n k hk, coefficient]
  · simp only [ite_eq_right hk, Finset.sum_const_zero,
      coeff_polynomial_eq_zero n k (by lia)]

/-- The derivative of the Lagrange branch has the square-root denominator. -/
private theorem squareRoot_mul_derivative_series :
    squareRoot * derivative NarayanaSeries.series =
      (1 + NarayanaSeries.series) * (1 + C Polynomial.X * NarayanaSeries.series) := by
  have h := congrArg (derivative (R := Polynomial ℝ)) (NarayanaSeries.series_eq (A := ℝ))
  simp only [Derivation.leibniz, map_add, derivative_one, derivative_C, derivative_X,
    smul_eq_mul, zero_add] at h
  dsimp only [squareRoot]
  linear_combination h

/-- The auxiliary branch squares to the quadratic discriminant. -/
theorem squareRoot_sq : squareRoot ^ 2 = discriminant := by
  have h := NarayanaSeries.series_eq (A := ℝ)
  dsimp only [squareRoot, discriminant]
  linear_combination -(4 * C Polynomial.X * X) * h

/-- The Lagrange equation gives the cancellation needed for the reciprocal weight. -/
private theorem denominator_mul_kernel_subst :
    denominator * ((1 + NarayanaSeries.series) *
        (1 + C Polynomial.X * NarayanaSeries.series)) =
      (1 + C Polynomial.X * X * NarayanaSeries.series) *
        ((1 + NarayanaSeries.series) * (1 + C Polynomial.X * NarayanaSeries.series) + 1) := by
  have h := NarayanaSeries.series_eq (A := ℝ)
  apply mul_left_cancel₀ (X_ne_zero (R := Polynomial ℝ))
  dsimp only [denominator]
  linear_combination
    (2 + C Polynomial.X * X * NarayanaSeries.series -
      (2 - (1 + C Polynomial.X) * X + C Polynomial.X * X ^ 2)) * h

/-- The cleared square-root expression for the binomial generating function. -/
theorem two_mul_denominator_mul_squareRoot_mul_generatingFunction :
    2 * denominator * squareRoot * generatingFunction = squareRoot + numerator := by
  have hs : HasSubst (NarayanaSeries.series : PowerSeries (Polynomial ℝ)) :=
    HasSubst.of_constantCoeff_zero' NarayanaSeries.constantCoeff_series
  have hB := congrArg (substAlgHom (R := Polynomial ℝ) hs) kernel_mul_kernelReciprocal
  simp only [map_mul, map_add, map_one, coe_substAlgHom, NarayanaSeries.kernel,
    subst_X hs, subst_C, ← C_apply] at hB
  calc
    _ = 2 * (denominator * ((1 + NarayanaSeries.series) *
        (1 + C Polynomial.X * NarayanaSeries.series))) *
          subst NarayanaSeries.series kernelReciprocal + 2 * squareRoot := by
      dsimp only [generatingFunction]
      linear_combination
        2 * denominator * subst NarayanaSeries.series kernelReciprocal *
          squareRoot_mul_derivative_series +
        2 * squareRoot * denominator_mul_rescale_kernelReciprocal
    _ = 2 * (1 + C Polynomial.X * X * NarayanaSeries.series) + 2 * squareRoot := by
      rw [denominator_mul_kernel_subst, mul_assoc, mul_assoc, hB, mul_one]
    _ = squareRoot + numerator := by
      dsimp only [squareRoot, numerator]
      ring

/-- The quadratic generating-function equation of issue #2238 holds for the
literal binomial rows, without a model-identification assumption. -/
theorem generatingFunction_quadratic :
    denominator * discriminant * generatingFunction ^ 2 -
      discriminant * generatingFunction - 1 = 0 := by
  have hJ : numerator ^ 2 = discriminant + 4 * denominator := by
    dsimp only [numerator, discriminant, denominator]
    ring
  have h := two_mul_denominator_mul_squareRoot_mul_generatingFunction
  have hs := squareRoot_sq
  have hH : IsUnit denominator :=
    isUnit_iff_exists_inv.mpr ⟨_, denominator_mul_rescale_kernelReciprocal⟩
  have he : 4 * denominator *
      (denominator * discriminant * generatingFunction ^ 2 -
        discriminant * generatingFunction - 1) = 0 := by
    linear_combination
      (2 * denominator * squareRoot * generatingFunction - squareRoot + numerator) * h -
      (4 * denominator ^ 2 * generatingFunction ^ 2 -
        4 * denominator * generatingFunction + 1) * hs + hJ
  have hfour : IsUnit (4 : PowerSeries (Polynomial ℝ)) := by
    simpa only [RingHom.comp_apply, map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0)).map
        ((PowerSeries.C (R := Polynomial ℝ)).comp Polynomial.C)
  exact (hfour.mul hH).mul_right_eq_zero.mp he

end RealRooted.Applications.OEIS.A176331
