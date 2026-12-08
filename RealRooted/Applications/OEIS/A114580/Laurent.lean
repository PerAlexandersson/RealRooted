/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import RealRooted.Applications.OEIS.A114580.Model
public import RealRooted.PowerSeries.CubicLaurentLogarithm
public import RealRooted.PowerSeries.CubicLogarithmCoefficients
public import RealRooted.PowerSeries.CubicGeometricCoefficients
import RealRooted.PowerSeries.CubicLaurentCoefficients
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

/-!
# The Laurent coefficient model for A114580

We use `s=t(1+u⁻¹)` and `v=tu` in `(1-s)(1-v)-xsv`.
The parameter and Laurent coefficients give the finite binomial sum in the
unpublished short proof of A114580, reviewed in RealRooted issue #2231.
-/

@[expose] public section

namespace RealRooted.A114580

open PowerSeries

/-- The up-step substitution `s=t(1+u⁻¹)`. -/
noncomputable def upSeries : PowerSeries (LaurentPolynomial ℝ) :=
  C (1 + LaurentPolynomial.T (-1)) * X

/-- The down-step substitution `v=tu`. -/
noncomputable def downSeries : PowerSeries (LaurentPolynomial ℝ) :=
  C (LaurentPolynomial.T 1) * X

/-- The normalized product `(1-s)(1-v)`. -/
noncomputable def productSeries : PowerSeries (LaurentPolynomial ℝ) :=
  (1 - upSeries) * (1 - downSeries)

/-- The quotient `sv/((1-s)(1-v))`. -/
noncomputable def quotientSeries : PowerSeries (LaurentPolynomial ℝ) :=
  positiveGeometric (LaurentPolynomial.T 1) *
    positiveGeometric (1 + LaurentPolynomial.T (-1))

/-- The quotient has the advertised normalized denominator. -/
theorem productSeries_mul_quotientSeries :
    productSeries * quotientSeries = upSeries * downSeries := by
  calc
    _ = (((1 : PowerSeries (LaurentPolynomial ℝ)) - C (1 + LaurentPolynomial.T (-1)) * X) *
        positiveGeometric (1 + LaurentPolynomial.T (-1))) *
      (((1 : PowerSeries (LaurentPolynomial ℝ)) - C (LaurentPolynomial.T 1) * X) *
        positiveGeometric (LaurentPolynomial.T 1)) := by
      simp only [productSeries, quotientSeries, upSeries, downSeries]
      ring
    _ = _ := by
      rw [one_sub_mul_positiveGeometric, one_sub_mul_positiveGeometric]
      rfl

/-- The bivariate quadratic denominator before commuting the parameter and Laurent variables. -/
noncomputable def logarithmDenominator : PowerSeries (Polynomial (LaurentPolynomial ℝ)) :=
  map Polynomial.C productSeries - C Polynomial.X * map Polynomial.C (upSeries * downSeries)

/-- The coefficient of Laurent degree `-1` of the negative logarithm, as a polynomial series. -/
noncomputable def logarithmSeries : PowerSeries (Polynomial ℝ) :=
  laurentCoeff (-1) (map AddMonoidAlgebra.commRingEquiv.toRingHom
    (-logOf logarithmDenominator))

/-- The positive parameter coefficients of the logarithm are powers of the quotient. -/
theorem polynomialCoeff_neg_logOf_logarithmDenominator {k : ℕ} (hk : k ≠ 0) :
    polynomialCoeff k (-logOf logarithmDenominator) =
      C (algebraMap ℚ (LaurentPolynomial ℝ) (1 / (k : ℚ))) * quotientSeries ^ k := by
  apply polynomialCoeff_neg_logOf_sub productSeries (upSeries * downSeries) quotientSeries
  · simp [productSeries, upSeries, downSeries]
  · simp [quotientSeries, constantCoeff_positiveGeometric]
  · exact productSeries_mul_quotientSeries
  · exact hk

/-- The Laurent coefficient of each power of the normalized quotient. -/
theorem coeff_quotientSeries_pow {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    (coeff n (quotientSeries ^ k)).coeff (-1) =
      ∑ m ∈ Finset.range (n + 1),
        if k ≤ m ∧ k ≤ n - m then
          ((m - 1).choose (k - 1) : ℝ) * ((n - m - 1).choose (k - 1) : ℝ) *
            ((n - m).choose (m + 1) : ℝ)
        else 0 := by
  rw [quotientSeries, mul_pow, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_positiveGeometric_pow _ hk, coeff_positiveGeometric_pow _ hk]
  by_cases hmk : k ≤ m
  · by_cases hrk : k ≤ n - m
    · rw [ite_eq_left hmk, ite_eq_left hrk, ite_eq_left ⟨hmk, hrk⟩]
      have he :
          ((m - 1).choose (k - 1) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 ^ m *
            (((n - m - 1).choose (k - 1) : LaurentPolynomial ℝ) *
              (1 + LaurentPolynomial.T (-1)) ^ (n - m)) =
          (((m - 1).choose (k - 1) * (n - m - 1).choose (k - 1) : ℕ) :
              LaurentPolynomial ℝ) *
            ((1 + LaurentPolynomial.T (-1)) ^ (n - m) * LaurentPolynomial.T m) := by
        rw [LaurentPolynomial.T_pow, mul_one, Nat.cast_mul]
        ring
      rw [he, AddMonoidAlgebra.coeff_natCast_mul,
        LaurentPolynomial.coeff_one_add_T_neg_pow_mul_T, Nat.cast_mul, mul_assoc]
    · simp [hmk, hrk]
  · simp [hmk]

/-- Positive parameter coefficients of the Laurent logarithm as a finite binomial sum. -/
theorem coeff_coeff_logarithmSeries {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    (coeff n logarithmSeries).coeff k =
      (1 / (k : ℝ)) * ∑ m ∈ Finset.range (n + 1),
        if k ≤ m ∧ k ≤ n - m then
          ((m - 1).choose (k - 1) : ℝ) * ((n - m - 1).choose (k - 1) : ℝ) *
            ((n - m).choose (m + 1) : ℝ)
        else 0 := by
  rw [logarithmSeries, coeff_laurentCoeff, coeff_map]
  change ((AddMonoidAlgebra.commRingEquiv (coeff n (-logOf logarithmDenominator))).coeff
    (-1)).coeff k = _
  rw [LaurentPolynomial.coeff_coeff_commRingEquiv]
  rw [← coeff_polynomialCoeff k (-logOf logarithmDenominator) n]
  rw [polynomialCoeff_neg_logOf_logarithmDenominator hk, coeff_C_mul,
    LaurentPolynomial.algebraMap_apply]
  change (LaurentPolynomial.C (algebraMap ℚ ℝ (1 / (k : ℚ))) *
    coeff n (quotientSeries ^ k)).coeff (-1) = _
  change (AddMonoidAlgebra.single 0 (algebraMap ℚ ℝ (1 / (k : ℚ))) *
    coeff n (quotientSeries ^ k)).coeff (-1) = _
  rw [AddMonoidAlgebra.coeff_single_zero_mul,
    map_div₀, map_one, map_natCast, coeff_quotientSeries_pow hk]

private theorem logarithmTerm_eq_pointingTerm (n m k : ℕ) (hk : k ≠ 0) :
    (1 / (k : ℝ)) *
      (if k ≤ m ∧ k ≤ n + 1 - m then
        ((m - 1).choose (k - 1) : ℝ) * ((n + 1 - m - 1).choose (k - 1) : ℝ) *
          ((n + 1 - m).choose (m + 1) : ℝ)
      else 0) = pointingTerm n m k := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  by_cases hm : m = 0
  · subst m
    simp [pointingTerm, hk, hkpos.not_ge]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [pointingTerm, ite_eq_right hm, ite_eq_right hk]
  by_cases hkm : k ≤ m
  · by_cases hmn : 2 * m ≤ n
    · have hkr : k ≤ n + 1 - m := by lia
      have hr : 0 < n + 1 - m := by lia
      rw [ite_eq_left ⟨hkm, hkr⟩]
      have h1 : ((n + 1 - m : ℕ) : ℝ) * ((n - m).choose (k - 1) : ℝ) =
          ((n + 1 - m).choose k : ℝ) * k := by
        have h := Nat.add_one_mul_choose_eq (n - m) (k - 1)
        rw [show n - m + 1 = n + 1 - m by lia,
          Nat.sub_add_cancel hkpos] at h
        exact_mod_cast h
      have h2 : ((n + 1 - m : ℕ) : ℝ) * ((n - m).choose m : ℝ) =
          ((n + 1 - m).choose (m + 1) : ℝ) * (m + 1) := by
        have h := Nat.add_one_mul_choose_eq (n - m) m
        rw [show n - m + 1 = n + 1 - m by lia] at h
        exact_mod_cast h
      rw [show n + 1 - m - 1 = n - m by lia]
      have hkreal : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hmreal : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hkreal, hmreal]
      apply (mul_left_cancel₀ (by exact_mod_cast hr.ne' : ((n + 1 - m : ℕ) : ℝ) ≠ 0))
      linear_combination
        ((m - 1).choose (k - 1) : ℝ) *
          ((n + 1 - m).choose (m + 1) : ℝ) * ((m : ℝ) + 1) * h1 -
        ((m - 1).choose (k - 1) : ℝ) * ((n + 1 - m).choose k : ℝ) * k * h2
    · have hsmall : n - m < m := by lia
      have hrsmall : n + 1 - m < m + 1 := by lia
      rw [Nat.choose_eq_zero_of_lt hsmall, Nat.cast_zero, zero_mul, zero_mul, zero_div]
      split_ifs
      · rw [Nat.choose_eq_zero_of_lt hrsmall, Nat.cast_zero, mul_zero, mul_zero]
      · rw [mul_zero]
  · have hsmall : m - 1 < k - 1 := by lia
    simp [Nat.choose_eq_zero_of_lt hsmall, hkm]

/-- The positive coefficients of every row are the binary-run model coefficients. -/
theorem coeff_coeff_logarithmSeries_succ {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    (coeff (n + 1) logarithmSeries).coeff k = (pointingModel n).coeff k := by
  rw [coeff_coeff_logarithmSeries hk, Finset.mul_sum,
    coeff_pointingModel_eq_pointingCoefficient, pointingCoefficient]
  simp_rw [logarithmTerm_eq_pointingTerm n _ k hk]
  rw [Finset.sum_range_succ]
  have he : pointingTerm n (n + 1) k = 0 := by
    simp [pointingTerm, hk]
  rw [he, add_zero]

/-- The constant parameter coefficient of the logarithm is one in every positive time degree. -/
theorem coeff_zero_coeff_logarithmSeries (n : ℕ) :
    (coeff (n + 1) logarithmSeries).coeff 0 = 1 := by
  let φ := Polynomial.evalRingHom (0 : LaurentPolynomial ℝ)
  have hD0 : constantCoeff logarithmDenominator = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logarithmDenominator, productSeries, upSeries, downSeries]
  have hX : φ Polynomial.X = 0 := by simp [φ]
  have hQ (p : PowerSeries (LaurentPolynomial ℝ)) : map φ (map Polynomial.C p) = p := by
    apply PowerSeries.ext
    intro j
    simp [coeff_map, φ]
  have hmap : map φ logarithmDenominator = productSeries := by
    rw [logarithmDenominator, map_sub, map_mul, map_C, hX, map_zero,
      zero_mul, sub_zero, hQ]
  have he : map φ (-logOf logarithmDenominator) = -logOf productSeries := by
    rw [map_neg, map_logOf φ logarithmDenominator hD0, hmap]
  rw [logarithmSeries, coeff_laurentCoeff, coeff_map]
  change ((AddMonoidAlgebra.commRingEquiv
    (coeff (n + 1) (-logOf logarithmDenominator))).coeff (-1)).coeff 0 = _
  rw [LaurentPolynomial.coeff_coeff_commRingEquiv, Polynomial.coeff_zero_eq_eval_zero]
  change (φ (coeff (n + 1) (-logOf logarithmDenominator))).coeff (-1) = _
  rw [← coeff_map, he]
  let : HasUniqueDiv (LaurentPolynomial ℝ) := HasUniqueDiv.of_module_rat _
  rw [productSeries, logOf_mul _ _ (by simp [upSeries]) (by simp [downSeries]),
    neg_add, map_add]
  rw [upSeries, downSeries, coeff_neg_logOf_one_sub_mul_X _ (by lia),
    coeff_neg_logOf_one_sub_mul_X _ (by lia)]
  rw [LaurentPolynomial.algebraMap_apply, map_div₀, map_one, map_natCast,
    ← LaurentPolynomial.single_eq_C]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_single_zero_mul]
  have hu : ((1 + LaurentPolynomial.T (-1)) ^ (n + 1) : LaurentPolynomial ℝ).coeff (-1) =
      (n + 1 : ℝ) := by
    simpa using (LaurentPolynomial.coeff_one_add_T_neg_pow_mul_T
      (R := ℝ) (n + 1) 0)
  rw [hu, LaurentPolynomial.T_pow]
  simp only [mul_one, LaurentPolynomial.T_apply, ite_eq_right (by lia :
    ((n + 1 : ℕ) : ℤ) ≠ -1), mul_zero, add_zero]
  field_simp; push_cast; ring

/-- The Laurent logarithm has zero constant coefficient in the time variable. -/
theorem constantCoeff_logarithmSeries : constantCoeff logarithmSeries = 0 := by
  have hD0 : constantCoeff logarithmDenominator = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logarithmDenominator, productSeries, upSeries, downSeries]
  have h0 : coeff 0 (-logOf logarithmDenominator) = 0 := by
    rw [map_neg, coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf hD0, neg_zero]
  rw [← coeff_zero_eq_constantCoeff_apply, logarithmSeries, coeff_laurentCoeff,
    coeff_map, h0, map_zero]
  rfl

/-- Every positive time coefficient of the Laurent logarithm is the binary-run model row. -/
theorem coeff_logarithmSeries_succ (n : ℕ) :
    coeff (n + 1) logarithmSeries = pointingModel n := by
  ext k
  by_cases hk : k = 0
  · subst k
    rw [coeff_zero_coeff_logarithmSeries, coeff_zero_pointingModel]
  · exact coeff_coeff_logarithmSeries_succ hk n

end RealRooted.A114580
