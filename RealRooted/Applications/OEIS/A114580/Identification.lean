/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Applications.OEIS.A114580.Model
public import RealRooted.PowerSeries.CubicLaurentLogarithm
public import RealRooted.Applications.OEIS.A114580.Laurent
public import RealRooted.Applications.OEIS.A114580.GeneratingFunction
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import Mathlib.Tactic

/-!
# Identification of the A114580 generating function

The same Laurent coefficient gives the binary-run coefficients and the
Catalan quadratic branch. This is the short proof in RealRooted issue #2231;
no coefficient telescope or diagonal substitution is needed.
-/

@[expose] public section

namespace RealRooted.A114580

open PowerSeries

/-- The coefficient of `u` in the Laurent denominator. -/
noncomputable def laurentLeading : PowerSeries (Polynomial ℝ) :=
  X * (1 - X + C Polynomial.X * X)

/-- Commuting the parameter and Laurent variables gives the normalized Laurent denominator. -/
theorem map_logarithmDenominator :
    map AddMonoidAlgebra.commRingEquiv.toRingHom logarithmDenominator =
      map LaurentPolynomial.C quadraticLinear - laurentMonomial laurentLeading 1 -
        laurentMonomial X (-1) := by
  have hT (j : ℤ) :
      AddMonoidAlgebra.commRingEquiv.toRingHom
        (Polynomial.C (LaurentPolynomial.T j : LaurentPolynomial ℝ)) =
          (LaurentPolynomial.T j : LaurentPolynomial (Polynomial ℝ)) := by
    change AddMonoidAlgebra.commRingEquiv
      (AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single j (1 : ℝ))) =
        AddMonoidAlgebra.single j 1
    rw [AddMonoidAlgebra.commRingEquiv_single_single]
    rfl
  have hX : AddMonoidAlgebra.commRingEquiv.toRingHom
      (Polynomial.X : Polynomial (LaurentPolynomial ℝ)) =
        LaurentPolynomial.C (Polynomial.X : Polynomial ℝ) := by
    change AddMonoidAlgebra.commRingEquiv
      (AddMonoidAlgebra.single 1 (AddMonoidAlgebra.single 0 (1 : ℝ))) =
        AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 1 1)
    exact AddMonoidAlgebra.commRingEquiv_single_single _ _ _
  have hmul : (C (LaurentPolynomial.T 1) : PowerSeries (LaurentPolynomial (Polynomial ℝ))) *
      C (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    norm_num
  simp only [logarithmDenominator, productSeries, upSeries, downSeries,
    quadraticLinear, laurentLeading, laurentMonomial, map_sub, map_mul, map_add,
    map_C, map_X, map_one, map_pow, hT, hX]
  linear_combination X ^ 2 * (1 - C (LaurentPolynomial.C Polynomial.X)) * hmul

/-- The Laurent logarithm satisfies the quadratic equation before removing its factor `t`. -/
theorem logarithmSeries_quadratic :
    laurentLeading * logarithmSeries ^ 2 - quadraticLinear * logarithmSeries + X = 0 := by
  have hD0 : constantCoeff logarithmDenominator = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logarithmDenominator, productSeries, upSeries, downSeries]
  have he : logarithmSeries = laurentCoeff (-1)
      (-logOf (map LaurentPolynomial.C quadraticLinear - laurentMonomial laurentLeading 1 -
        laurentMonomial X (-1))) := by
    rw [logarithmSeries, map_neg, map_logOf _ _ hD0, map_logarithmDenominator]
  rw [he]
  exact laurentCoeff_neg_logOf_quadratic _ _ _
    (by simp [quadraticLinear]) (by simp [laurentLeading]) (by simp)

/-- Both coefficient descriptions select the same normalized quadratic branch. -/
theorem logarithmSeries_eq_X_mul_generatingFunction :
    logarithmSeries = X * generatingFunction := by
  apply eq_of_quadratic_eq_zero quadraticLinear laurentLeading X
    logarithmSeries (X * generatingFunction)
    (by simp [quadraticLinear]) (by simp [laurentLeading]) logarithmSeries_quadratic
  calc
    _ = X * (quadraticLeading * generatingFunction ^ 2 -
        quadraticLinear * generatingFunction + 1) := by
      simp only [laurentLeading, quadraticLeading]
      ring
    _ = 0 := by rw [generatingFunction_quadratic, mul_zero]

/-- Every coefficient of the algebraic generating function is the existing binary-run model. -/
theorem coeff_generatingFunction (n : ℕ) : coeff n generatingFunction = pointingModel n := by
  have he := congrArg (coeff (n + 1)) logarithmSeries_eq_X_mul_generatingFunction
  rw [coeff_logarithmSeries_succ, coeff_succ_X_mul] at he
  exact he.symm

end RealRooted.A114580
