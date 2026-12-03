/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.CubicLaurentLogarithm
import Mathlib.Tactic

/-!
# The Laurent logarithm specialization for A273717

The specialization `c=1-2t-xt²`, `a=xt²`, `b=t` gives the Catalan generating
function behind the first telescope in RealRooted issue #2235. We prove the
Laurent identity and quadratic over every commutative rational algebra. The
factorial coefficient identification from that issue is separate.
-/

@[expose] public section

namespace RealRooted.A273717

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The normalized denominator `1-2t-xt²`. -/
noncomputable def quadraticLinear (x : R) : PowerSeries R :=
  1 - 2 * X - C x * X ^ 2

/-- The quadratic coefficient `xt³`. -/
noncomputable def quadraticLeading (x : R) : PowerSeries R := C x * X ^ 3

/-- The Catalan generating function of the coefficient model in issue #2235. -/
noncomputable def generatingFunction (x : R) : PowerSeries R :=
  quadraticCatalan (quadraticLinear x) (quadraticLeading x) 1

/-- The A273717 Catalan model satisfies its quadratic equation. -/
theorem generatingFunction_quadratic (x : R) :
    quadraticLeading x * generatingFunction x ^ 2 -
      quadraticLinear x * generatingFunction x + 1 = 0 :=
  quadraticCatalan_eq _ _ _ (by simp [quadraticLinear]) (by simp [quadraticLeading])

variable [Algebra ℚ R]

/-- The Laurent identity specializing the general theorem to the first A273717 telescope. -/
theorem laurentCoeff_neg_logOf_eq (x : R) :
    laurentCoeff (-1) (-logOf (map LaurentPolynomial.C (quadraticLinear x) -
      laurentMonomial (C x * X ^ 2) 1 - laurentMonomial X (-1))) =
        X * generatingFunction x := by
  apply laurentCoeff_neg_logOf_eq_of_quadratic
    (quadraticLinear x) (C x * X ^ 2) X (X * generatingFunction x)
    (by simp [quadraticLinear]) (by simp) (by simp)
  calc
    _ = X * (quadraticLeading x * generatingFunction x ^ 2 -
        quadraticLinear x * generatingFunction x + 1) := by
      simp only [quadraticLeading]
      ring
    _ = 0 := by rw [generatingFunction_quadratic, mul_zero]

end RealRooted.A273717
