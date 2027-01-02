module

public import RealRooted.Applications.OEIS.A339000.Base
public import RealRooted.Chebyshev.CubicTransform
import RealRooted.Chebyshev.CubicFamily
import Mathlib.Tactic

/-!
# Integral representation of A339000

The numerator recurrence describes the formal square root with constant term one.
The rows, their algebraic recurrence interface and the substitution `point` are in
`RealRooted.Applications.OEIS.A339000.Base`. Here we identify the rows with the Chebyshev moment
model; no oscillation estimates enter this identification. Every result is the case
`c = 1` of the parameter family `RealRooted.CubicFamily`, transported along
`CubicFamily.polynomial_one_eq` and `CubicFamily.point_one_eq`.

The recurrence identification is adapted from `ProofsOeis/A339000.lean`,
commit 9686881, and the unpublished short-proof report for A339000.
See https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory

namespace RealRooted.A339000

/-- The reciprocal cosine integral determining the endpoint atom. -/
noncomputable def reciprocalIntegral : ℝ :=
  ∫ b in (0 : ℝ)..(Real.pi / 2), 1 / (1 + 4 * Real.cos b ^ 2)

/-- The endpoint atom in the probability representation of A339000. -/
noncomputable def atomMass : ℝ := 2 * reciprocalIntegral / Real.pi

private theorem atomMass_eq : atomMass = Real.sqrt (1 / 5) := by
  have h := CubicFamily.endpointWeight_eq one_pos
  rw [mul_one, show (1 : ℝ) + 4 = 5 by norm_num] at h
  exact h

/-- The uniform lower bound on the endpoint atom needed at `c = 1`. -/
theorem atomMass_ge : (17 : ℝ) / 45 ≤ atomMass := by
  rw [atomMass_eq]
  exact Real.le_sqrt_of_sq_le (by norm_num)

/-- The density in angle coordinates has precisely the complementary mass. -/
theorem integral_weight :
    (∫ b in (0 : ℝ)..(Real.pi / 2),
      8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2))) = 1 - atomMass := by
  rw [CubicFamily.integral_weight one_pos, atomMass_eq]
  norm_num

/-- The native quadratic recurrence is the Chebyshev moment integral, after the
increasing fractional change of variables from the short proof. -/
theorem integral_representation (n : ℕ) {w : ℝ} (hw : Real.cos w ≠ 0) :
    (polynomial n).eval (point w) / (1 - point w) ^ n =
      atomMass * (ChebyshevTransform.row n).eval (-4 * Real.sin w ^ 2) +
      ∫ b in (0 : ℝ)..(Real.pi / 2),
        8 / Real.pi * (Real.cos b ^ 2 / (1 + 4 * Real.cos b ^ 2)) *
          (ChebyshevTransform.row n).eval
            (-4 * ((2 / Real.sqrt 5 * Real.sin b) * Real.sin w) ^ 2) := by
  have h := CubicFamily.integral_representation one_pos n hw
  rw [CubicFamily.polynomial_one_eq, CubicFamily.point_one_eq,
    show (1 : ℝ) + 4 = 5 by norm_num, ← atomMass_eq] at h
  exact h

/-- The denominator recurrence preserves the row-index degree bound. -/
theorem polynomial_natDegree_le (n : ℕ) : (polynomial n).natDegree ≤ n := by
  rw [← CubicFamily.polynomial_one_eq]
  exact CubicFamily.polynomial_natDegree_le 1 n

end RealRooted.A339000
