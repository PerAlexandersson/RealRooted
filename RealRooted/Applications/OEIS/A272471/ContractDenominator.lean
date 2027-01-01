module

public import RealRooted.Applications.OEIS.A272471.ContractGeometry
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The A272471 generating-function denominator

The denominator `(1-t)(1-t-t³) - xt²(1+t)` of the A272471 generating function does not
depend on the numerator, so it is shared by the numerator family
`RealRooted.Applications.OEIS.A272471.Numerator` and its case `g = 1`, the native rows.
At an algebraic node its rescaling factors into an oscillatory quadratic and a contracting
cofactor, as in the unpublished manuscript «A272471 — a short proof for every row»
(refereed version, December 2026).
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A272471

open PowerSeries

/-- The denominator of the tiling generating function at a real evaluation point. -/
noncomputable def denominator (x : ℝ) : PowerSeries ℝ :=
  (1 - X) * (1 - X - X ^ 3) - C x * X ^ 2 * (1 + X)

private theorem rescale_C_eq (r a : ℝ) : rescale r (C a) = C a := by
  ext n
  by_cases hn : n = 0 <;> simp [coeff_rescale, coeff_C, hn]

/-- The branch equation factors the rescaled generating-function denominator
into its oscillatory quadratic and contracting cofactor. -/
theorem denominator_rescale_eq {r p x : ℝ} (hr : r ≠ 0)
    (hroot : coefficientPolynomial (r ^ 2) p = 0)
    (hx : x = (p - 1) ^ 2 - (r ^ 2 + 1 / r ^ 2)) :
    rescale (1 / r) (denominator x) =
      (1 - C (p / r) * X + X ^ 2) *
        (1 + C ((p - 2) / r) * X + C (1 / r ^ 4) * X ^ 2) := by
  have hA : C r * C (1 / r) = (1 : ℝ⟦X⟧) := by
    rw [← map_mul, mul_one_div_cancel hr, map_one]
  have e1 : C (p / r) = C p * C (1 / r) := by rw [← map_mul, mul_one_div]
  have e2 : C ((p - 2) / r) = (C p - 2) * C (1 / r) := by
    rw [← map_ofNat C 2, ← map_sub, ← map_mul, ← mul_one_div]
  have e3 : C (1 / r ^ 4) = C (1 / r) ^ 4 := by rw [← map_pow, one_div_pow]
  have hx' : C x = (C p - 1) ^ 2 - (C r ^ 2 + C (1 / r) ^ 2) := by
    rw [hx, ← one_div_pow]
    simp only [map_sub, map_add, map_pow, map_one]
  have hroot' := congrArg (C : ℝ →+* ℝ⟦X⟧) hroot
  simp only [coefficientPolynomial, map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero,
    map_one] at hroot'
  rw [e1, e2, e3]
  simp only [denominator, map_sub, map_mul, map_add, map_one, map_pow, rescale_X, rescale_C_eq,
    hx']
  generalize C (1 / r) = A at hA ⊢
  generalize C r = s at hA hroot' ⊢
  generalize C p = P at hroot' ⊢
  linear_combination (-(A ^ 5) * X ^ 3) * hroot' + X ^ 2 * (A * s + 1) * (A ^ 3 * P ^ 2 * X +
    A ^ 3 * P * X * s ^ 2 - 2 * A ^ 3 * P * X - 3 * A ^ 3 * X * s ^ 2 + 2 * A ^ 3 * X +
    A * P * X - 2 * A * X + 1) * hA

end RealRooted.Applications.OEIS.A272471
