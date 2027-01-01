module

public import RealRooted.Applications.OEIS.A272471.ContractDenominator
public import RealRooted.Applications.OEIS.A272471.Recurrence
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.Applications.OEIS.A272471.NumeratorFamily
import Mathlib.Tactic

/-!
# The rational generating function for A272471

We identify the native four-seed recurrence with the coefficients of
`t(1-t) / ((1-t)(1-t-t³)-xt²(1+t))`, as in the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
The coefficient identity is the case `g = 1` of the numerator family
`RealRooted.Applications.OEIS.A272471.Numerator`.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A272471

open PowerSeries

/-- The extended generating function, whose coefficient at `n+3` is the native row `n`. -/
noncomputable def generatingSeries (x : ℝ) : PowerSeries ℝ :=
  (X * (1 - X)) * (denominator x)⁻¹

/-- The extended series satisfies its defining denominator identity. -/
theorem denominator_mul_generatingSeries (x : ℝ) :
    denominator x * generatingSeries x = X * (1 - X) := by
  dsimp [generatingSeries]
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [denominator]), mul_one]

/-- The rational generating function has exactly the four seeds and recurrence
of the native A272471 rows, with the three-place offset in the report. -/
theorem eval_eq_coeff_generatingSeries (n : ℕ) (x : ℝ) :
    (a272471Polynomial n).eval x = coeff (n + 3) (generatingSeries x) := by
  rw [← Numerator.polynomial_one, Numerator.eval_eq_coeff_generatingSeries,
    Numerator.generatingSeries, generatingSeries, map_one, one_mul]

end RealRooted.Applications.OEIS.A272471
