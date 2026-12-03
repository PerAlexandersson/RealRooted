module

public import RealRooted.Applications.OEIS.A272471.Recurrence
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.Recurrence.Uniqueness
import Mathlib.Tactic

/-!
# The rational generating function for A272471

We identify the native four-seed recurrence with the coefficients of
`t(1-t) / ((1-t)(1-t-t³)-xt²(1+t))`, as in the unpublished manuscript
«A272471 — a short proof for every row» (refereed version, December 2026).
All identities are structural coefficient or recurrence identities.
-/

@[expose] public section

namespace RealRooted.Applications.OEIS.A272471

open PowerSeries

/-- The denominator of the tiling generating function at a real evaluation point. -/
noncomputable def denominator (x : ℝ) : PowerSeries ℝ :=
  (1 - X) * (1 - X - X ^ 3) - C x * X ^ 2 * (1 + X)

/-- The extended generating function, whose coefficient at `n+3` is the native row `n`. -/
noncomputable def generatingSeries (x : ℝ) : PowerSeries ℝ :=
  (X * (1 - X)) * (denominator x)⁻¹

/-- The extended series satisfies its defining denominator identity. -/
theorem denominator_mul_generatingSeries (x : ℝ) :
    denominator x * generatingSeries x = X * (1 - X) := by
  dsimp [generatingSeries]
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [denominator]), mul_one]

private theorem denominator_eq (x : ℝ) :
    denominator x = 1 - 2 * X + C (1 - x) * X ^ 2 - C (1 + x) * X ^ 3 + X ^ 4 := by
  dsimp [denominator]
  simp only [map_sub, map_add, map_one]
  ring

private theorem coeff_generatingSeries_zero (x : ℝ) : coeff 0 (generatingSeries x) = 0 := by
  simp [generatingSeries, coeff_zero_eq_constantCoeff_apply]

private theorem coeff_generatingSeries_one (x : ℝ) : coeff 1 (generatingSeries x) = 1 := by
  have h := congrArg (coeff 1) (denominator_mul_generatingSeries x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul,
    coeff_generatingSeries_zero] at h
  linarith

private theorem coeff_generatingSeries_two (x : ℝ) : coeff 2 (generatingSeries x) = 1 := by
  have h := congrArg (coeff 2) (denominator_mul_generatingSeries x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul, coeff_X,
    coeff_generatingSeries_zero, coeff_generatingSeries_one] at h
  linarith

private theorem coeff_generatingSeries_three (x : ℝ) :
    coeff 3 (generatingSeries x) = 1 + x := by
  have h := congrArg (coeff 3) (denominator_mul_generatingSeries x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul, coeff_X,
    coeff_generatingSeries_zero, coeff_generatingSeries_one, coeff_generatingSeries_two] at h
  linarith

private theorem coeff_generatingSeries_add_four (x : ℝ) (n : ℕ) :
    coeff (n + 4) (generatingSeries x) = 2 * coeff (n + 3) (generatingSeries x) +
      (x - 1) * coeff (n + 2) (generatingSeries x) +
      (1 + x) * coeff (n + 1) (generatingSeries x) - coeff n (generatingSeries x) := by
  have h := congrArg (coeff (n + 4)) (denominator_mul_generatingSeries x)
  rw [denominator_eq] at h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_C_mul, coeff_X] at h
  linarith

/-- The rational generating function has exactly the four seeds and recurrence
of the native A272471 rows, with the three-place offset in the report. -/
theorem eval_eq_coeff_generatingSeries (n : ℕ) (x : ℝ) :
    (a272471Polynomial n).eval x = coeff (n + 3) (generatingSeries x) := by
  have h3 := coeff_generatingSeries_three x
  have h4 := coeff_generatingSeries_add_four x 0
  have h5 := coeff_generatingSeries_add_four x 1
  have h6 := coeff_generatingSeries_add_four x 2
  norm_num only [Nat.reduceAdd] at h4 h5 h6
  simp only [coeff_generatingSeries_zero, coeff_generatingSeries_one,
    coeff_generatingSeries_two, coeff_generatingSeries_three] at h4 h5 h6
  refine sequence_eq_of_same_lag_four_recurrence
    (P := fun k ↦ (a272471Polynomial k).eval x)
    (Q := fun k ↦ coeff (k + 3) (generatingSeries x))
    (fun (_ : ℕ) (a b c d : ℝ) ↦ 2 * a + (x - 1) * b + (1 + x) * c - d)
    ?_ ?_ ?_ ?_ ?_ ?_ n
  · simpa [a272471Polynomial] using h3.symm
  · simp only [a272471Polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    linarith
  · simp only [a272471Polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
    nlinarith [h4, h5]
  · simp only [a272471Polynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
    nlinarith [h4, h5, h6]
  · intro k
    rw [a272471Polynomial]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  · intro k
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      coeff_generatingSeries_add_four x (k + 3)

end RealRooted.Applications.OEIS.A272471
