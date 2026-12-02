/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Geometric expansions in the outer Laurent variable

When `u` is an invertible coefficient, `(u - X)⁻¹` is expanded in nonnegative
powers of the outer variable `X`. This is the ordered expansion used in
Liu--Zhang, arXiv:2609.15201v3, Lemma 5.1, preceding Theorem 5.6.
We reuse Mathlib's geometric power series instead of constructing a new sum.
-/

public section

noncomputable section

namespace LaurentSeries

open HahnSeries

variable {K : Type*} [Field K]

/-- The inverse of `u - X`, with `u` a nonzero coefficient, is the geometric
power series in the outer Laurent variable. -/
theorem inv_C_sub_single_one (u : Kˣ) :
    (HahnSeries.C (u : K) - single (1 : ℤ) 1)⁻¹ =
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.invUnitsSub u) := by
  apply inv_eq_of_mul_eq_one_right
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (PowerSeries.invUnitsSub_mul_sub u)
  simpa only [map_mul, map_sub, map_one, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, mul_comm] using h

/-- The coefficient of `Xⁿ` in `(u - X)⁻¹` is `u⁻⁽ⁿ⁺¹⁾`. -/
theorem coeff_inv_C_sub_single_one (u : Kˣ) (n : ℕ) :
    ((HahnSeries.C (u : K) - single (1 : ℤ) 1)⁻¹).coeff n =
      1 /ₚ u ^ (n + 1) := by
  rw [inv_C_sub_single_one]
  exact (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) _ n).trans
    (PowerSeries.coeff_invUnitsSub u n)

/-- The same inverse has no negative powers of the outer variable. -/
theorem coeff_inv_C_sub_single_one_of_neg (u : Kˣ) {n : ℤ} (hn : n < 0) :
    ((HahnSeries.C (u : K) - single (1 : ℤ) 1)⁻¹).coeff n = 0 := by
  rw [inv_C_sub_single_one]
  change ((PowerSeries.invUnitsSub u : PowerSeries K) : LaurentSeries K).coeff n = 0
  simp only [PowerSeries.coeff_coe, hn, ite_true]

/-- The squared inverse has coefficients `(n + 1) / u^(n + 2)`, giving the
ordered inverse-Vandermonde factors in Liu--Zhang Lemma 5.1. -/
theorem coeff_inv_pow_two_C_sub_single_one (u : Kˣ) (n : ℕ) :
    (((HahnSeries.C (u : K) - single (1 : ℤ) 1) ^ 2)⁻¹).coeff n =
      (n + 1 : K) /ₚ u ^ (n + 2) := by
  rw [← inv_pow, inv_C_sub_single_one, ← map_pow]
  calc
    _ = PowerSeries.coeff n (PowerSeries.invUnitsSub u ^ 2) :=
      HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) _ n
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (PowerSeries.invUnitsSub u) *
          PowerSeries.coeff p.2 (PowerSeries.invUnitsSub u) := by
      rw [pow_two, PowerSeries.coeff_mul]
    _ = ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (1 : K) /ₚ u ^ (n + 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [PowerSeries.coeff_invUnitsSub, PowerSeries.coeff_invUnitsSub,
        divp_mul_divp, one_mul, ← pow_add]
      have hsum : p.1 + 1 + (p.2 + 1) = n + 2 := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        lia
      rw [hsum]
    _ = (n + 1 : K) /ₚ u ^ (n + 2) := by
      simp only [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
        divp, one_mul, Nat.cast_add, Nat.cast_one]

/-- The squared inverse likewise has no negative outer powers. -/
theorem coeff_inv_pow_two_C_sub_single_one_of_neg (u : Kˣ)
    {n : ℤ} (hn : n < 0) :
    (((HahnSeries.C (u : K) - single (1 : ℤ) 1) ^ 2)⁻¹).coeff n = 0 := by
  rw [← inv_pow, inv_C_sub_single_one, ← map_pow]
  change ((PowerSeries.invUnitsSub u ^ 2 : PowerSeries K) : LaurentSeries K).coeff n = 0
  simp only [PowerSeries.coeff_coe, hn, ite_true]

end LaurentSeries
