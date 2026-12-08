/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.PowerSeries.CubicLaurentLogarithm
import RealRooted.Mathlib.RingTheory.PowerSeries.LagrangeInversion
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# The Narayana Lagrange series

The zero-constant solution of `T = z (1+T) (1+xT)` has the adjacent-binomial
coefficients `choose(m,k) choose(m,k+1) / m`. We first prove the denominator-free
identity over a characteristic-zero domain. Diagonal specialization then
replaces `x` by `xz`, as used in the A093127 quadratic generating function.
-/

@[expose] public noncomputable section

namespace RealRooted.NarayanaSeries

open PowerSeries

variable {A : Type*} [CommRing A]

/-- The Narayana Lagrange kernel `(1+z)(1+xz)`. -/
def kernel : PowerSeries (Polynomial A) :=
  (1 + X) * (1 + C Polynomial.X * X)

/-- Expansion in the parameter of a power of the Narayana kernel. -/
private theorem kernel_pow (p : ℕ) :
    (kernel : PowerSeries (Polynomial A)) ^ p =
      ∑ j ∈ Finset.range (p + 1),
        C (Polynomial.X ^ j * (p.choose j : Polynomial A)) * X ^ j * (1 + X) ^ p := by
  rw [kernel, mul_pow]
  conv_lhs => rhs; rw [add_comm, add_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_pow, one_pow, mul_one, map_mul, map_pow, map_natCast]
  ring

/-- Both coefficients of the powered Narayana kernel are binomial coefficients. -/
theorem coeff_coeff_kernel_pow (p m k : ℕ) :
    (coeff m ((kernel : PowerSeries (Polynomial A)) ^ p)).coeff k =
      if k ≤ m then (p.choose k : A) * (p.choose (m - k) : A) else 0 := by
  classical
  have hbin (r : ℕ) : coeff r ((1 + X : PowerSeries (Polynomial A)) ^ p) =
      (p.choose r : Polynomial A) := by
    have he : (1 + X : PowerSeries (Polynomial A)) ^ p =
        (((1 + Polynomial.X : Polynomial (Polynomial A)) ^ p) :
          PowerSeries (Polynomial A)) := by simp
    rw [he, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  rw [kernel_pow, map_sum, Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) :
      (coeff m (C (Polynomial.X ^ j * (p.choose j : Polynomial A)) *
        X ^ j * (1 + X) ^ p)).coeff k =
      if k = j then
        if k ≤ m then (p.choose k : A) * (p.choose (m - k) : A) else 0
      else 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hj : j ≤ m
    · rw [ite_eq_left hj, hbin]
      have he : Polynomial.X ^ j * (p.choose j : Polynomial A) *
          (p.choose (m - j) : Polynomial A) =
          Polynomial.C ((p.choose j : A) * (p.choose (m - j) : A)) * Polynomial.X ^ j := by
        simp only [map_mul, map_natCast]
        ring
      rw [he, Polynomial.coeff_C_mul_X_pow]
      by_cases hkj : k = j
      · subst k
        simp only [ite_true, ite_eq_left hj]
      · simp only [ite_eq_right hkj]
    · rw [ite_eq_right hj, mul_zero, Polynomial.coeff_zero]
      by_cases hkj : k = j
      · subst k
        simp only [ite_true, ite_eq_right hj]
      · simp only [ite_eq_right hkj]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq]
  split_ifs with hk hkm
  · rfl
  · rfl
  · rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by lia : p < k), Nat.cast_zero, zero_mul]
  · rfl

/-- The normalized Narayana Lagrange branch. -/
def series : PowerSeries (Polynomial A) :=
  quadraticCatalan (1 - (1 + C Polynomial.X) * X) (C Polynomial.X * X) X

/-- The Narayana series satisfies its Lagrange equation. -/
theorem series_eq : (series : PowerSeries (Polynomial A)) =
    X * (1 + series) * (1 + C Polynomial.X * series) := by
  have h := quadraticCatalan_eq (1 - (1 + C Polynomial.X) * X)
    (C Polynomial.X * X) X (R := Polynomial A) (by simp) (by simp)
  change C Polynomial.X * X * series ^ 2 - (1 - (1 + C Polynomial.X) * X) * series + X = 0
    at h
  linear_combination -h

/-- The selected Lagrange branch has zero constant coefficient. -/
@[simp] theorem constantCoeff_series : constantCoeff (series : PowerSeries (Polynomial A)) = 0 :=
  constantCoeff_quadraticCatalan _ _ _ (by simp)

/-- Lagrange inversion for the Narayana series, without dividing by the index. -/
theorem succ_mul_coeff_series [IsDomain A] [CharZero A] (m : ℕ) :
    (m + 1 : Polynomial A) * coeff (m + 1) series =
      coeff m ((kernel : PowerSeries (Polynomial A)) ^ (m + 1)) := by
  have hT : HasSubst (series : PowerSeries (Polynomial A)) :=
    HasSubst.of_constantCoeff_zero' constantCoeff_series
  let σ := substAlgHom (R := Polynomial A) hT
  have hσX : σ X = series := substAlgHom_X hT
  have hσc : σ (C Polynomial.X) = C Polynomial.X := by
    rw [coe_substAlgHom]
    exact subst_C _
  have hσ : σ kernel = (1 + series) * (1 + C Polynomial.X * series) := by
    simp only [kernel, map_mul, map_add, map_one, hσX, hσc]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : PowerSeries (Polynomial A), ρ * kernel = 1 := by
    have hu : IsUnit (kernel : PowerSeries (Polynomial A)) := by
      rw [isUnit_iff_constantCoeff]
      simp only [kernel, map_mul, map_add, constantCoeff_one, constantCoeff_X,
        add_zero, mul_zero, one_mul]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hu
    exact ⟨↑u⁻¹, by rw [← hu]; simp⟩
  have hVX : (series : PowerSeries (Polynomial A)) = X * σ kernel := by
    rw [hσ]
    simpa only [mul_assoc] using (series_eq (A := A))
  have hsubst : subst (R := Polynomial A) (series : PowerSeries (Polynomial A)) (X * ρ) = X := by
    rw [← coe_substAlgHom hT, map_mul, hσX]
    calc
      series * σ ρ = X * (σ ρ * σ kernel) := by rw [hVX]; ring
      _ = X := by rw [← map_mul, hρ, map_one, mul_one]
  have h := succ_mul_coeff_succ_subst ρ kernel series X hρ constantCoeff_series hsubst m
  simpa only [subst_X hT, derivative_X, one_mul, Nat.cast_add, Nat.cast_one] using h

/-- The exact adjacent-binomial Lagrange coefficients, including zeros outside the support. -/
theorem succ_mul_coeff_coeff_series [IsDomain A] [CharZero A] (m k : ℕ) :
    (m + 1 : A) * (coeff (m + 1) (series : PowerSeries (Polynomial A))).coeff k =
      (if k ≤ m then ((m + 1).choose k : A) * ((m + 1).choose (k + 1) : A) else 0) := by
  have h := congrArg (fun p : Polynomial A ↦ p.coeff k) (succ_mul_coeff_series (A := A) m)
  rw [← Nat.cast_one, ← Nat.cast_add, Polynomial.coeff_natCast_mul,
    coeff_coeff_kernel_pow] at h
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk] at h ⊢
    rw [← Nat.choose_symm (by lia : m - k ≤ m + 1),
      show m + 1 - (m - k) = k + 1 by lia] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  · simpa only [ite_eq_right hk, Nat.cast_add, Nat.cast_one] using h

end RealRooted.NarayanaSeries
