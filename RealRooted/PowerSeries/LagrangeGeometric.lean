/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.Mathlib.RingTheory.PowerSeries.LagrangeInversion
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# Lagrange inversion for geometric sections

The generating function of the diagonal coefficients of alternating geometric
sections is a Lagrange derivative plus a reflected reciprocal. This is the
sequence-independent coefficient step in RealRooted issue #2238.
-/

public noncomputable section

namespace PowerSeries

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]

omit [IsDomain A] in
/-- A rational-algebra power series has a formal primitive. -/
private theorem exists_derivative_eq (B : PowerSeries A) :
    ∃ K : PowerSeries A, derivative K = B := by
  refine ⟨mk (fun n ↦ (1 / (n : ℚ)) • coeff (n - 1) B), ?_⟩
  ext n
  rw [coeff_derivative, coeff_mk, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one]
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  rw [Algebra.smul_def]
  have he : (n : A) + 1 = algebraMap ℚ A (n + 1 : ℚ) := by simp
  rw [he]
  calc
    (algebraMap ℚ A (1 / (n + 1 : ℚ)) * coeff n B) *
        algebraMap ℚ A (n + 1 : ℚ) =
        algebraMap ℚ A ((1 / (n + 1 : ℚ)) * (n + 1 : ℚ)) * coeff n B := by
      rw [map_mul]
      ring
    _ = coeff n B := by rw [one_div_mul_cancel hn, map_one, one_mul]

/-- Lagrange inversion after differentiating a composite, with an arbitrary weight. -/
theorem coeff_derivative_mul_subst_of_lagrange (φ T B : PowerSeries A)
    (hφ : IsUnit φ) (hT0 : constantCoeff T = 0)
    (hT : T = X * subst T φ) (n : ℕ) :
    coeff n (derivative T * subst T B) = coeff n (B * φ ^ (n + 1)) := by
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero' hT0
  obtain ⟨u, hu⟩ := hφ
  let ρ : PowerSeries A := ↑u⁻¹
  have hρ : ρ * φ = 1 := by rw [← hu]; simp [ρ]
  have hi : subst T (X * ρ) = X := by
    rw [subst_mul hs, subst_X hs]
    calc
      T * subst T ρ = X * (subst T φ * subst T ρ) := by
        conv_lhs => lhs; rw [hT]
        ring
      _ = X * subst T (ρ * φ) := by
        rw [subst_mul hs]
        ring
      _ = X := by rw [hρ, ← coe_substAlgHom hs, map_one, mul_one]
  obtain ⟨K, hK⟩ := exists_derivative_eq B
  have h := succ_mul_coeff_succ_subst ρ φ T K hρ hT0 hi n
  have hcomp : derivative T * subst T B = derivative (subst T K) := by
    rw [derivative_subst hs, hK, mul_comm]
  rw [hcomp, coeff_derivative]
  simpa only [hK, Nat.cast_add, Nat.cast_one, mul_comm] using h

omit [IsDomain A] [Algebra ℚ A] in
/-- Multiplication by the geometric denominator telescopes the alternating section. -/
private theorem mul_alternating_geometric (a : PowerSeries A) (n : ℕ) :
    (a + 1) * (∑ j ∈ Finset.range (n + 1), (-1 : PowerSeries A) ^ (n - j) * a ^ j) =
      a ^ (n + 1) + (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ∑ j ∈ Finset.range (n + 1), (-1 : PowerSeries A) ^ (n + 1 - j) * a ^ j =
        -(∑ j ∈ Finset.range (n + 1), (-1 : PowerSeries A) ^ (n - j) * a ^ j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show n + 1 - j = (n - j) + 1 by have := Finset.mem_range.mp hj; lia,
        pow_succ]
      ring
    rw [Finset.sum_range_succ, he, Nat.sub_self, pow_zero, one_mul, mul_add,
      mul_neg, ih, pow_succ a (n + 1), pow_succ (-1 : PowerSeries A) n]
    ring

/-- Alternating geometric diagonals are a weighted Lagrange derivative plus a
reflected reciprocal. The inverse identities are algebraic, not convergence assumptions. -/
theorem coeff_lagrange_geometric (φ T B : PowerSeries A)
    (hφ : IsUnit φ) (hT0 : constantCoeff T = 0)
    (hT : T = X * subst T φ) (hB : (φ + 1) * B = 1) (n : ℕ) :
    coeff n (derivative T * subst T B + rescale (-1) B) =
      coeff n (∑ j ∈ Finset.range (n + 1), (-1 : PowerSeries A) ^ (n - j) * φ ^ j) := by
  rw [map_add, coeff_derivative_mul_subst_of_lagrange φ T B hφ hT0 hT,
    coeff_rescale]
  have he : B * φ ^ (n + 1) + C ((-1 : A) ^ n) * B =
      ∑ j ∈ Finset.range (n + 1), (-1 : PowerSeries A) ^ (n - j) * φ ^ j := by
    have h := congrArg (B * ·) (mul_alternating_geometric φ n)
    rw [← mul_assoc, mul_comm B (φ + 1), hB, one_mul] at h
    simpa only [map_pow, map_neg, map_one, mul_add, mul_comm] using h.symm
  simpa only [map_add, coeff_C_mul] using congrArg (coeff n) he

end PowerSeries
