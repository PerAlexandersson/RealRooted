module

public import RealRooted.ThreeTermRecurrence.QuadraticNumeratorCriterion
import RealRooted.BasisTransform.AppellRigidity
import RealRooted.QuadraticRoot

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Arbitrary real lag in the quadratic-numerator criterion

The negative-lag obstruction in issue #2687 follows from the existing
Newton sum-of-squares inequality and the two leading lower coefficients.
Zero lag is treated by the exact factorization.
-/

public section

open Polynomial Filter

noncomputable section

namespace RealRooted.QuadraticNumerator

/-- The two leading lower coefficients, uniformly in the row index. -/
theorem top_coefficients (s u v : ℝ) (n : ℕ) :
    (polynomial s u v (n + 2)).coeff (n + 1) = u ∧
      (polynomial s u v (n + 2)).coeff n = v - (n + 1 : ℝ) * s := by
  induction n with
  | zero => simp [polynomial_two]
  | succ n ih =>
    rw [polynomial_add_three]
    have hhigh : (polynomial s u v (n + 1)).coeff (n + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by
        rw [(isMonicOfDegree s u v (n + 1)).natDegree_eq]; lia)
    have htop : (polynomial s u v (n + 1)).coeff (n + 1) = 1 := by
      simpa [(isMonicOfDegree s u v (n + 1)).natDegree_eq] using
        (isMonicOfDegree s u v (n + 1)).monic.coeff_natDegree
    constructor
    · simpa only [coeff_sub, coeff_C_mul, coeff_X_mul, hhigh, mul_zero, sub_zero] using ih.1
    · simp only [coeff_sub, coeff_C_mul, coeff_X_mul, htop, mul_one, ih.2]
      push_cast
      ring

/-- A split row satisfies the sharp Newton sum-of-squares necessary inequality. -/
theorem newton_nonneg {s u v : ℝ} (n : ℕ)
    (h : (polynomial s u v (n + 2)).Splits) :
    0 ≤ u ^ 2 - 2 * v + 2 * (n + 1 : ℝ) * s := by
  have he := coeff_sq_sub_two_mul_nonneg
    (isMonicOfDegree s u v (n + 2)).monic
    (isMonicOfDegree s u v (n + 2)).natDegree_eq (by lia) h
  rw [show n + 2 - 1 = n + 1 by lia, show n + 2 - 2 = n by lia,
    (top_coefficients s u v n).1, (top_coefficients s u v n).2] at he
  nlinarith

/-- Negative lag forces every sufficiently late row to fail to split. -/
theorem eventually_not_splits_of_neg {s : ℝ} (hs : s < 0) (u v : ℝ) :
    ∀ᶠ n in atTop, ¬ (polynomial s u v n).Splits := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u ^ 2 - 2 * v) / (-2 * s))
  have hbound : u ^ 2 - 2 * v < (N : ℝ) * (-2 * s) :=
    (div_lt_iff₀ (by linarith : 0 < -2 * s)).1 hN
  filter_upwards [eventually_ge_atTop (N + 2)] with n hn hsplit
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : 0 ≤ u ^ 2 - 2 * v + 2 * ((N + m : ℕ) + 1 : ℝ) * s := by
    apply newton_nonneg (N + m)
    convert hsplit using 1
    lia
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at he
  nlinarith

/-- Zero lag has exactly the quadratic discriminant criterion. -/
theorem forall_splits_zero_iff (u v : ℝ) :
    (∀ n, (polynomial 0 u v n).Splits) ↔ 4 * v ≤ u ^ 2 := by
  constructor
  · intro h
    have he := quadratic_disc_coeff_le_of_splits_natDegree_two
      (isMonicOfDegree 0 u v 2).natDegree_eq (h 2)
    simpa [polynomial_two] using he
  · intro hD n
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => exact Splits.of_natDegree_le_one (by simp)
      | succ n =>
        rw [polynomial_zero_lag]
        exact (Splits.X.pow n).mul (by
          have he := monicQuadraticPoly_splits_iff_discrim_nonneg (b := u) (c := v)
          apply he.2
          linarith)

/-- For arbitrary real lag, the all-row criterion also forces nonnegative lag. -/
theorem forall_splits_iff_nonneg {s u v : ℝ} :
    (∀ n, (polynomial s u v n).Splits) ↔
      0 ≤ s ∧ (v ≤ s ∨ 4 * v ≤ u ^ 2) := by
  constructor
  · intro h
    have hs : 0 ≤ s := by
      by_contra hn
      obtain ⟨n, he⟩ := (eventually_not_splits_of_neg (lt_of_not_ge hn) u v).exists
      exact he (h n)
    refine ⟨hs, ?_⟩
    rcases hs.eq_or_lt with rfl | hs
    · exact Or.inr ((forall_splits_zero_iff u v).1 h)
    · exact (forall_splits_iff hs).1 h
  · rintro ⟨hs, hregion⟩
    rcases hs.eq_or_lt with rfl | hs
    · apply (forall_splits_zero_iff u v).2
      rcases hregion with hv | hD
      · nlinarith [sq_nonneg u]
      · exact hD
    · exact (forall_splits_iff hs).2 hregion

/-- The arbitrary-lag weak consecutive-interlacing criterion. -/
theorem forall_strictInterl_iff_nonneg {s u v : ℝ} :
    (∀ n, StrictInterl (polynomial s u v n) (polynomial s u v (n + 1))) ↔
      0 ≤ s ∧ v ≤ s := by
  constructor
  · intro h
    exact ⟨((forall_splits_iff_nonneg).1 (fun n => (h n).1.2)).1,
      le_of_strictInterl (h 1)⟩
  · rintro ⟨hs, hv⟩ n
    exact strictInterl_of_nonneg hs hv u n

/-- The arbitrary-lag genuine strict-interlacing criterion forces positive lag. -/
theorem forall_simple_strict_interlacing_iff_pos {s u v : ℝ} :
    (∀ n, IsSimpleRealRooted (polynomial s u v n) ∧
      Interlaces (polynomial s u v n) (polynomial s u v (n + 1)) ∧
      ∀ r, ¬ ((polynomial s u v n).IsRoot r ∧
        (polynomial s u v (n + 1)).IsRoot r)) ↔ 0 < s ∧ v < s := by
  constructor
  · intro h
    have hs : 0 ≤ s := (forall_splits_iff_nonneg.1 (fun n => (h n).1.2.1)).1
    have hsne : s ≠ 0 := by
      intro heq
      subst s
      apply (h 3).2.2 0
      constructor
      · rw [Polynomial.IsRoot.def, polynomial_zero_lag]
        simp
      · rw [Polynomial.IsRoot.def, polynomial_zero_lag]
        simp
    have hspos := lt_of_le_of_ne hs (Ne.symm hsne)
    exact ⟨hspos, (forall_simple_strict_interlacing_iff hspos).1 h⟩
  · rintro ⟨hs, hv⟩
    exact (forall_simple_strict_interlacing_iff hs).2 hv

end RealRooted.QuadraticNumerator
