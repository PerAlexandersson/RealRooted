module

public import Mathlib
public import RealRooted.PosCombo
import RealRooted.QuadraticRoot
public import RealRooted.ObreschkoffContinuity

/-!
# Degree-two same-degree obstruction

This module isolates the algebraic obstruction behind the degree-two base case
of the same-degree root-count route for the Chudnovsky--Seymour common
interleaver machinery (issue #41).  It is not part of the direct #42 route
unless that route later names this exact low-degree base case as a gap.

If two monic quadratics have separated roots `c <= d < a <= b`, then some
strictly positive combination
`(X - a)(X - b) + t * (X - c)(X - d)` has negative discriminant.  Thus a
positive-combination real-rooted pair of quadratics cannot have this separated
root configuration, which is the only way the degree-two same-degree threshold
root counts can differ by two.
-/

public section

open Polynomial

namespace RealRooted

/-- Discriminant identity for the linear pencil of two monic quadratics given
by their roots. -/
theorem discrim_pencil_quadratics (a b c d t : ℝ) :
    discrim (1 + t) (-((a + b) + t * (c + d))) (a * b + t * (c * d)) =
      (a - b) ^ 2 +
        (2 * (a + b) * (c + d) - 4 * a * b - 4 * c * d) * t +
          (c - d) ^ 2 * t ^ 2 := by
  rw [discrim]
  ring

/-- Under separation `c <= d < a <= b`, the key linear coefficient of the
discriminant pencil is negative. -/
theorem neg_pencil_linear_coeff_pos_of_separated
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsep : d < a) :
    0 < (b - c) * (a - d) + (b - d) * (a - c) := by
  have h1 : 0 < a - d := by linarith
  have h2 : 0 < a - c := by linarith
  have h3 : 0 ≤ b - c := by linarith
  have h4 : 0 ≤ b - d := by linarith
  nlinarith [mul_nonneg h3 h1.le, mul_nonneg h4 h2.le, mul_pos h1 h2]

/-- Analytic crux of the degree-two same-degree obstruction.

If two real quadratics have separated roots `c <= d < a <= b`, then some
strictly positive combination
`(X - a)(X - b) + t * (X - c)(X - d)` has negative discriminant. -/
theorem discrim_neg_of_quadratic_roots_separated
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsep : d < a) :
    ∃ t : ℝ, 0 < t ∧
      discrim (1 + t) (-((a + b) + t * (c + d))) (a * b + t * (c * d)) < 0 := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = (b - c) * (a - d) + (b - d) * (a - c) := ⟨_, rfl⟩
  have hS : 0 < S := hSdef ▸ neg_pencil_linear_coeff_pos_of_separated hab hcd hsep
  have hq (t : ℝ) : discrim (1 + t) (-((a + b) + t * (c + d))) (a * b + t * (c * d)) =
      (a - b) ^ 2 - 2 * S * t + (c - d) ^ 2 * t ^ 2 := by
    rw [discrim_pencil_quadratics, hSdef]
    ring
  by_cases hcd0 : c = d
  · refine ⟨((a - b) ^ 2 + 1) / S, by positivity, ?_⟩
    have h : S * (((a - b) ^ 2 + 1) / S) = (a - b) ^ 2 + 1 := by field_simp
    rw [hq, hcd0, sub_self]
    linarith [sq_nonneg (a - b)]
  · have hu : 0 < (c - d) ^ 2 := by
      have : c - d ≠ 0 := sub_ne_zero.mpr hcd0
      positivity
    have hSsq : (a - b) ^ 2 * (c - d) ^ 2 < S ^ 2 := by
      have := pow_lt_pow_left₀ (show (b - a) * (d - c) < S by
        rw [hSdef]; linarith [mul_pos (sub_pos.2 hsep) (show 0 < b - c by linarith)])
        (mul_nonneg (by linarith) (by linarith)) two_ne_zero
      linarith
    refine ⟨S / (c - d) ^ 2, by positivity, ?_⟩
    have h : (c - d) ^ 2 * (S / (c - d) ^ 2) = S := by field_simp
    have h2 : (c - d) ^ 2 * (S / (c - d) ^ 2) ^ 2 = S * (S / (c - d) ^ 2) := by
      rw [sq (S / (c - d) ^ 2), ← mul_assoc, h]
    have h3 : (a - b) ^ 2 < S * (S / (c - d) ^ 2) := by
      rw [← mul_div_assoc, lt_div_iff₀ hu]
      linarith
    rw [hq]
    linarith

/-- Polynomial form of the degree-two same-degree obstruction.

If the roots of two real quadratics are separated, then some strictly positive
combination fails to split over `ℝ`. -/
theorem exists_pos_combo_not_splits_of_quadratic_roots_separated
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsep : d < a) :
    ∃ t : ℝ, 0 < t ∧
      ¬ (((X - C a) * (X - C b) + C t * ((X - C c) * (X - C d))) :
          ℝ[X]).Splits := by
  obtain ⟨t, ht, hdisc⟩ := discrim_neg_of_quadratic_roots_separated hab hcd hsep
  refine ⟨t, ht, ?_⟩
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hpexp :
      ((X - C a) * (X - C b) + C t * ((X - C c) * (X - C d)) : ℝ[X]) =
        C (1 + t) * X ^ 2 + C (-((a + b) + t * (c + d))) * X +
          C (a * b + t * (c * d)) := by grind
  rw [hpexp]
  exact quadraticPoly_not_splits_of_discrim_neg h1t.ne' hdisc

/-- Separated monic quadratic root pairs cannot satisfy the
`PosComboRealRooted` hypothesis. -/
theorem not_posComboRealRooted_quadratic_roots_separated
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hsep : d < a) :
    ¬ PosComboRealRooted ((X - C a) * (X - C b)) ((X - C c) * (X - C d)) := by
  intro hfg
  obtain ⟨t, ht, hnot⟩ :=
    exists_pos_combo_not_splits_of_quadratic_roots_separated hab hcd hsep
  exact hnot (hfg.isRealRooted_add_right ht).2

/-- Positive scalar multiples of separated monic quadratic root pairs cannot
satisfy the `PosComboRealRooted` hypothesis. -/
theorem not_posComboRealRooted_pos_scaled_quadratic_roots_separated
    {A B a b c d : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hab : a ≤ b) (hcd : c ≤ d) (hsep : d < a) :
    ¬ PosComboRealRooted
      (C A * ((X - C a) * (X - C b)))
      (C B * ((X - C c) * (X - C d))) := by
  intro hscaled
  rw [PosComboRealRooted.C_mul_C_mul_iff hA hB] at hscaled
  exact not_posComboRealRooted_quadratic_roots_separated hab hcd hsep hscaled

/-- Gap form of the separated-root obstruction. -/
theorem not_posComboRealRooted_pos_scaled_quadratic_roots_gap
    {A B a b c d z1 z2 : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hz : z1 < z2) (hdz1 : d ≤ z1) (hz2a : z2 ≤ a) :
    ¬ PosComboRealRooted
      (C A * ((X - C a) * (X - C b)))
      (C B * ((X - C c) * (X - C d))) :=
  not_posComboRealRooted_pos_scaled_quadratic_roots_separated hA hB hab hcd
    (lt_of_le_of_lt hdz1 (lt_of_lt_of_le hz hz2a))

/-- Monic gap form of the separated-root obstruction. -/
theorem not_posComboRealRooted_quadratic_roots_gap
    {a b c d z1 z2 : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hz : z1 < z2) (hdz1 : d ≤ z1) (hz2a : z2 ≤ a) :
    ¬ PosComboRealRooted ((X - C a) * (X - C b)) ((X - C c) * (X - C d)) :=
  not_posComboRealRooted_quadratic_roots_separated hab hcd
    (lt_of_le_of_lt hdz1 (lt_of_lt_of_le hz hz2a))

end RealRooted
