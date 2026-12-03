module

public import RealRooted.Basic.ProperPosition
public import RealRooted.Basic.Coefficients
import RealRooted.Linear
import RealRooted.WagnerX.AffineFactors
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The two-root pinching decomposition

This module proves the algebraic decomposition and common interlacer from
Section 4 of Leake--Ryder, *On the Further Structure of the Finite Free
Convolutions*, arXiv:1811.06382v1. Here `a` is the smaller selected root,
`b` is the largest root, and `h` contains the remaining root factors.
The strict midpoint condition gives a positive leading factor in the
remainder and locates its additional root at or above `b`.
-/

public section

open Polynomial

namespace RealRooted.LeakeRyder

/-- The difference between the original and pinched polynomials loses its
quadratic term, leaving the affine factor displayed in Section 4. -/
theorem pinching_difference (h : ℝ[X]) (a b μ : ℝ) :
    (X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h =
      (C (2 * μ - (a + b)) * X - C (μ ^ 2 - a * b)) * h := by
  simp only [map_sub, map_mul, map_pow, map_add, map_ofNat]
  ring

/-- Above the midpoint the pinching remainder has an explicit linear factor. -/
theorem pinching_difference_eq (h : ℝ[X]) {a b μ : ℝ} (hμ : a + b < 2 * μ) :
    (X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h =
      C (2 * μ - (a + b)) *
        (X - C ((μ ^ 2 - a * b) / (2 * μ - (a + b)))) * h := by
  have hd : 2 * μ - (a + b) ≠ 0 := by linarith
  have hratio : (2 * μ - (a + b)) *
      ((μ ^ 2 - a * b) / (2 * μ - (a + b))) = μ ^ 2 - a * b :=
    mul_div_cancel₀ _ hd
  have hC := congrArg (fun x : ℝ => (C x : ℝ[X])) hratio
  rw [map_mul] at hC
  rw [pinching_difference, mul_sub, hC]

/-- The extra root of the pinching remainder is at least the larger selected
root. This is the square inequality in the discussion preceding Lemma 4.2. -/
theorem le_pinching_remainder_root {a b μ : ℝ} (hμ : a + b < 2 * μ) :
    b ≤ (μ ^ 2 - a * b) / (2 * μ - (a + b)) := by
  apply (le_div_iff₀ (by linarith : 0 < 2 * μ - (a + b))).mpr
  nlinarith [sq_nonneg (μ - b)]

/-- Above the midpoint the remainder is nonzero and split, and has exactly
one more degree than the common factor. -/
theorem pinching_difference_ne_zero_splits_natDegree
    {h : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits) {a b μ : ℝ}
    (hμ : a + b < 2 * μ) :
    (X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h ≠ 0 ∧
      ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h).Splits ∧
      ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h).natDegree =
        h.natDegree + 1 := by
  rw [pinching_difference_eq h hμ]
  have hd : 2 * μ - (a + b) ≠ 0 := by linarith
  have hlin := X_sub_C_ne_zero ((μ ^ 2 - a * b) / (2 * μ - (a + b)))
  refine ⟨mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hd) hlin) hh,
    ((Splits.C _).mul (Splits.X_sub_C _)).mul hhs, ?_⟩
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr hd) hlin) hh,
    natDegree_C_mul hd, natDegree_X_sub_C]
  lia

/-- The remainder has positive leading coefficient when the common factor
does, provided the pinching parameter is strictly above the midpoint. -/
theorem hasPosLeadingCoeff_pinching_difference
    {h : ℝ[X]} (hh : HasPosLeadingCoeff h) {a b μ : ℝ}
    (hμ : a + b < 2 * μ) :
    HasPosLeadingCoeff ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) := by
  rw [pinching_difference_eq h hμ]
  change 0 < _
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C]
  have hd : 0 < 2 * μ - (a + b) := by linarith
  exact mul_pos (mul_pos hd zero_lt_one) hh

/-- At the midpoint the remainder drops one further degree and is a negative
scalar multiple of the common factor, as required in the degree-loss step. -/
theorem pinching_difference_midpoint (h : ℝ[X]) (a b : ℝ) :
    (X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h =
      C (-((b - a) ^ 2 / 4)) * h := by
  have hzero : 2 * ((a + b) / 2) - (a + b) = 0 := by ring
  have hsquare : ((a + b) / 2) ^ 2 - a * b = (b - a) ^ 2 / 4 := by ring
  rw [pinching_difference, hzero, hsquare, C_0, zero_mul, zero_sub, ← map_neg]

/-- For distinct selected roots, the midpoint remainder is nonzero, has the
common factor's degree, and has negative leading coefficient. -/
theorem pinching_difference_midpoint_natDegree
    {h : ℝ[X]} (hh : HasPosLeadingCoeff h) {a b : ℝ} (hab : a < b) :
    (X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h ≠ 0 ∧
      ((X - C a) * (X - C b) * h - (X - C ((a + b) / 2)) ^ 2 * h).natDegree =
        h.natDegree ∧
      ((X - C a) * (X - C b) * h -
        (X - C ((a + b) / 2)) ^ 2 * h).leadingCoeff < 0 := by
  rw [pinching_difference_midpoint]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < (b - a) ^ 2 / 4 := by positivity
  have hc : -((b - a) ^ 2 / 4) < 0 := by linarith
  refine ⟨mul_ne_zero (C_ne_zero.mpr hc.ne) hh.ne_zero, natDegree_C_mul hc.ne, ?_⟩
  rw [leadingCoeff_mul, leadingCoeff_C]
  exact mul_neg_of_neg_of_pos hc hh

/-- A root between two selected roots interlaces their quadratic factor. -/
private theorem interlaces_linear_quadratic {a b μ : ℝ} (ha : a ≤ μ) (hb : μ ≤ b) :
    StrictInterl (X - C μ) ((X - C a) * (X - C b)) := by
  refine ⟨isRealRooted_X_sub_C μ,
    ⟨mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),
      (Splits.X_sub_C a).mul (Splits.X_sub_C b)⟩,
    [μ], [a, b], by simp, ?_, by simp, ?_, Or.inl ⟨by simp, ?_⟩⟩
  · simpa using ha.trans hb
  · rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  · simpa only [ListInterlaces, and_true] using And.intro ha hb

/-- The polynomial obtained by deleting one pinched factor interlaces the
original polynomial, the pinched polynomial, and its remainder. This is the
common-interlacer construction used throughout Section 4. -/
theorem pinching_common_interlacer
    {h : ℝ[X]} (hh : h ≠ 0) (hhs : h.Splits) {a b μ : ℝ}
    (ha : a ≤ μ) (hb : μ ≤ b) (hμ : a + b < 2 * μ) :
    StrictInterl ((X - C μ) * h) ((X - C a) * (X - C b) * h) ∧
      StrictInterl ((X - C μ) * h) ((X - C μ) ^ 2 * h) ∧
      StrictInterl ((X - C μ) * h)
        ((X - C a) * (X - C b) * h - (X - C μ) ^ 2 * h) := by
  have hp := (interlaces_linear_quadratic ha hb).mul_common_factor hh hhs
  have hf : (X - C μ) * h ≠ 0 := mul_ne_zero (X_sub_C_ne_zero μ) hh
  have hfs : ((X - C μ) * h).Splits := (Splits.X_sub_C μ).mul hhs
  have ht := (interlaces_one_linear (natDegree_X_sub_C μ)).toStrictInterl
    |>.mul_common_factor hf hfs
  have hρ := hb.trans (le_pinching_remainder_root hμ)
  have hl : StrictInterl (X - C μ)
      (X - C ((μ ^ 2 - a * b) / (2 * μ - (a + b)))) := by
    simpa only [map_neg, sub_eq_add_neg] using
      (StrictInterl.X_add_C_iff (a := -((μ ^ 2 - a * b) / (2 * μ - (a + b))))
        (b := -μ)).mpr (neg_le_neg hρ)
  have hd : 2 * μ - (a + b) ≠ 0 := by linarith
  have hr := (hl.C_mul_right hd).mul_common_factor hh hhs
  rw [pinching_difference_eq h hμ]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using hp
  · simpa only [mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul, pow_two] using ht
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using hr

end RealRooted.LeakeRyder
