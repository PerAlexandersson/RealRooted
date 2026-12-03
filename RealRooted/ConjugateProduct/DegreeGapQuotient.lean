/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.DegreeGapBounds
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalized rational quotient outside the certificate circle

The quarter-tail inequalities in Polytool imply that both polynomials divided
by their leading monomials differ from one by less than a quarter. At a root
of `A - y B`, the ratio `(lc(A)/lc(B)) z^(deg A-deg B) / y` therefore differs
from one by less than one. Its principal logarithm supplies the zero-winding
factor in the degree-gap proof. Common factors are permitted.

Source: https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7354145340.
-/

public section

namespace Polynomial

/-- The code's quarter-tail test controls the normalized leading-monomial
error at every point outside the certificate circle. -/
theorem norm_eval_div_leading_sub_one_lt {p : ℂ[X]} (hp : p ≠ 0) {r : ℝ} {z : ℂ}
    (hr : 0 < r) (hz : r ≤ ‖z‖)
    (htail : 4 * coefficientMagnitudeBound p.eraseLead r <
      ‖p.leadingCoeff‖ * r ^ p.natDegree) :
    ‖p.eval z / (p.leadingCoeff * z ^ p.natDegree) - 1‖ < 1 / 4 := by
  have hzpos : 0 < ‖z‖ := hr.trans_le hz
  have hzn : z ≠ 0 := norm_pos_iff.mp hzpos
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hden : 0 < ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree :=
    mul_pos (norm_pos_iff.mpr hlc) (pow_pos hzpos _)
  have hbound := coefficientMagnitudeBound_le_mul_div_pow
    (p.eraseLead_natDegree_le.trans (Nat.sub_le _ _)) hr hz
  have hratio : 0 < (‖z‖ / r) ^ p.natDegree := pow_pos (div_pos hzpos hr) _
  have hstrict := mul_lt_mul_of_pos_right htail hratio
  have he : ‖p.leadingCoeff‖ * r ^ p.natDegree * (‖z‖ / r) ^ p.natDegree =
      ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree := by
    rw [div_pow]
    field_simp
  rw [he] at hstrict
  have hnorm := norm_eval_le_coefficientMagnitudeBound p.eraseLead (le_refl ‖z‖)
  have hpoly : p.eval z - p.leadingCoeff * z ^ p.natDegree = p.eraseLead.eval z := by
    have heval := congrArg (eval z) p.eraseLead_add_C_mul_X_pow
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at heval
    exact sub_eq_iff_eq_add.mpr heval.symm
  rw [div_sub_one (mul_ne_zero hlc (pow_ne_zero _ hzn)), norm_div, hpoly,
    norm_mul, norm_pow]
  apply (div_lt_iff₀ hden).mpr
  linarith

private theorem norm_div_sub_one_lt_of_quarters {a b : ℂ}
    (ha : ‖a - 1‖ < 1 / 4) (hb : ‖b - 1‖ < 1 / 4) :
    ‖b / a - 1‖ < 1 := by
  have ha₀ : a ≠ 0 := by
    intro h
    simp only [h, zero_sub, norm_neg, norm_one] at ha
    linarith
  have hlow := norm_sub_norm_le (1 : ℂ) a
  rw [norm_one, norm_sub_rev] at hlow
  have he : b - a = (b - 1) + (1 - a) := by ring
  have hu := norm_add_le (b - 1) (1 - a)
  rw [← he, norm_sub_rev (1 : ℂ) a] at hu
  rw [div_sub_one ha₀, norm_div]
  apply (div_lt_one (norm_pos_iff.mpr ha₀)).mpr
  linarith

/-- At every outer root of `A - y B`, the leading rational monomial divided
by `y` lies in the open unit disk about one. All coefficient scales are explicit. -/
theorem norm_leading_quotient_sub_one_lt {A B : ℂ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdeg : B.natDegree ≤ A.natDegree) {r : ℝ} {z y : ℂ}
    (hr : 0 < r) (hz : r ≤ ‖z‖) (hy : y ≠ 0)
    (hAtail : 4 * coefficientMagnitudeBound A.eraseLead r <
      ‖A.leadingCoeff‖ * r ^ A.natDegree)
    (hBtail : 4 * coefficientMagnitudeBound B.eraseLead r <
      ‖B.leadingCoeff‖ * r ^ B.natDegree)
    (hroot : A.eval z = y * B.eval z) :
    ‖((A.leadingCoeff / B.leadingCoeff) * z ^ (A.natDegree - B.natDegree)) / y - 1‖ < 1 := by
  have ha := norm_eval_div_leading_sub_one_lt hA hr hz hAtail
  have hb := norm_eval_div_leading_sub_one_lt hB hr hz hBtail
  have hzn : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
  have halc := leadingCoeff_ne_zero.mpr hA
  have hblc := leadingCoeff_ne_zero.mpr hB
  have hAz : A.eval z ≠ 0 := by
    intro he
    simp only [he, zero_div, zero_sub, norm_neg, norm_one] at ha
    linarith
  have hBz : B.eval z ≠ 0 := by
    intro he
    exact hAz (by rw [hroot, he, mul_zero])
  have hpow : z ^ A.natDegree = z ^ B.natDegree * z ^ (A.natDegree - B.natDegree) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  have he : ((A.leadingCoeff / B.leadingCoeff) *
      z ^ (A.natDegree - B.natDegree)) / y =
      (B.eval z / (B.leadingCoeff * z ^ B.natDegree)) /
        (A.eval z / (A.leadingCoeff * z ^ A.natDegree)) := by
    rw [hpow, hroot]
    field_simp [halc, hblc, hzn, hy, hBz]
  rw [he]
  exact norm_div_sub_one_lt_of_quarters ha hb

end Polynomial
