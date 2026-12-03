/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Polynomial.HasseDerivBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative bounds in the degree-gap certificate

Polytool's `absolute_value_bound` is the Horner evaluation of the absolute
coefficients at a nonnegative radius, equivalently `Σ_j |c_j| r^j`.
The circle quotient bound is exactly
`T₀ = absolute_value_bound(A,r) / (|lc(B)| r^deg(B) - tail_bound(B,r))`.
The derivative's Cauchy bound supplies `s`, and the same coefficient sum at
`s` bounds every critical value of `φ`. No sign or normalization factors are
suppressed in these estimates.

Source: `dominance::degree_gap::degree_gap_certificate`, tracked at
https://github.com/PerAlexandersson/RealRooted/issues/2708#issuecomment-7372592277.
-/

@[expose] public noncomputable section

namespace Polynomial

variable {K : Type*} [NormedField K]

/-- The absolute-coefficient sum used by Polytool's Horner bound. Coefficients
are ascending; padding by further zero coefficients does not affect the value. -/
def coefficientMagnitudeBound (p : K[X]) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * r ^ j

/-- The absolute-coefficient bound of the zero polynomial vanishes at every radius. -/
theorem coefficientMagnitudeBound_zero (r : ℝ) :
    coefficientMagnitudeBound (0 : K[X]) r = 0 := by
  simp [coefficientMagnitudeBound]

/-- The absolute-coefficient bound is nonnegative at a nonnegative radius. -/
theorem coefficientMagnitudeBound_nonneg (p : K[X]) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ coefficientMagnitudeBound p r := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr j)

/-- The code's coefficient sum bounds the polynomial throughout the closed disk. -/
theorem norm_eval_le_coefficientMagnitudeBound (p : K[X]) {r : ℝ} {z : K}
    (hz : ‖z‖ ≤ r) : ‖p.eval z‖ ≤ coefficientMagnitudeBound p r := by
  have hs : p.support ⊆ Finset.range (p.natDegree + 1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj))
  have he := norm_eval_hasseDeriv_le_sum_of_support_subset (k := 0) hs z
  simp only [hasseDeriv_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul] at he
  refine he.trans (Finset.sum_le_sum fun j _ => ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)

/-- The absolute-coefficient sum is unchanged when a real polynomial is read
as a complex polynomial; the common real scale is retained exactly. -/
theorem coefficientMagnitudeBound_map_ofReal (p : ℝ[X]) (r : ℝ) :
    coefficientMagnitudeBound (p.map Complex.ofRealHom) r = coefficientMagnitudeBound p r := by
  simp only [coefficientMagnitudeBound, natDegree_map, coeff_map,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]

/-- Outside a positive base radius, a polynomial of degree at most `d` grows
no faster than the `d`-th power times the code's coefficient bound at that radius. -/
theorem coefficientMagnitudeBound_le_mul_div_pow {p : K[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    coefficientMagnitudeBound p s ≤ coefficientMagnitudeBound p r * (s / r) ^ d := by
  rw [coefficientMagnitudeBound, coefficientMagnitudeBound, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjd : j ≤ d := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hd
  have hp : (s / r) ^ j ≤ (s / r) ^ d :=
    pow_le_pow_right₀ ((one_le_div hr).mpr hrs) hjd
  have he : ‖p.coeff j‖ * s ^ j = (‖p.coeff j‖ * r ^ j) * (s / r) ^ j := by
    rw [div_pow]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _))

/-- A concrete strict lower bound on the radius suffices for the code's
quarter-tail inequality. This proves that searching larger integer radii terminates. -/
theorem quarter_tail_of_large_radius {p : K[X]} (hp : p ≠ 0) {r : ℝ}
    (hr : 1 ≤ r)
    (hlarge : 4 * coefficientMagnitudeBound p.eraseLead 1 / ‖p.leadingCoeff‖ < r) :
    4 * coefficientMagnitudeBound p.eraseLead r <
      ‖p.leadingCoeff‖ * r ^ p.natDegree := by
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  by_cases hd : p.natDegree = 0
  · have he : p.eraseLead = 0 := by
      rw [eq_C_of_natDegree_eq_zero hd, eraseLead_C]
    simpa only [he, coefficientMagnitudeBound_zero, mul_zero, hd, pow_zero, mul_one] using hlc
  · have htail := coefficientMagnitudeBound_le_mul_div_pow p.eraseLead_natDegree_le one_pos hr
    simp only [div_one] at htail
    have hl := (div_lt_iff₀ hlc).mp hlarge
    have hpow : 0 < r ^ (p.natDegree - 1) := pow_pos hrpos _
    have hstrict := mul_lt_mul_of_pos_right hl hpow
    have he : r * ‖p.leadingCoeff‖ * r ^ (p.natDegree - 1) =
        ‖p.leadingCoeff‖ * r ^ p.natDegree := by
      calc
        _ = ‖p.leadingCoeff‖ * (r * r ^ (p.natDegree - 1)) := by ring
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by lia : 1 ≤ p.natDegree)]
    rw [he] at hstrict
    linarith

/-- Removing the leading monomial leaves exactly the tail used by the code. -/
theorem norm_eval_ge_leading_sub_tail (p : K[X]) {r : ℝ} {z : K} (hz : ‖z‖ = r) :
    ‖p.leadingCoeff‖ * r ^ p.natDegree - coefficientMagnitudeBound p.eraseLead r ≤
      ‖p.eval z‖ := by
  have he : p.eval z = p.eraseLead.eval z + p.leadingCoeff * z ^ p.natDegree := by
    conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
    rw [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hnorm := norm_add_le (p.eval z) (-p.eraseLead.eval z)
  have htail := norm_eval_le_coefficientMagnitudeBound p.eraseLead hz.le
  have hlead : ‖p.eval z + -p.eraseLead.eval z‖ =
      ‖p.leadingCoeff‖ * r ^ p.natDegree := by
    rw [he, add_comm, neg_add_cancel_left, norm_mul, norm_pow, hz]
  rw [hlead, norm_neg] at hnorm
  linarith

/-- The exact quotient bound chosen by the code gives the strict comparison
needed for Rouché on the outer circle. -/
theorem norm_eval_lt_level_mul_of_quotient_bound {A B : ℂ[X]} {r T : ℝ}
    (hr : 0 ≤ r)
    (htail : 4 * coefficientMagnitudeBound B.eraseLead r <
      ‖B.leadingCoeff‖ * r ^ B.natDegree)
    (hT : coefficientMagnitudeBound A r /
      (‖B.leadingCoeff‖ * r ^ B.natDegree - coefficientMagnitudeBound B.eraseLead r) < T)
    {y z : ℂ} (hy : ‖y‖ = T) (hz : ‖z‖ = r) :
    ‖A.eval z‖ < ‖y * B.eval z‖ := by
  have hnonneg := coefficientMagnitudeBound_nonneg B.eraseLead hr
  have hden : 0 < ‖B.leadingCoeff‖ * r ^ B.natDegree -
      coefficientMagnitudeBound B.eraseLead r := by linarith
  have hT0 : 0 < T := lt_of_le_of_lt
    (div_nonneg (coefficientMagnitudeBound_nonneg A hr) hden.le) hT
  have hbound := (div_lt_iff₀ hden).mp hT
  have hB := norm_eval_ge_leading_sub_tail B hz
  have hA := norm_eval_le_coefficientMagnitudeBound A hz.le
  rw [norm_mul, hy]
  exact hA.trans_lt (hbound.trans_le (mul_le_mul_of_nonneg_left hB hT0.le))

/-- The derivative's Cauchy radius and the absolute-coefficient sum bound all
critical values, including values at repeated critical points. -/
theorem norm_eval_le_coefficientMagnitudeBound_of_derivative_root
    {φ : ℂ[X]} (hd : φ.natDegree ≠ 0) {s : ℝ}
    (hs : (φ.derivative.cauchyBound : ℝ) ≤ s) {z : ℂ}
    (hz : φ.derivative.IsRoot z) : ‖φ.eval z‖ ≤ coefficientMagnitudeBound φ s := by
  have hnorm := hz.norm_lt_cauchyBound (derivative_ne_zero.mpr hd)
  have hreal : ‖z‖ < (φ.derivative.cauchyBound : ℝ) := hnorm
  exact norm_eval_le_coefficientMagnitudeBound φ (hreal.le.trans hs)

/-- Levels beyond the critical-value bound have only simple preimages. -/
theorem derivative_eval_ne_zero_of_critical_value_bound {φ : ℂ[X]}
    (hd : φ.natDegree ≠ 0) {s : ℝ} (hs : (φ.derivative.cauchyBound : ℝ) ≤ s)
    {z : ℂ} (hz : coefficientMagnitudeBound φ s < ‖φ.eval z‖) :
    φ.derivative.eval z ≠ 0 := by
  intro he
  exact (not_lt_of_ge (norm_eval_le_coefficientMagnitudeBound_of_derivative_root hd hs he)) hz

end Polynomial
