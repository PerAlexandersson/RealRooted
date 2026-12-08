module

public import RealRooted.ThreeTermRecurrence.ShiftedChebyshevFamily
import RealRooted.ThreeTermRecurrence.ShiftedChebyshevRootRegions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Chebyshev moment transforms

We use the existing shifted Chebyshev family at parameter `-1`, whose coefficient
of `X ^ k` is `choose (n + k) (2 * k)`. Its trigonometric formula has a particularly
simple antiderivative after a quadratic scaling.

Source: unpublished manuscript, short proof of A339000, Theorem 1 and its proof;
see also https://github.com/PerAlexandersson/RealRooted/issues/2297.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace RealRooted.ChebyshevTransform

/-- The binomial Chebyshev row `∑ k, choose (n + k) (2 * k) X ^ k`. -/
noncomputable def row (n : ℕ) : ℝ[X] := shiftedChebyshevFamily (-1) n

/-- The binomial coefficient formula for the Chebyshev row. -/
theorem row_coeff (n k : ℕ) :
    (row n).coeff k = (Nat.choose (n + k) (2 * k) : ℝ) := by
  simp only [row, shiftedChebyshevFamily_coeff, add_neg_cancel, zero_mul, add_zero]

/-- Each row is monic of degree its index. -/
theorem row_isMonicOfDegree (n : ℕ) : (row n).IsMonicOfDegree n :=
  constantLagFamily_isMonicOfDegree 1 2 (-1) n

/-- The two-step recurrence for the binomial Chebyshev rows. -/
theorem row_add_two (n : ℕ) : row (n + 2) = (X + 2) * row (n + 1) - row n := by
  simp only [row, shiftedChebyshevFamily, constantLagFamily_add_two, one_pow, C_1, one_mul]
  norm_num [map_ofNat]

/-- The trigonometric identity in a form valid even when `cos w = 0`. -/
theorem row_eval_mul_cos (n : ℕ) (w : ℝ) :
    (row n).eval (-4 * Real.sin w ^ 2) * Real.cos w =
      Real.cos ((2 * n + 1) * w) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row, shiftedChebyshevFamily]
  | one =>
    simp only [row, shiftedChebyshevFamily, constantLagFamily_one, eval_add, eval_X,
      eval_C]
    norm_num only [Nat.cast_one] at ⊢
    rw [Real.cos_three_mul]
    linear_combination (-4 * Real.cos w) * (Real.sin_sq_add_cos_sq w)
  | more n ih ih1 =>
    rw [row_add_two]
    simp only [eval_sub, eval_mul, eval_add, eval_X, eval_ofNat]
    have ht : Real.cos ((2 * (n + 2 : ℝ) + 1) * w) =
        2 * Real.cos (2 * w) * Real.cos ((2 * (n + 1 : ℝ) + 1) * w) -
          Real.cos ((2 * (n : ℝ) + 1) * w) := by
      rw [show (2 * (n + 2 : ℝ) + 1) * w = (2 * (n + 1 : ℝ) + 1) * w + 2 * w by ring,
        show (2 * (n : ℝ) + 1) * w = (2 * (n + 1 : ℝ) + 1) * w - 2 * w by ring,
        Real.cos_add, Real.cos_sub]
      ring
    push_cast at ih1 ⊢
    rw [ht, Real.cos_two_mul]
    linear_combination (-4 * Real.sin w ^ 2 + 2) * ih1 - ih +
      (-4) * Real.cos ((2 * (n + 1 : ℝ) + 1) * w) * (Real.sin_sq_add_cos_sq w)

/-- The usual quotient formula away from the zero of the denominator. -/
theorem row_eval (n : ℕ) {w : ℝ} (hw : Real.cos w ≠ 0) :
    (row n).eval (-4 * Real.sin w ^ 2) = Real.cos ((2 * n + 1) * w) / Real.cos w :=
  (eq_div_iff hw).2 (row_eval_mul_cos n w)

/-- Integrating the Chebyshev row after quadratic scaling requires just one sine. -/
theorem integral_row (n : ℕ) {w b : ℝ} (hw0 : 0 < w) (hw : w < Real.pi / 2)
    (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    (∫ s in (0 : ℝ)..b, (row n).eval (-4 * (s * Real.sin w) ^ 2)) =
      Real.sin ((2 * n + 1) * Real.arcsin (b * Real.sin w)) /
        ((2 * n + 1) * Real.sin w) := by
  let N : ℝ := 2 * n + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin w < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ w by linarith [Real.pi_pos]) le_rfl hw
    simpa only [Real.sin_pi_div_two] using h
  have hder (s : ℝ) (hsb : s ∈ uIcc (0 : ℝ) b) :
      HasDerivAt (fun t : ℝ =>
        Real.sin (N * Real.arcsin (t * Real.sin w)) / (N * Real.sin w))
        ((row n).eval (-4 * (s * Real.sin w) ^ 2)) s := by
    rw [uIcc_of_le hb0] at hsb
    have harg0 : 0 ≤ s * Real.sin w := mul_nonneg hsb.1 hs.le
    have harg1 : s * Real.sin w < 1 :=
      (mul_le_of_le_one_left hs.le (hsb.2.trans hb)).trans_lt hs1
    have hc : Real.cos (Real.arcsin (s * Real.sin w)) ≠ 0 := by
      rw [Real.cos_arcsin]
      exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
    have ht := (((Real.hasDerivAt_arcsin (by linarith : s * Real.sin w ≠ -1)
      (ne_of_lt harg1)).comp s ((hasDerivAt_id s).mul_const (Real.sin w))).const_mul N).sin
    simp only [Function.comp_apply, id_eq, one_mul] at ht
    have he := row_eval n hc
    rw [Real.sin_arcsin (by linarith) harg1.le, Real.cos_arcsin] at he
    convert ht.div_const (N * Real.sin w) using 1
    rw [he]
    dsimp [N]
    field_simp
  have hi : IntervalIntegrable (fun s : ℝ =>
      (row n).eval (-4 * (s * Real.sin w) ^ 2)) volume 0 b := by
    exact ((row n).continuous.comp (by fun_prop)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  simpa only [zero_mul, Real.arcsin_zero, mul_zero, Real.sin_zero, zero_div, sub_zero, N]
    using h

/-- Integrate each coefficient of a Chebyshev row against the even moments of `μ`. -/
noncomputable def momentRow (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C ((row n).coeff k * ∫ s, s ^ (2 * k) ∂μ) * X ^ k

/-- The moment transform has no terms above the original row index. -/
theorem momentRow_natDegree_le (μ : Measure ℝ) (n : ℕ) :
    (momentRow μ n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; lia)

/-- Continuous functions are integrable against a finite measure supported on `[0,1]`. -/
theorem integrable_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h := hf.integrableOn_Icc (μ := μ) (a := (0 : ℝ)) (b := 1)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

/-- Evaluation commutes with the finite coefficientwise moment integral. -/
theorem momentRow_eval {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) (n : ℕ) (y : ℝ) :
    (momentRow μ n).eval y = ∫ s, (row n).eval (s ^ 2 * y) ∂μ := by
  simp only [momentRow, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [(row n).eval_eq_sum_range' (n := n + 1) (by
    rw [(row_isMonicOfDegree n).natDegree_eq]; lia)]
  rw [integral_finsetSum _ (fun k _ =>
    integrable_of_continuous hμ (by fun_prop))]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_pow, ← pow_mul]
  rw [integral_const_mul, integral_mul_const]
  ring

/-- Every probability moment transform has constant coefficient one. -/
theorem momentRow_eval_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (momentRow μ n).eval 0 = 1 := by
  rw [momentRow_eval hμ]
  simp only [mul_zero, row, shiftedChebyshevFamily_eval_zero]
  simp

end RealRooted.ChebyshevTransform
