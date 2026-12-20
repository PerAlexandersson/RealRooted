module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStrip
public import RealRooted.MatrixInterlacing.WeightedThreeStateStripPhase
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oscillation estimates for the weighted three-state strip

The compactified characteristic expansion and domination on the closed interval
supply the phase signs, including the terminal even-row sign. Source: RealRooted
issue #2089, characteristic-root proof.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The continuous polynomial-valued oscillation after multiplying by
`sqrt (rho-r)^n`. Its zeros in the open interval are the negative row zeros. -/
def weightedStripOscillation (rho e : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n +
    2 * (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).re

/-- The scaled oscillation is continuous up to the two characteristic endpoints. -/
theorem weightedStripOscillation_continuousOn {rho e : ℝ} (hrho : 0 < rho) (n : ℕ) :
    ContinuousOn (weightedStripOscillation rho e n) (Set.Icc 0 rho) := by
  have hA := weightedStripAmplitude_continuousOn hrho e
  have hL := weightedStripPhaseRoot_continuous rho
  have hB := weightedStripPhaseAmplitude_continuousOn hrho e
  exact (hA.mul
    (((continuousOn_const.sub continuousOn_id).mul (by fun_prop)).pow n)).add
    ((Complex.continuous_re.comp_continuousOn (hB.mul (hL.continuousOn.pow n))).const_mul 2)

/-- The compactified root has strictly larger modulus than the real root,
except at the zero endpoint. -/
theorem weightedStripPhaseRoot_norm_gt {rho r : ℝ} (hr : 0 < r) (hrho : r ≤ rho) :
    |(1 - r) * Real.sqrt (rho - r)| < ‖weightedStripPhaseRoot rho r‖ := by
  have hδ : 0 ≤ rho - r := sub_nonneg.mpr hrho
  have hV : 0 ≤ (3 * rho + r) / 4 := by linarith
  have hsq : ‖weightedStripPhaseRoot rho r‖ ^ 2 -
      ((1 - r) * Real.sqrt (rho - r)) ^ 2 = 3 * r * (rho - r) + r ^ 3 := by
    rw [Complex.sq_norm]
    simp only [weightedStripPhaseRoot, Complex.normSq_apply, ← pow_two]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hδ, Real.sq_sqrt hV]
    ring
  apply abs_lt_of_sq_lt_sq _ (norm_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hr.le) hδ,
    pow_pos hr 3]

/-- The real part of the unscaled characteristic expansion is a real mode plus
one conjugate-pair contribution. -/
theorem weightedStripRow_eval_eq_real_expansion {rho e r s v : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hcubic : r ^ 3 = s * (rho - r))
    (hvsq : v ^ 2 = s + 3 * r ^ 2 / 4) (n : ℕ) :
    (weightedStripRow rho e n).eval (-s) =
      (r ^ 2 + e * s) / (3 * r ^ 2 + s) * (1 - r) ^ n +
        2 * (weightedThreeStateAmplitudeB r v
          ((r ^ 2 + e * s) / (3 * r ^ 2 + s)) *
            (1 + r / 2 + v * Complex.I) ^ n).re := by
  let A : ℝ := (r ^ 2 + e * s) / (3 * r ^ 2 + s)
  let B := weightedThreeStateAmplitudeB r v A
  let z : ℂ := 1 + r / 2 + v * Complex.I
  have h := congrArg Complex.re
    (weightedStripRow_eval_eq_expansion (e := e) hs hv hcubic hvsq n)
  change (weightedStripRow rho e n).eval (-s) =
    ((A : ℂ) * (1 - r) ^ n + B * z ^ n +
      star B * (1 + r / 2 - v * Complex.I) ^ n).re at h
  have hconj : star z = 1 + (r : ℂ) / 2 - v * Complex.I := by simp [z, sub_eq_add_neg]
  rw [← hconj, ← star_pow, ← star_mul'] at h
  have hreal : (A : ℂ) * (1 - r) ^ n = ((A * (1 - r) ^ n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal] at h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at h
  change (weightedStripRow rho e n).eval (-s) = A * (1 - r) ^ n + 2 * (B * z ^ n).re
  linarith [h]

/-- The regularized amplitudes and root agree with the characteristic data
in the open interval. -/
theorem weightedStripPhase_coordinates {rho e r : ℝ} (hr : 0 < r) (hrrho : r < rho) :
    let h := Real.sqrt (rho - r)
    let V := Real.sqrt ((3 * rho + r) / 4)
    let v := r * V / h
    let s := characteristicScale rho r
    0 < v ∧ v ^ 2 = s + 3 * r ^ 2 / 4 ∧
      weightedStripAmplitude rho e r = (r ^ 2 + e * s) / (3 * r ^ 2 + s) ∧
      weightedStripPhaseAmplitude rho e r =
        weightedThreeStateAmplitudeB r v (weightedStripAmplitude rho e r) ∧
      weightedStripPhaseRoot rho r = (h : ℂ) * (1 + r / 2 + v * Complex.I) := by
  let h := Real.sqrt (rho - r)
  let V := Real.sqrt ((3 * rho + r) / 4)
  have hh : 0 < h := Real.sqrt_pos.mpr (sub_pos.mpr hrrho)
  have hV : 0 < V := Real.sqrt_pos.mpr (by linarith)
  have hh2 : h ^ 2 = rho - r := Real.sq_sqrt (sub_nonneg.mpr hrrho.le)
  have hV2 : V ^ 2 = (3 * rho + r) / 4 := Real.sq_sqrt (by linarith)
  have hA : weightedStripAmplitude rho e r =
      (r ^ 2 + e * characteristicScale rho r) /
        (3 * r ^ 2 + characteristicScale rho r) :=
    (weightedThreeStateAmplitudeA_eq_characteristic hr hrrho).symm.trans
      (weightedThreeStateAmplitudeA_eq_residue hr.ne')
  refine ⟨div_pos (mul_pos hr hV) hh, ?_, hA, ?_, ?_⟩
  · change (r * V / h) ^ 2 = _
    rw [div_pow, mul_pow, hh2, hV2, characteristicScale]
    field_simp
    ring
  · apply Complex.ext
    · rfl
    · change (1 - 3 * weightedStripAmplitude rho e r) * h / (4 * V) =
        r * (1 - 3 * weightedStripAmplitude rho e r) / (4 * (r * V / h))
      field_simp
  · apply Complex.ext
    · simp [weightedStripPhaseRoot, mul_comm]
    · norm_num [weightedStripPhaseRoot]
      field_simp [hh.ne']

/-- The nonoscillating mode is strictly smaller than the conjugate pair on
the entire compact interval, including the endpoint used by even rows. -/
theorem weightedStripOscillation_mode_lt {rho e r : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (hr : r ∈ Set.Icc 0 rho)
    {n : ℕ} (hn : n ≠ 0) :
    |weightedStripAmplitude rho e r * ((1 - r) * Real.sqrt (rho - r)) ^ n| <
      2 * ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n := by
  let A := weightedStripAmplitude rho e r
  let B := weightedStripPhaseAmplitude rho e r
  let R := ‖weightedStripPhaseRoot rho r‖
  let u := (1 - r) * Real.sqrt (rho - r)
  have hA : 0 ≤ A ∧ A ≤ 1 / 2 := weightedStripAmplitude_mem hrho he hehalf hr
  have hB : (1 - A) / 2 ≤ ‖B‖ := Complex.re_le_norm B
  have hR : 0 < R := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (weightedStripPhaseRoot_mem_slitPlane hrho hr))
  have key : |u| ^ n ≤ R ^ n ∧ (|u| ^ n < R ^ n ∨ A < 1 / 2) := by
    rcases hr.1.eq_or_lt with hzero | hrpos
    · subst hzero
      have hle : |u| ≤ R := by
        simpa [u, R, weightedStripPhaseRoot] using
          Complex.abs_re_le_norm (weightedStripPhaseRoot rho 0)
      exact ⟨pow_le_pow_left₀ (abs_nonneg _) hle n,
        Or.inr (by simp [A, weightedStripAmplitude, div_lt_iff₀, hrho]; linarith)⟩
    · have h := pow_lt_pow_left₀ (weightedStripPhaseRoot_norm_gt hrpos hr.2) (abs_nonneg _) hn
      exact ⟨h.le, Or.inl h⟩
  change |A * u ^ n| < 2 * ‖B‖ * R ^ n
  rw [abs_mul, abs_of_nonneg hA.1, abs_pow]
  have hT := pow_pos hR n
  have hB' := mul_le_mul_of_nonneg_right hB hT.le
  rcases key with ⟨hp, h | h⟩
  · nlinarith [mul_pos (by linarith : 0 < 1 - A) (sub_pos.2 h),
      mul_nonneg (by linarith : 0 ≤ 1 - 2 * A) (pow_nonneg (abs_nonneg u) n)]
  · nlinarith [mul_pos (sub_pos.2 h) hT, mul_nonneg hA.1 (sub_nonneg.2 hp)]

private theorem mul_pow_eq_polar (w z : ℂ) (n : ℕ) :
    w * z ^ n = ((‖w‖ * ‖z‖ ^ n : ℝ) : ℂ) *
      Complex.exp ((((n : ℝ) * Complex.arg z + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
  push_cast
  rw [add_mul, mul_assoc (n : ℂ) (Complex.arg z : ℂ) Complex.I,
    Complex.exp_add, Complex.exp_nat_mul]
  calc
    w * z ^ n = ((‖w‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I)) *
        ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) ^ n := by
      rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by ring

private theorem re_mul_pow_eq_norm_mul_cos (w z : ℂ) (n : ℕ) :
    (w * z ^ n).re = ‖w‖ * ‖z‖ ^ n *
      Real.cos ((n : ℝ) * Complex.arg z + Complex.arg w) := by
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re (mul_pow_eq_polar w z n)

/-- The imaginary part of the dominant mode has the sine of the continuous phase. -/
theorem weightedStripPhase_im (rho e : ℝ) (n : ℕ) (r : ℝ) :
    (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).im =
      ‖weightedStripPhaseAmplitude rho e r‖ * ‖weightedStripPhaseRoot rho r‖ ^ n *
        Real.sin (weightedStripPhase rho e n r) := by
  simpa only [weightedStripPhase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im
      (mul_pow_eq_polar (weightedStripPhaseAmplitude rho e r) (weightedStripPhaseRoot rho r) n)

/-- At every integral phase level the oscillation has the prescribed alternating sign. -/
theorem weightedStripOscillation_sign {rho e r : ℝ} (hrho : 0 < rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (hr : r ∈ Set.Icc 0 rho)
    {n : ℕ} (hn : n ≠ 0) (j : ℕ)
    (hphase : weightedStripPhase rho e n r = (j : ℝ) * Real.pi) :
    0 < (-1 : ℝ) ^ j * weightedStripOscillation rho e n r := by
  have hbound := abs_lt.mp (weightedStripOscillation_mode_lt hrho he hehalf hr hn)
  have hpolar := re_mul_pow_eq_norm_mul_cos
    (weightedStripPhaseAmplitude rho e r) (weightedStripPhaseRoot rho r) n
  change (weightedStripPhaseAmplitude rho e r * weightedStripPhaseRoot rho r ^ n).re =
    _ * Real.cos (weightedStripPhase rho e n r) at hpolar
  rw [hphase, Real.cos_nat_mul_pi] at hpolar
  rw [weightedStripOscillation, hpolar]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> nlinarith [hbound.1, hbound.2]

/-- In the open characteristic interval, multiplying the row evaluation by a
positive factor gives exactly the compactified oscillation. -/
theorem weightedStripOscillation_eq_eval {rho e r : ℝ} (hr : 0 < r)
    (hrrho : r < rho) (n : ℕ) :
    weightedStripOscillation rho e n r =
      Real.sqrt (rho - r) ^ n *
        (weightedStripRow rho e n).eval (-characteristicScale rho r) := by
  let h := Real.sqrt (rho - r)
  let V := Real.sqrt ((3 * rho + r) / 4)
  let v := r * V / h
  let s := characteristicScale rho r
  obtain ⟨hv, hv2, hA, hB, hL⟩ := weightedStripPhase_coordinates (e := e) hr hrrho
  have hs : 0 < s := characteristicScale_pos hr hrrho
  have hc : r ^ 3 = s * (rho - r) := by
    dsimp [s, characteristicScale]
    exact (div_mul_cancel₀ _ (sub_pos.mpr hrrho).ne').symm
  have heval := weightedStripRow_eval_eq_real_expansion (e := e) hs hv hc hv2 n
  rw [← hA] at heval
  let B := weightedThreeStateAmplitudeB r v (weightedStripAmplitude rho e r)
  let z : ℂ := 1 + r / 2 + v * Complex.I
  have hmul : (B * ((h : ℂ) * z) ^ n).re = h ^ n * (B * z ^ n).re := by
    rw [mul_pow, mul_left_comm B, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [weightedStripOscillation, hB, hL]
  change _ + 2 * (B * ((h : ℂ) * z) ^ n).re = h ^ n * _
  rw [hmul, heval, mul_pow]
  ring

end RealRooted
