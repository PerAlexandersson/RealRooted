module

public import RealRooted.CombinatorialExamples.QuadraticLahUniform
import TauCeti.Analysis.Complex.ZeroMultiplicity
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The window roots of the quadratic Lah rows are the roots of smallest modulus

This file completes RealRooted issue #2684 (paper proof in RealRooted #2065, comment
7304914414, step 4). `QuadraticLahUniform` locates one simple negative root of `Q_n` in each
window `rootWindow c d k`, `1 ≤ k ≤ m`, on the certified range, and shows that there are no
other negative roots of modulus below `((mπ + π/2)/S)²`. Here we exclude nonreal and positive
roots of that modulus, so these are the `m` roots of `Q_n` nearest zero.

The proof is Rouché's theorem on the circle `‖v‖ = mπ + π/2` for `g_n(v) = v Q_n(-v²/S²)`
and `sin v`. On that circle `e^|Im v| ≤ 4 ‖sin v‖`, while the uniform estimate gives
`‖g_n(v) - sin v‖ < e^|Im v| / 4`. We use Tau Ceti's Rouché theorem for functions with a finite
zero divisor; to apply it we replace `sin` by its composite with the radial retraction onto the
closed disc, which has the same values on the circle and only the zeros `kπ`, `|k| ≤ m`.

## Main results

* `exp_abs_im_le_four_mul_norm_sin`: `e^|Im v| ≤ 4 ‖sin v‖` on `‖v‖ = mπ + π/2`.
* `countP_roots_scaledPolynomial_norm_lt`: `g_n` has exactly `2m + 1` zeros, counted with
  multiplicity, in `‖v‖ < mπ + π/2`.
* `exists_mem_rootWindow_of_aeval_eq_zero`: every complex root `z` of `Q_n` with
  `‖z‖ < ((mπ + π/2)/S)²` is real and lies in some window `rootWindow c d k`, `1 ≤ k ≤ m`.
* `countP_roots_normalizedPolynomial_norm_lt`: `Q_n` has exactly `m` roots, counted with
  multiplicity, in that disc.
* `exists_sqrt_range_roots_norm_lt`: both statements hold for all `m ≤ η√n`, `n ≥ N`.
-/

public section

open Polynomial
open scoped Real

noncomputable section

namespace RealRooted.QuadraticLah

/-! ### A lower bound for `sin` on half-integer circles -/

private theorem sq_norm_sin (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sin_eq, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    mul_one, zero_add]
  linear_combination Real.sin z.re ^ 2 * Real.cosh_sq z.im +
    Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

/-- On the circle `‖v‖ = mπ + π/2` the sine is bounded below by its growth rate:
`e^|Im v| ≤ 4 ‖sin v‖`. -/
theorem exp_abs_im_le_four_mul_norm_sin (m : ℕ) {v : ℂ} (hv : ‖v‖ = m * π + π / 2) :
    Real.exp |v.im| ≤ 4 * ‖Complex.sin v‖ := by
  have hπ := Real.pi_gt_three
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hR1 : 1 < (m : ℝ) * π + π / 2 := by nlinarith
  have hxy : v.re ^ 2 + v.im ^ 2 = (m * π + π / 2) ^ 2 := by
    rw [← hv, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq := sq_norm_sin v
  have hE0 := Real.exp_pos |v.im|
  have hN := norm_nonneg (Complex.sin v)
  suffices h : Real.exp |v.im| ^ 2 ≤ 16 * ‖Complex.sin v‖ ^ 2 by nlinarith
  have hE2 : Real.exp |v.im| ^ 2 = Real.exp (2 * |v.im|) := by
    rw [sq, ← Real.exp_add, two_mul]
  rcases le_or_gt |v.im| (1 / 2) with hy | hy
  · have he : Real.exp |v.im| ^ 2 < 3 := by
      rw [hE2]
      refine (Real.exp_le_exp.mpr (by linarith : 2 * |v.im| ≤ 1)).trans_lt ?_
      linarith [Real.exp_one_lt_d9]
    have hcosR : Real.cos (m * π + π / 2) = 0 :=
      Real.cos_eq_zero_iff.mpr ⟨m, by push_cast; ring⟩
    have hx : |v.re| ≤ m * π + π / 2 := by nlinarith [sq_abs v.re, abs_nonneg v.re]
    have hRx : m * π + π / 2 - |v.re| ≤ 1 / 4 := by
      nlinarith [sq_abs v.re, sq_abs v.im, abs_nonneg v.re, abs_nonneg v.im]
    have hcos : |Real.cos v.re| ≤ 1 / 4 := by
      have h := Real.abs_cos_sub_cos_le |v.re| (m * π + π / 2)
      rw [Real.cos_abs, hcosR, sub_zero, abs_sub_comm,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ m * π + π / 2 - |v.re|)] at h
      linarith
    have hcos2 : Real.cos v.re ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.cos v.re)]
    nlinarith [Real.sin_sq_add_cos_sq v.re, sq_nonneg (Real.sinh v.im)]
  · have he : 2 ≤ Real.exp |v.im| ^ 2 := by
      rw [hE2]
      have h1 := Real.add_one_le_exp 1
      have h2 := Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 2 * |v.im|)
      linarith
    have hsinh : Real.sinh v.im ^ 2 = ((Real.exp |v.im| - Real.exp (-|v.im|)) / 2) ^ 2 := by
      rw [← sq_abs, Real.abs_sinh, Real.sinh_eq]
    have hEF : Real.exp |v.im| * Real.exp (-|v.im|) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hF := Real.exp_pos (-|v.im|)
    have h1 : Real.exp |v.im| ≤ 2 * (Real.exp |v.im| - Real.exp (-|v.im|)) := by nlinarith
    have h2 := pow_le_pow_left₀ hE0.le h1 2
    nlinarith [sq_nonneg (Real.sin v.re)]

/-! ### `sin`, retracted onto a disc -/

/-- `sin` composed with the radial retraction onto the closed disc of radius `R`. It agrees with
`sin` on that disc and outside takes the boundary values. -/
private def clampedSin (R : ℝ) (w : ℂ) : ℂ :=
  Complex.sin (w * ((R / max R ‖w‖ : ℝ) : ℂ))

private theorem clampedSin_of_norm_le {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ R) :
    clampedSin R w = Complex.sin w := by
  rw [clampedSin, max_eq_left hw, div_self hR.ne', Complex.ofReal_one, mul_one]

private theorem continuous_clampedSin {R : ℝ} (hR : 0 < R) : Continuous (clampedSin R) := by
  unfold clampedSin
  refine Complex.continuous_sin.comp (continuous_id.mul (Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.max continuous_norm) fun w => ?_)))
  exact (hR.trans_le (le_max_left _ _)).ne'

private theorem norm_mul_clamp {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    ‖w * ((R / max R ‖w‖ : ℝ) : ℂ)‖ = R := by
  have hw0 : ‖w‖ ≠ 0 := (hR.trans_le hw).ne'
  rw [max_eq_right hw, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg _))]
  field_simp

private theorem norm_intCast_mul_pi (k : ℤ) : ‖(k : ℂ) * π‖ = |(k : ℝ)| * π := by
  rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- `sin` has no zero on the circle of radius `mπ + π/2`. -/
private theorem sin_ne_zero_of_norm_eq {m : ℕ} {u : ℂ} (hu : ‖u‖ = m * π + π / 2) :
    Complex.sin u ≠ 0 := by
  intro h
  obtain ⟨k, rfl⟩ := Complex.sin_eq_zero_iff.mp h
  rw [norm_intCast_mul_pi] at hu
  have h2 : (2 * (|(k : ℝ)| - m)) * π = 1 * π := by linarith
  have h3 := mul_right_cancel₀ Real.pi_pos.ne' h2
  have h4 : (2 * (|k| - m) : ℤ) = 1 := by exact_mod_cast h3
  generalize |k| - (m : ℤ) = t at h4
  lia

/-- The zeros `kπ`, `|k| ≤ m`, of `sin` inside the circle of radius `mπ + π/2`. -/
private def sinZeros (m : ℕ) : Finset ℂ :=
  (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => (k : ℂ) * π

private theorem card_sinZeros (m : ℕ) : (sinZeros m).card = 2 * m + 1 := by
  rw [sinZeros, Finset.card_image_of_injective _ fun a b h => by
    have := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') h
    exact_mod_cast this, Int.card_Icc]
  lia

private theorem mem_sinZeros {m : ℕ} {z : ℂ} (hz : z ∈ sinZeros m) :
    ‖z‖ < m * π + π / 2 ∧ Complex.sin z = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_Icc] at hk
  have hk' : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
  refine ⟨?_, Complex.sin_int_mul_pi k⟩
  rw [norm_intCast_mul_pi]
  nlinarith

/-- The retracted sine has exactly the simple zeros `kπ`, `|k| ≤ m`. -/
private theorem isZeroMultiplicity_clampedSin (m : ℕ) :
    TauCeti.IsZeroMultiplicity (clampedSin (m * π + π / 2))
      fun z => (sinZeros m).val.count z := by
  have hπ := Real.pi_pos
  have hR : 0 < (m : ℝ) * π + π / 2 := by positivity
  refine TauCeti.isZeroMultiplicity_iff.2 fun z => ?_
  by_cases hz : clampedSin (m * π + π / 2) z = 0
  · have hzR : ‖z‖ < m * π + π / 2 := by
      by_contra! h
      exact sin_ne_zero_of_norm_eq (norm_mul_clamp hR h) hz
    have hsz : Complex.sin z = 0 := by rwa [clampedSin_of_norm_le hR hzR.le] at hz
    have hmem : z ∈ sinZeros m := by
      obtain ⟨k, rfl⟩ := Complex.sin_eq_zero_iff.mp hsz
      rw [norm_intCast_mul_pi] at hzR
      have hk : |(k : ℝ)| < m + 1 := by
        have : |(k : ℝ)| * π < (m + 1) * π := by linarith
        exact lt_of_mul_lt_mul_right this hπ.le
      have hk' : |k| < (m : ℤ) + 1 := by exact_mod_cast hk
      obtain ⟨h1, h2⟩ := abs_lt.mp hk'
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, rfl⟩
    rw [Multiset.count_eq_one_of_mem (sinZeros m).nodup hmem]
    refine ⟨dslope Complex.sin z,
      continuousAt_dslope_same.mpr (Complex.differentiable_sin z), ?_, ?_⟩
    · rw [dslope_same, Complex.deriv_sin]
      intro hc
      have := Complex.sin_sq_add_cos_sq z
      rw [hsz, hc] at this
      norm_num at this
    · filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hzR)] with w hw
      rw [clampedSin_of_norm_le hR (mem_ball_zero_iff.mp hw).le, pow_one, ← smul_eq_mul,
        sub_smul_dslope, hsz, sub_zero]
  · rw [Multiset.count_eq_zero.mpr fun h => hz ?_]
    · exact ⟨_, (continuous_clampedSin hR).continuousAt, hz,
        Filter.Eventually.of_forall fun w => by rw [pow_zero, one_mul]⟩
    · obtain ⟨h1, h2⟩ := mem_sinZeros h
      rw [clampedSin_of_norm_le hR h1.le, h2]

/-! ### The Rouché count -/

private theorem uniformConst_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < uniformConst c d := by
  have h : 0 ≤ 2 * kernelConst c d * momentBound (kernelCoth c d * kernelRate c d) := by
    unfold kernelConst momentBound
    positivity
  unfold uniformConst
  linarith [div_pos hd hc]

private theorem two_le_of_uniformThreshold_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℝ}
    (hn : uniformThreshold c d ≤ n) : 2 ≤ n := by
  have := div_pos hd hc
  have := sq_nonneg (2 * (kernelCoth c d * kernelRate c d) + 2)
  unfold uniformThreshold at hn
  linarith

private theorem eval_zero_normalizedPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedPolynomial c d n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_normalizedPolynomial hc hd]

private theorem normalizedPolynomial_ne_zero {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    normalizedPolynomial c d n ≠ 0 := fun h => by
  simpa [h] using eval_zero_normalizedPolynomial hc hd n

private theorem scaledPolynomial_ne_zero {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    scaledPolynomial c d n ≠ 0 := by
  refine mul_ne_zero X_ne_zero fun h => ?_
  have := congrArg (eval 0) h
  simp only [eval_comp, eval_mul, eval_C, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, eval_zero_normalizedPolynomial hc hd,
    eval_zero] at this
  exact one_ne_zero this

private theorem aeval_ofReal (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval x p

/-- **Rouché count in the odd variable** (RealRooted #2065, comment 7304914414, step 4). On the
certified range `g_n` has exactly `2m + 1` complex zeros, counted with multiplicity, in the open
disc `‖v‖ < mπ + π/2`, as `sin` does. -/
theorem countP_roots_scaledPolynomial_norm_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) :
    (((scaledPolynomial c d n).map (algebraMap ℝ ℂ)).roots.countP
      fun z => ‖z‖ < m * π + π / 2) = 2 * m + 1 := by
  have hπ := Real.pi_pos
  have hR : 0 < (m : ℝ) * π + π / 2 := by positivity
  have hG := map_ne_zero (f := algebraMap ℝ ℂ) (scaledPolynomial_ne_zero hc hd n)
  have hg : TauCeti.IsZeroMultiplicity
      (fun w => ((scaledPolynomial c d n).map (algebraMap ℝ ℂ)).eval w)
      fun z => ((scaledPolynomial c d n).map (algebraMap ℝ ℂ)).roots.count z := by
    simpa only [count_roots] using TauCeti.isZeroMultiplicity_eval_rootMultiplicity hG
  have hn0 : (0 : ℝ) < n := by linarith [two_le_of_uniformThreshold_le hc hd hn]
  have hC := uniformConst_pos hc hd
  have hε : uniformConst c d * (1 + (m * π + π / 2)) ^ 2 / n < 1 / 4 := by
    rw [div_lt_iff₀ hn0]
    have : (1 + (m * π + π / 2)) ^ 2 < (1 + (m + 1) * π) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    nlinarith
  have he := (isZeroMultiplicity_clampedSin m).countP_dist_lt_eq_of_norm_sub_lt hg (c := 0)
    (r := m * π + π / 2) fun w hw => by
      have hw' : ‖w‖ = m * π + π / 2 := by simpa using hw
      rw [clampedSin_of_norm_le hR hw'.le, eval_map_algebraMap]
      have h1 := norm_aeval_scaledPolynomial_sub_sin_le hc hd hn hw'.le
        (by linarith : (m : ℝ) * π + π / 2 ≤ Real.sqrt n)
      have h2 := exp_abs_im_le_four_mul_norm_sin m hw'
      have hE := Real.exp_pos |w.im|
      rw [mul_div_right_comm] at h1
      nlinarith [mul_lt_mul_of_pos_right hε hE]
  simp only [dist_zero_right] at he
  rw [he, Multiset.countP_eq_card.mpr fun z hz => (mem_sinZeros hz).1, Finset.card_val,
    card_sinZeros]

private theorem eval_neg_scaledPolynomial (c d x : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).eval (-x) = -(scaledPolynomial c d n).eval x := by
  rw [eval_scaledPolynomial, eval_scaledPolynomial, neg_sq, neg_mul]

/-- `g_n` has a real zero in every window `(kπ - π/2, kπ + π/2)`, `|k| ≤ m`. -/
private theorem exists_zero_int_window {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) {k : ℤ} (hk1 : -(m : ℤ) ≤ k) (hk2 : k ≤ m) :
    ∃ x ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2), (scaledPolynomial c d n).eval x = 0 := by
  have hπ := Real.pi_pos
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) := ⟨k.natAbs, by lia⟩
    obtain ⟨x, hx, hx0, -⟩ :=
      existsUnique_zero_scaledPolynomial hc hd hn hm hmn (k := j) (by lia) (by lia)
    refine ⟨-x, ⟨?_, ?_⟩, by rw [eval_neg_scaledPolynomial, hx0, neg_zero]⟩
    · push_cast
      linarith [hx.2]
    · push_cast
      linarith [hx.1]
  · refine ⟨0, ⟨?_, ?_⟩, by rw [eval_scaledPolynomial, zero_mul]⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by lia⟩
    obtain ⟨x, hx, hx0, -⟩ :=
      existsUnique_zero_scaledPolynomial hc hd hn hm hmn (k := j) (by lia) (by lia)
    exact ⟨x, by exact_mod_cast hx, hx0⟩

/-- On the certified range every complex zero of `g_n` in the disc `‖v‖ < mπ + π/2` is real:
the `2m + 1` real zeros from the windows already exhaust the Rouché count. -/
theorem exists_ofReal_eq_of_aeval_scaledPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n m : ℕ} (hn : uniformThreshold c d ≤ n)
    (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n) (hmn : (m + 1) * π ≤ Real.sqrt n)
    {w : ℂ} (hw : ‖w‖ < m * π + π / 2) (hw0 : aeval w (scaledPolynomial c d n) = 0) :
    ∃ x : ℝ, w = x := by
  classical
  have hπ := Real.pi_pos
  have hex : ∀ k ∈ Finset.Icc (-(m : ℤ)) m, ∃ x : ℝ,
      x ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2) ∧ (scaledPolynomial c d n).eval x = 0 :=
    fun k hk => by
      obtain ⟨x, hx, hx0⟩ := exists_zero_int_window hc hd hn hm hmn
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      exact ⟨x, hx, hx0⟩
  choose! V hV using hex
  have hG := map_ne_zero (f := algebraMap ℝ ℂ) (scaledPolynomial_ne_zero hc hd n)
  have hinj : Set.InjOn (fun k : ℤ => ((V k : ℝ) : ℂ)) (Finset.Icc (-(m : ℤ)) m) := by
    intro j hj k hk hjk
    have hjk' : V j = V k := Complex.ofReal_injective hjk
    have h1 := (hV j hj).1
    have h2 := (hV k hk).1
    rw [hjk'] at h1
    have a : ((j : ℝ) - k) * π < 1 * π := by linarith [h1.1, h2.2]
    have b : ((k : ℝ) - j) * π < 1 * π := by linarith [h1.2, h2.1]
    have a' : ((j - k : ℤ) : ℝ) < 1 := by push_cast; exact lt_of_mul_lt_mul_right a hπ.le
    have b' : ((k - j : ℤ) : ℝ) < 1 := by push_cast; exact lt_of_mul_lt_mul_right b hπ.le
    have a'' : j - k < 1 := by exact_mod_cast a'
    have b'' : k - j < 1 := by exact_mod_cast b'
    lia
  set T := (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => ((V k : ℝ) : ℂ)
  have hcard : T.card = 2 * m + 1 := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    lia
  have hsub : T.val ≤ ((scaledPolynomial c d n).map (algebraMap ℝ ℂ)).roots.filter
      fun z => ‖z‖ < m * π + π / 2 := by
    rw [Multiset.le_iff_subset T.nodup]
    intro z hz
    have hz' : z ∈ (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => ((V k : ℝ) : ℂ) := hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hx, hx0⟩ := hV k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk' : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hk1, by exact_mod_cast hk2⟩
    refine Multiset.mem_filter.mpr ⟨(mem_roots hG).mpr ?_, ?_⟩
    · rw [IsRoot.def, eval_map_algebraMap, aeval_ofReal, hx0, Complex.ofReal_zero]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      obtain ⟨hl, hu⟩ := abs_le.mp hk'
      constructor <;> nlinarith [hx.1, hx.2]
  have heq := Multiset.eq_of_le_of_card_le hsub (by
    rw [← Multiset.countP_eq_card_filter, countP_roots_scaledPolynomial_norm_lt hc hd hn hm hmn,
      Finset.card_val, hcard])
  have hwT : w ∈ T.val := by
    rw [heq]
    exact Multiset.mem_filter.mpr ⟨(mem_roots hG).mpr (by rwa [IsRoot.def, eval_map_algebraMap]),
      hw⟩
  have hwT' : w ∈ (Finset.Icc (-(m : ℤ)) m).image fun k : ℤ => ((V k : ℝ) : ℂ) := hwT
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hwT'
  exact ⟨V k, rfl⟩

private theorem aeval_scaledPolynomial (c d : ℝ) (n : ℕ) (w : ℂ) :
    aeval w (scaledPolynomial c d n) =
      w * aeval (-w ^ 2 / (rootScale c d : ℂ) ^ 2) (normalizedPolynomial c d n) := by
  rw [scaledPolynomial, map_mul, aeval_X, aeval_comp, map_mul, aeval_C, map_pow, aeval_X,
    Complex.coe_algebraMap]
  have h : ((-(rootScale c d ^ 2)⁻¹ : ℝ) : ℂ) * w ^ 2 = -w ^ 2 / (rootScale c d : ℂ) ^ 2 := by
    push_cast
    ring
  rw [h]

/-- **No small nonreal or positive roots** (RealRooted #2684). On the certified range every
complex root `z` of `Q_n` with `‖z‖ < ((mπ + π/2)/S)²` is real and lies in one of the windows
`rootWindow c d k`, `1 ≤ k ≤ m`, of `normalizedPolynomial_roots_interlace`. -/
theorem exists_mem_rootWindow_of_aeval_eq_zero {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) {z : ℂ}
    (hz : ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2)
    (hz0 : aeval z (normalizedPolynomial c d n) = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ r ∈ rootWindow c d k, z = r := by
  have hπ := Real.pi_pos
  have hS := rootScale_pos hc hd
  have hSc : ((rootScale c d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-((rootScale c d : ℂ) ^ 2) * z) two_pos
  have hzw : z = -w ^ 2 / (rootScale c d : ℂ) ^ 2 := by
    rw [hw]
    field_simp
  have hgw : aeval w (scaledPolynomial c d n) = 0 := by
    rw [aeval_scaledPolynomial, ← hzw, hz0, mul_zero]
  have hwR : ‖w‖ < m * π + π / 2 := by
    have h : ‖w‖ ^ 2 < (m * π + π / 2) ^ 2 := by
      rw [← norm_pow, hw, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hS.le]
      calc rootScale c d ^ 2 * ‖z‖
          < rootScale c d ^ 2 * ((m * π + π / 2) / rootScale c d) ^ 2 :=
            mul_lt_mul_of_pos_left hz (by positivity)
        _ = (m * π + π / 2) ^ 2 := by field_simp
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h
  obtain ⟨x, rfl⟩ := exists_ofReal_eq_of_aeval_scaledPolynomial hc hd hn hm hmn hwR hgw
  have hzr : z = ((-x ^ 2 / rootScale c d ^ 2 : ℝ) : ℂ) := by
    rw [hzw]
    push_cast
    ring
  have hr0 : (normalizedPolynomial c d n).IsRoot (-x ^ 2 / rootScale c d ^ 2) := by
    rw [hzr, aeval_ofReal] at hz0
    exact_mod_cast hz0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [IsRoot.def] at hr0
    simp [eval_zero_normalizedPolynomial hc hd] at hr0
  have hneg : -x ^ 2 / rootScale c d ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hIoo : -x ^ 2 / rootScale c d ^ 2 ∈
      Set.Ioo (-((m * π + π / 2) / rootScale c d) ^ 2) 0 := by
    refine ⟨?_, hneg⟩
    rw [hzr, Complex.norm_real, Real.norm_of_nonpos hneg.le] at hz
    linarith
  obtain ⟨k, hk1, hkm, hk⟩ := exists_mem_rootWindow_of_isRoot hc hd hn hm hmn hIoo hr0
  exact ⟨k, hk1, hkm, _, hk, hzr⟩

private theorem lt_of_mem_rootWindow_of_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {j k : ℕ}
    (hjk : j < k) {x y : ℝ} (hx : x ∈ rootWindow c d k) (hy : y ∈ rootWindow c d j) :
    x < y := by
  have hS := rootScale_pos hc hd
  have hπ := Real.pi_pos
  have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have h0 : 0 ≤ (j * π + π / 2) / rootScale c d := by positivity
  have h1 : (j * π + π / 2) / rootScale c d ≤ (k * π - π / 2) / rootScale c d := by
    gcongr
    nlinarith
  exact (hx.2.trans_le (neg_le_neg (pow_le_pow_left₀ h0 h1 2))).trans hy.1

/-- **Root count** (RealRooted #2684). On the certified range `Q_n` has exactly `m` complex
roots, counted with multiplicity, in the disc `‖z‖ < ((mπ + π/2)/S)²`: the simple window roots
of `normalizedPolynomial_roots_interlace`. -/
theorem countP_roots_normalizedPolynomial_norm_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n m : ℕ} (hn : uniformThreshold c d ≤ n)
    (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n) (hmn : (m + 1) * π ≤ Real.sqrt n) :
    (((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.countP
      fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2) = m := by
  classical
  have hπ := Real.pi_pos
  have hS := rootScale_pos hc hd
  have hex : ∀ k ∈ Finset.Icc 1 m, ∃ r : ℝ, r ∈ rootWindow c d k ∧
      (normalizedPolynomial c d n).IsRoot r ∧
      (normalizedPolynomial c d n).derivative.eval r ≠ 0 ∧
      ∀ r' ∈ rootWindow c d k, (normalizedPolynomial c d n).IsRoot r' → r' = r :=
    fun k hk => by
      obtain ⟨r, -, hr, hr0, hr', huniq, -⟩ := normalizedPolynomial_roots_interlace hc hd hn hm
        hmn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      exact ⟨r, hr, hr0, hr', huniq⟩
  choose! ρ hρ using hex
  have hQc := map_ne_zero (f := algebraMap ℝ ℂ) (normalizedPolynomial_ne_zero hc hd n)
  have hmem : ∀ z, z ∈ ((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.filter
      (fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2) ↔
      ∃ k ∈ Finset.Icc 1 m, ((ρ k : ℝ) : ℂ) = z := by
    intro z
    rw [Multiset.mem_filter, mem_roots hQc, IsRoot.def, eval_map_algebraMap]
    constructor
    · rintro ⟨hz0, hz⟩
      obtain ⟨k, hk1, hkm, r, hr, rfl⟩ :=
        exists_mem_rootWindow_of_aeval_eq_zero hc hd hn hm hmn hz hz0
      have hk : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, hkm⟩
      have hr0 : (normalizedPolynomial c d n).IsRoot r := by
        rw [aeval_ofReal] at hz0
        exact_mod_cast hz0
      exact ⟨k, hk, by rw [(hρ k hk).2.2.2 r hr hr0]⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hr, hr0, -, -⟩ := hρ k hk
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      refine ⟨by rw [aeval_ofReal, hr0.eq_zero, Complex.ofReal_zero], ?_⟩
      have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have hneg : ρ k < 0 := hr.2.trans_le (by rw [neg_nonpos]; positivity)
      have hle : ((k * π + π / 2) / rootScale c d) ^ 2 ≤
          ((m * π + π / 2) / rootScale c d) ^ 2 := by
        gcongr
      rw [Complex.norm_real, Real.norm_of_nonpos hneg.le]
      linarith [hr.1]
  have hnodup : (((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.filter
      fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ ((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.filter
        fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2
    · obtain ⟨k, hk, rfl⟩ := (hmem z).mp hz
      refine (Multiset.count_le_of_le _ (Multiset.filter_le _ _)).trans ?_
      rw [count_roots]
      by_contra! h
      have h' := ((one_lt_rootMultiplicity_iff_isRoot hQc).mp h).2
      rw [derivative_map, IsRoot.def, eval_map_algebraMap, aeval_ofReal,
        Complex.ofReal_eq_zero] at h'
      exact (hρ k hk).2.2.1 h'
    · rw [Multiset.count_eq_zero.mpr hz]
      exact zero_le_one
  have hinj : Set.InjOn (fun k => ((ρ k : ℝ) : ℂ)) (Finset.Icc 1 m) := by
    intro j hj k hk hjk
    have hjk' : ρ j = ρ k := Complex.ofReal_injective hjk
    rcases lt_trichotomy j k with h | h | h
    · exact absurd hjk' (lt_of_mem_rootWindow_of_lt hc hd h (hρ k hk).1 (hρ j hj).1).ne'
    · exact h
    · exact absurd hjk' (lt_of_mem_rootWindow_of_lt hc hd h (hρ j hj).1 (hρ k hk).1).ne
  have heq : ((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.filter
      (fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2) =
      ((Finset.Icc 1 m).image fun k => ((ρ k : ℝ) : ℂ)).val := by
    refine (Multiset.Nodup.ext hnodup (Finset.nodup _)).mpr fun z => ?_
    rw [hmem, Finset.mem_val, Finset.mem_image]
  rw [Multiset.countP_eq_card_filter, heq, Finset.card_val, Finset.card_image_of_injOn hinj,
    Nat.card_Icc, Nat.add_sub_cancel]

/-- **The window roots are the roots of smallest modulus on a square-root range** (RealRooted
#2684). There are `η > 0` and `N`, depending only on `c, d`, such that for `n ≥ N` and
`m ≤ η√n`, `Q_n` has exactly `m` roots (with multiplicity) of modulus below
`((mπ + π/2)/S)²`, and each of them is real and lies in a window `rootWindow c d k`,
`1 ≤ k ≤ m`. Together with `normalizedPolynomial_roots_interlace`, these are the `m` simple
negative roots of `Q_n` nearest zero, and they strictly interlace those of `Q_{n+1}`. -/
theorem exists_sqrt_range_roots_norm_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ η > 0, ∃ N : ℝ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, (m : ℝ) ≤ η * Real.sqrt n →
      (((normalizedPolynomial c d n).map (algebraMap ℝ ℂ)).roots.countP
        fun z => ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2) = m ∧
      ∀ z : ℂ, ‖z‖ < ((m * π + π / 2) / rootScale c d) ^ 2 →
        aeval z (normalizedPolynomial c d n) = 0 →
        ∃ k, 1 ≤ k ∧ k ≤ m ∧ ∃ r ∈ rootWindow c d k, z = r := by
  obtain ⟨η, hη, N, hN⟩ := exists_sqrt_range_admissible hc hd
  refine ⟨η, hη, N, fun n hn m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn m hm
  exact ⟨countP_roots_normalizedPolynomial_norm_lt hc hd h1 h2 h3,
    fun z hz hz0 => exists_mem_rootWindow_of_aeval_eq_zero hc hd h1 h2 h3 hz hz0⟩

end RealRooted.QuadraticLah
