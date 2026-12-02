module

public import RealRooted.MatrixInterlacing.WeightedThreeStateStripInterlacing
public import RealRooted.SimpleRoots
import RealRooted.MatrixInterlacing.WeightedThreeStateStripRoots
import RealRooted.PFPolynomial.Closure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The zero-transition boundary and all normalized strip rows

Coefficientwise closure extends adjacent interlacing to rho zero. The two-mode
characteristic expression excludes common roots on that boundary, giving simple
negative roots throughout the closed half-height strip. Source: RealRooted issue #2089.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Each row coefficient is continuous in the normalized transition weight. -/
theorem weightedStripRow_coeff_continuous (e : ℝ) (n k : ℕ) :
    Continuous (fun rho : ℝ => (weightedStripRow rho e n).coeff k) := by
  induction n using nat_threeStepInduction generalizing k with
  | zero =>
      have h (rho : ℝ) := (weightedStripRow_initial rho e).1
      simpa only [h] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ[X]).coeff k))
  | one =>
      have h (rho : ℝ) := (weightedStripRow_initial rho e).2.1
      simpa only [h] using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ[X]).coeff k))
  | two =>
      have h (rho : ℝ) := (weightedStripRow_initial rho e).2.2
      simpa only [h] using
        (continuous_const : Continuous (fun _ : ℝ => (1 + C (1 - e) * X).coeff k))
  | more n hn hn1 hn2 =>
      have h (rho : ℝ) : weightedStripRow rho e (n + 3) =
          C 3 * weightedStripRow rho e (n + 2) +
            X * weightedStripRow rho e (n + 1) - C 3 * weightedStripRow rho e (n + 1) +
            weightedStripRow rho e n + C (rho - 1) * (X * weightedStripRow rho e n) := by
        rw [weightedStripRow_add_three]
        norm_num only [C_ofNat]
        ring
      cases k with
      | zero => simpa only [weightedStripRow_coeff_zero] using continuous_const
      | succ k =>
          simp only [h, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul]
          exact ((((hn2 (k + 1)).const_mul 3).add (hn1 k)).sub
            ((hn1 (k + 1)).const_mul 3)).add (hn (k + 1)) |>.add
              ((continuous_id.sub continuous_const).mul (hn k))

/-- On the zero-transition boundary, adjacent rows have no common real root.
The two-root characteristic expansion proves this directly, including `e=1/2`. -/
theorem weightedStripRow_no_common_root_zero {e : ℝ} (he : 0 ≤ e)
    (hehalf : e ≤ 1 / 2) (n : ℕ) (x : ℝ)
    (hx : (weightedStripRow 0 e n).IsRoot x) :
    ¬ (weightedStripRow 0 e (n + 1)).IsRoot x := by
  have hxneg := weightedStripRow_root_neg (by norm_num) hehalf n hx
  let s := -x
  let v := Real.sqrt s
  let z : ℂ := 1 + v * Complex.I
  have hs : 0 < s := neg_pos.mpr hxneg
  have hv : 0 < v := Real.sqrt_pos.mpr hs
  have hv2 : v ^ 2 = s := Real.sq_sqrt hs.le
  have hres : ((0 : ℝ) ^ 2 + e * s) / (3 * 0 ^ 2 + s) = e := by
    field_simp [hs.ne']
    ring
  have hB : weightedThreeStateAmplitudeB 0 v e = ((1 - e) / 2 : ℝ) := by
    apply Complex.ext <;> simp [weightedThreeStateAmplitudeB]
  have heval (m : ℕ) : (weightedStripRow 0 e m).eval x =
      e + (1 - e) * (z ^ m).re := by
    have h := weightedStripRow_eval_eq_real_expansion (rho := 0) (e := e) (r := 0)
      hs hv (by simp) (by nlinarith [hv2]) m
    rw [hres, hB] at h
    norm_num only [s, neg_neg, sub_zero, one_pow, mul_one, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, z,
      Complex.ofReal_zero, zero_div, add_zero] at h
    nlinarith [h]
  have hn : n ≠ 0 := by
    intro h
    subst n
    have h0 := (weightedStripRow_initial 0 e).1
    rw [h0] at hx
    simp [Polynomial.IsRoot.def] at hx
  intro hnext
  have hnzero : e + (1 - e) * (z ^ n).re = 0 := (heval n).symm.trans hx
  have hnextzero : e + (1 - e) * (z ^ n * z).re = 0 := by
    rw [← pow_succ]
    exact (heval (n + 1)).symm.trans hnext
  have him : (z ^ n).im = 0 := by
    have hreal : z.re = 1 := by simp [z]
    have himag : z.im = v := by simp [z]
    rw [Complex.mul_re, hreal, himag] at hnextzero
    have hzero : (1 - e) * ((z ^ n).im * v) = 0 := by
      nlinarith [hnzero, hnextzero]
    have hp : (z ^ n).im * v = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by linarith)
    exact (mul_eq_zero.mp hp).resolve_right hv.ne'
  have hre : |(z ^ n).re| ≤ 1 := by
    have hd : 0 < 1 - e := by linarith
    have heq : (z ^ n).re = -e / (1 - e) :=
      (eq_div_iff hd.ne').mpr (by nlinarith [hnzero])
    rw [heq, abs_div, abs_neg, abs_of_nonneg he, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (by linarith)
  have hnorm : ‖z ^ n‖ ≤ 1 := by
    have heq : z ^ n = ((z ^ n).re : ℝ) := by
      apply Complex.ext <;> simp [him]
    rw [heq, Complex.norm_real]
    exact hre
  have hz : 1 < ‖z‖ := by
    have hz2 : ‖z‖ ^ 2 = 1 + s := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, z, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.one_im,
        Complex.mul_im, mul_one]
      nlinarith [hv2]
    nlinarith [norm_nonneg z]
  have hstrict : 1 < ‖z ^ n‖ := by
    rw [norm_pow]
    exact one_lt_pow₀ hz hn
  exact (not_lt_of_ge hnorm) hstrict

/-- Weak adjacent interlacing extends continuously to `rho=0`. -/
theorem weightedStripRow_interl_succ {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    Interl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  rcases hrho.eq_or_lt with hzero | hrho
  · subst rho
    let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hlim : Filter.Tendsto r Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpf (m k : ℕ) : IsPFPolynomial (weightedStripRow (r k) e m) := by
      exact IsPFPolynomial.of_realRooted_nonneg
        (weightedStripRow_hasNonnegCoeffs (hr k).le hehalf m)
        (weightedStripRow_roots_of_pos (hr k) he hehalf m).1
    apply interl_of_pf_coeff_tendsto_of_natDegree_le (N := (n + 1) / 2)
      (hpf n) (hpf (n + 1))
      (fun k => (weightedStripRow_strictInterl_succ_of_pos (hr k) he hehalf n).toInterl)
    · intro k
      rw [weightedStripRow_natDegree (hr k).le hehalf]
      lia
    · intro k
      exact (weightedStripRow_natDegree (hr k).le hehalf (n + 1)).le
    · intro i
      exact (weightedStripRow_coeff_continuous e n i).continuousAt.tendsto.comp hlim
    · intro i
      exact (weightedStripRow_coeff_continuous e (n + 1) i).continuousAt.tendsto.comp hlim
  · exact (weightedStripRow_strictInterl_succ_of_pos hrho he hehalf n).toInterl

/-- All half-height strip rows are real-rooted and consecutive rows interlace. -/
theorem weightedStripRow_strictInterl_succ {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    StrictInterl (weightedStripRow rho e n) (weightedStripRow rho e (n + 1)) := by
  exact (weightedStripRow_interl_succ hrho he hehalf n).toStrictInterl_of_ne
    (weightedStripRow_hasPosLeadingCoeff hrho hehalf n).ne_zero
    (weightedStripRow_hasPosLeadingCoeff hrho hehalf (n + 1)).ne_zero

/-- Adjacent rows in the full half-height strip have no common real root. -/
theorem weightedStripRow_no_common_root {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) (x : ℝ)
    (hx : (weightedStripRow rho e n).IsRoot x) :
    ¬ (weightedStripRow rho e (n + 1)).IsRoot x := by
  rcases hrho.eq_or_lt with hzero | hrho
  · subst rho
    exact weightedStripRow_no_common_root_zero he hehalf n x hx
  · exact weightedStripRow_no_common_root_of_pos hrho hehalf n x hx

/-- Every normalized half-height strip row has simple negative real roots.
Constant rows are included. No phase, sign-grid, or analytic assumption remains. -/
theorem weightedStripRow_roots {rho e : ℝ} (hrho : 0 ≤ rho)
    (he : 0 ≤ e) (hehalf : e ≤ 1 / 2) (n : ℕ) :
    (weightedStripRow rho e n).Splits ∧ HasSimpleRoots (weightedStripRow rho e n) ∧
      (weightedStripRow rho e n).natDegree = n / 2 ∧
      ∀ x ∈ (weightedStripRow rho e n).roots, x < 0 := by
  have hi := weightedStripRow_strictInterl_succ hrho he hehalf n
  have hsimple := hi.hasSimpleRoots_of_no_common_root (by
    intro x h
    exact weightedStripRow_no_common_root hrho he hehalf n x h.1 h.2)
  refine ⟨hi.1.2, hsimple.1, weightedStripRow_natDegree hrho hehalf n, ?_⟩
  intro x hx
  exact weightedStripRow_root_neg hrho hehalf n
    ((Polynomial.mem_roots (weightedStripRow_hasPosLeadingCoeff hrho hehalf n).ne_zero).mp hx)

end RealRooted
