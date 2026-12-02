module

public import RealRooted.ThreeTermRecurrence.QuadraticNumerator
public import RealRooted.ThreeTermRecurrence.OrderTwoLimitZeros
import RealRooted.Mathlib.Analysis.Complex.LimitsOfZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Nonreal limits for quadratic-numerator rows

We apply the existing unique-dominant zero-limit theorem in the coordinate
`y = w + s / w`. The shifted sequence starts with `Q₁` and `Q₂`, retaining
both numerator parameters, as required in issue #2687.
-/

public section

open Polynomial Filter Topology Metric

noncomputable section

namespace RealRooted.QuadraticNumerator

private theorem closed_form (s u v : ℝ) {w : ℂ}
    (hw : w ≠ 0) (hd : w - s / w ≠ 0) (n : ℕ) :
    aeval (w + s / w) (polynomial s u v (n + 1)) =
      (w ^ 2 + u * w + v) / (w - s / w) * w ^ n -
      ((s / w) ^ 2 + u * (s / w) + v) / (w - s / w) * (s / w) ^ n := by
  have h := eq_mul_pow_add_mul_pow_of_two_step
    (fun n => aeval (w + s / w) (polynomial s u v (n + 1)))
    (w + s / w) (-(s : ℂ)) w (s / w)
    (fun n => by simp [polynomial_add_three]; ring) rfl
    (by field_simp [hw]) (sub_ne_zero.mp hd) n
  have hfirst : aeval (w + s / w) (polynomial s u v 2) -
      s / w * aeval (w + s / w) (polynomial s u v 1) = w ^ 2 + u * w + v := by
    simp only [polynomial_one, polynomial_two, map_add, map_sub, map_pow, map_mul,
      aeval_X, aeval_C, Complex.coe_algebraMap]
    field_simp [hw]
    ring
  have hsecond : w * aeval (w + s / w) (polynomial s u v 1) -
      aeval (w + s / w) (polynomial s u v 2) =
        -((s / w) ^ 2 + u * (s / w) + v) := by
    simp only [polynomial_one, polynomial_two, map_add, map_sub, map_pow, map_mul,
      aeval_X, aeval_C, Complex.coe_algebraMap]
    field_simp [hw]
    ring
  simpa only [hfirst, hsecond, neg_div, neg_mul, sub_eq_add_neg] using h

/-- A root of the numerator outside the characteristic circle produces zeros
nearby in the `w` coordinate. -/
theorem isLimitOfZeros_of_numerator_root {s u v : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hsmall : ‖(s : ℂ) / w‖ < ‖w‖)
    (hroot : w ^ 2 + u * w + v = 0) (hv : v ≠ 0) :
    Complex.IsLimitOfZeros
      (fun n z => aeval (z + s / z) (polynomial s u v (n + 1))) w := by
  let A : ℂ → ℂ := fun z => z ^ 2 + u * z + v
  let t : ℂ → ℂ := fun z => s / z
  let d : ℂ → ℂ := fun z => z - t z
  let α : Bool → ℂ → ℂ := fun k z =>
    if k then A z / d z else -A (t z) / d z
  let β : Bool → ℂ → ℂ := fun k z => if k then z else t z
  have hd : d w ≠ 0 := by
    intro h
    have he : w = t w := sub_eq_zero.mp h
    exact (ne_of_lt hsmall) (congrArg norm he).symm
  have ht : AnalyticAt ℂ t w := analyticAt_const.div analyticAt_id hw
  have hA : ∀ z, AnalyticAt ℂ A z := by intro z; dsimp [A]; fun_prop
  have hdA : AnalyticAt ℂ d w := analyticAt_id.sub ht
  have hα : ∀ k ∈ (Finset.univ : Finset Bool), AnalyticAt ℂ (α k) w := by
    intro k _
    cases k with
    | false => exact ((hA (t w)).comp ht).neg.div hdA hd
    | true => exact (hA w).div hdA hd
  have hβ : ∀ k ∈ (Finset.univ : Finset Bool), AnalyticAt ℂ (β k) w := by
    intro k _
    cases k with
    | false => exact ht
    | true => exact analyticAt_id
  have hgerm : ¬∀ᶠ z in 𝓝 w, α true z = 0 := by
    intro hzero
    have hden := hdA.continuousAt.eventually_ne hd
    have hAzero : A =ᶠ[𝓝 w] 0 := by
      filter_upwards [hzero, hden] with z hz hdz
      exact (div_eq_zero_iff.mp hz).resolve_right hdz
    have hAon : AnalyticOnNhd ℂ A Set.univ := fun z _ => hA z
    have hglobal := hAon.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ w) hAzero
    have h := hglobal (Set.mem_univ (0 : ℂ))
    apply hv
    have : (v : ℂ) = 0 := by simpa [A] using h
    exact_mod_cast this
  have hlim := Complex.isLimitOfZeros_finset_unique_dominant
    (Finset.univ : Finset Bool) α β true (by simp) hα hβ hw
    (by intro k _ hk; cases k with
        | false => exact hsmall
        | true => exact False.elim (hk rfl))
    (by simp [α, A, hroot]) hgerm
  have hnear : ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ d z ≠ 0 :=
    (continuousAt_id.eventually_ne hw).and (hdA.continuousAt.eventually_ne hd)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  apply Complex.isLimitOfZeros_of_eventually_zero_imp hρ hlim
  refine Eventually.of_forall fun n z hz he => ?_
  obtain ⟨hz0, hdz⟩ := hball hz
  rw [closed_form s u v hz0 hdz n]
  simp only [Fintype.sum_bool] at he
  change (z ^ 2 + u * z + v) / (z - s / z) * z ^ n +
    -((s / z) ^ 2 + u * (s / z) + v) / (z - s / z) * (s / z) ^ n = 0 at he
  linear_combination he

/-- The zeros in the characteristic coordinate give zeros tending to its
Joukowski image, for the actual unshifted polynomial family. -/
theorem isLimitOfZeros_image_of_numerator_root {s u v : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hsmall : ‖(s : ℂ) / w‖ < ‖w‖)
    (hroot : w ^ 2 + u * w + v = 0) (hv : v ≠ 0) :
    Complex.IsLimitOfZeros (fun n z => aeval z (polynomial s u v n)) (w + s / w) := by
  have hlim := isLimitOfZeros_of_numerator_root hw hsmall hroot hv
  have hcont : ContinuousAt (fun z : ℂ => z + s / z) w :=
    continuousAt_id.add (continuousAt_const.div continuousAt_id hw)
  intro ε hε
  have hnear := hcont.eventually (ball_mem_nhds (w + s / w) hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hshift : ∀ᶠ n in atTop,
      ∃ z ∈ ball (w + s / w) ε, aeval z (polynomial s u v (n + 1)) = 0 := by
    filter_upwards [hlim δ hδ] with n hn
    obtain ⟨z, hz, he⟩ := hn
    exact ⟨z + s / z, hball hz, he⟩
  have he := (tendsto_sub_atTop_nat 1).eventually hshift
  filter_upwards [he, eventually_ge_atTop 1] with n hn hnpos
  simpa only [Nat.sub_add_cancel hnpos] using hn

/-- A nonreal image of an exterior numerator root forces every sufficiently late
row to fail to split. -/
theorem eventually_not_splits_of_numerator_root {s u v : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hsmall : ‖(s : ℂ) / w‖ < ‖w‖)
    (hroot : w ^ 2 + u * w + v = 0) (hv : v ≠ 0)
    (him : (w + s / w).im ≠ 0) :
    ∀ᶠ n in atTop, ¬ (polynomial s u v n).Splits := by
  apply eventually_not_splits_of_nonreal_limit him
    (Eventually.of_forall fun n => (isMonicOfDegree s u v n).monic.ne_zero)
  have hhom : Complex.ofRealHom = algebraMap ℝ ℂ := by ext; rfl
  rw [hhom]
  simpa only [aeval_def, eval₂_eq_eval_map] using
    isLimitOfZeros_image_of_numerator_root hw hsmall hroot hv

/-- The excluded parameter region has a nonreal exterior numerator root, with
image equal to the upper-half-plane limit specified in issue #2687. -/
theorem exists_exterior_numerator_root {s u v : ℝ}
    (hs : 0 < s) (hv : s < v) (hD : u ^ 2 < 4 * v) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖(s : ℂ) / w‖ < ‖w‖ ∧
      w ^ 2 + u * w + v = 0 ∧
      (w + s / w).im > 0 ∧
      w + s / w =
        (-u / 2 * (1 + s / v) : ℝ) +
          ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I := by
  let r := Real.sqrt (4 * v - u ^ 2)
  let w : ℂ := (-u / 2 : ℝ) + (r / 2 : ℝ) * Complex.I
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrsq : r ^ 2 = 4 * v - u ^ 2 := Real.sq_sqrt (by linarith)
  have hvpos : 0 < v := hs.trans hv
  have hre : w.re = -u / 2 := by simp [w]
  have him : w.im = r / 2 := by simp [w]
  have hw : w ≠ 0 := by intro h; have := congrArg Complex.im h; simp [him] at this; linarith
  have hnorm : Complex.normSq w = v := by
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  have hsmall : ‖(s : ℂ) / w‖ < ‖w‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply (div_lt_iff₀ (norm_pos_iff.mpr hw)).2
    rw [← sq, ← Complex.normSq_eq_norm_sq, hnorm]
    exact hv
  have hroot : w ^ 2 + u * w + v = 0 := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, hre, him]
      nlinarith
    · simp [pow_two, Complex.mul_im, hre, him]
      ring
  have hJ : w + s / w =
      (-u / 2 * (1 + s / v) : ℝ) +
        ((r / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.div_re, hnorm, hre]
      field_simp [hvpos.ne']
      ring
    · simp [Complex.div_im, hnorm, him]
      field_simp [hvpos.ne']
      ring
  refine ⟨w, hw, hsmall, hroot, ?_, hJ⟩
  rw [hJ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re]
  exact mul_pos (by positivity) (sub_pos.2 ((div_lt_one hvpos).2 hv))

/-- The upper nonreal limit in the excluded region, with the exact formula
specified in issue #2687. Conjugation gives the lower limit. -/
theorem isLimitOfZeros_upper {s u v : ℝ} (hs : 0 < s) (hv : s < v)
    (hD : u ^ 2 < 4 * v) :
    Complex.IsLimitOfZeros (fun n z => aeval z (polynomial s u v n))
      ((-u / 2 * (1 + s / v) : ℝ) +
        ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨w, hw, hsmall, hroot, _, hJ⟩ := exists_exterior_numerator_root hs hv hD
  rw [← hJ]
  exact isLimitOfZeros_image_of_numerator_root hw hsmall hroot (ne_of_gt (hs.trans hv))

/-- The lower nonreal limit in the excluded region is the conjugate of the upper limit. -/
theorem isLimitOfZeros_lower {s u v : ℝ} (hs : 0 < s) (hv : s < v)
    (hD : u ^ 2 < 4 * v) :
    Complex.IsLimitOfZeros (fun n z => aeval z (polynomial s u v n))
      ((-u / 2 * (1 + s / v) : ℝ) -
        ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I) := by
  let ζ : ℂ := (-u / 2 * (1 + s / v) : ℝ) +
    ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I
  have hζ : starRingEnd ℂ ζ =
      ((-u / 2 * (1 + s / v) : ℝ) -
        ((Real.sqrt (4 * v - u ^ 2) / 2 * (1 - s / v) : ℝ) : ℂ) * Complex.I) := by
    simp [ζ, sub_eq_add_neg, map_ofNat]
  rw [← hζ]
  intro ε hε
  filter_upwards [isLimitOfZeros_upper hs hv hD ε hε] with n hn
  obtain ⟨z, hz, he⟩ := hn
  refine ⟨starRingEnd ℂ z, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj]
    simpa only [Metric.mem_ball, dist_eq_norm, ζ] using hz
  · rw [Polynomial.aeval_conj, he, map_zero]

/-- In the excluded region every sufficiently late row fails to split over the reals. -/
theorem eventually_not_splits {s u v : ℝ} (hs : 0 < s) (hv : s < v)
    (hD : u ^ 2 < 4 * v) :
    ∀ᶠ n in atTop, ¬ (polynomial s u v n).Splits := by
  obtain ⟨w, hw, hsmall, hroot, him, _⟩ := exists_exterior_numerator_root hs hv hD
  exact eventually_not_splits_of_numerator_root hw hsmall hroot
    (ne_of_gt (hs.trans hv)) (ne_of_gt him)

end RealRooted.QuadraticNumerator
