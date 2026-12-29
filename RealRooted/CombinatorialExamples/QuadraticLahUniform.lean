module

public import RealRooted.CombinatorialExamples.QuadraticLahRepresentation
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform root estimates and strict interlacing for the quadratic Lah rows

This file formalizes RealRooted issue #2684, following the paper proof in
RealRooted #2065, comment 7304914414
(<https://github.com/PerAlexandersson/RealRooted/issues/2065#issuecomment-7304914414>).
Write `Y_n = log (U/(1-U))` with `U ~ Beta(n, n)`, `g_n(v) = v Q_n(-v²/S²)` and
`C = uniformConst c d`.

## Main results

* `integral_sq_mul_exp_sqrt_le`: the moment estimate `E[Y_n² e^(K√n |Y_n|)] ≤ M(K)/n`.
* `norm_aeval_scaledPolynomial_sub_sin_le`, `norm_aeval_derivative_sub_cos_le`,
  `norm_aeval_curv_le`: for `n ≥ uniformThreshold c d` and `‖v‖ ≤ L ≤ √n`,
  `‖g_n(v) - sin v‖, ‖g_n'(v) - cos v‖ ≤ C (1+L)² e^|Im v| / n` and
  `‖g_n''(v) + g_n(v)‖ ≤ C (1+L) e^|Im v| / n`.
* `existsUnique_zero_scaledPolynomial`, `exists_zero_succ_lt`,
  `exists_mem_of_zero_scaledPolynomial`: the real zeros of `g_n` on the growing range.
* `normalizedPolynomial_roots_interlace`: the `k`-th negative root window contains exactly one
  simple root of `Q_n` and one of `Q_{n+1}`, they are strictly ordered, and
  `S√(-r_{n,k}) = πk + O((1+k)²/n)`, `3 + r Q_n''/Q_n' = 3/2 + O((1+k)²/n)`.
* `exists_mem_rootWindow_of_isRoot`: these are all roots of `Q_n` in
  `(-((mπ + π/2)/S)², 0)`.
* `exists_sqrt_range_admissible`: the hypotheses hold for all `m ≤ η√n`, `n ≥ N`.

The root statements are proved on the real axis (sign changes on the half-integer grid, Rolle
and the exact curvature recurrence); the Rouché count excluding nonreal roots of small modulus
is in `QuadraticLahRouche`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Polynomial

noncomputable section

namespace RealRooted.QuadraticLah


/-- The elementary bound `y² ≤ e^y + e^(-y) - 2 = 4 sinh² (y/2)`. -/
theorem sq_le_exp_add_exp_neg_sub_two (y : ℝ) : y ^ 2 ≤ Real.exp y + Real.exp (-y) - 2 := by
  have h1 : |y / 2| ≤ |Real.sinh (y / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have h2 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh _)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have ha : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hy : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add, add_halves]
  have hy' : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.sinh_eq] at h2
  rw [hy, hy']
  nlinarith

private theorem integrable_exp_logOdds {n : ℝ} (hn : 0 < n) {s : ℝ} (hs : |s| < n) :
    Integrable (fun u : ℝ => Real.exp (s * Real.log (u / (1 - u)))) (betaMeasure n n) :=
  (integrable_exp_mul_log_beta_iff hn s).mpr hs

private theorem integrable_sq_mul_exp_logOdds {n : ℝ} (hn : 0 < n) {s : ℝ}
    (hs : |s| + 1 < n) :
    Integrable (fun u : ℝ => Real.log (u / (1 - u)) ^ 2 * Real.exp (s * Real.log (u / (1 - u))))
      (betaMeasure n n) := by
  have h1 : |s + 1| < n := (abs_add_le s 1).trans_lt (by simpa using hs)
  have h2 : |s - 1| < n := (abs_sub _ _).trans_lt (by simpa using hs)
  refine ((integrable_exp_logOdds hn h1).add (integrable_exp_logOdds hn h2)).mono'
    ((measurable_logOdds.pow_const 2).mul
      (Real.measurable_exp.comp (measurable_logOdds.const_mul s))).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  set y := Real.log (u / (1 - u))
  have hb := sq_le_exp_add_exp_neg_sub_two y
  have he := Real.exp_pos (s * y)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have e1 : Real.exp ((s + 1) * y) = Real.exp (s * y) * Real.exp y := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp ((s - 1) * y) = Real.exp (s * y) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  simp only [Pi.add_apply]
  rw [e1, e2]
  nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

/-- Second moments with exponential weights for the symmetric beta log odds are
explicit gamma quotients: `E[Y² e^(sY)] ≤ M(s) (4s² + 2n - 2) / ((n + s - 1)(n - s - 1))`. -/
theorem integral_sq_mul_exp_logOdds_le {n : ℝ} (hn : 0 < n) {s : ℝ} (hs : |s| + 1 < n) :
    ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 * Real.exp (s * Real.log (u / (1 - u)))
        ∂betaMeasure n n ≤
      Real.Gamma (n + s) * Real.Gamma (n - s) / Real.Gamma n ^ 2 *
        ((4 * s ^ 2 + 2 * n - 2) / ((n + s - 1) * (n - s - 1))) := by
  have hs' := abs_lt.mp ((le_add_of_nonneg_right zero_le_one).trans_lt hs |>.trans_le le_rfl)
  have hsa := le_abs_self s
  have hsb := neg_abs_le s
  have h1 : |s + 1| < n := (abs_add_le s 1).trans_lt (by simpa using hs)
  have h2 : |s - 1| < n := (abs_sub _ _).trans_lt (by simpa using hs)
  have h0 : |s| < n := by linarith
  have hmono : ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 * Real.exp (s * Real.log (u / (1 - u)))
        ∂betaMeasure n n ≤
      ∫ u : ℝ, (Real.exp ((s + 1) * Real.log (u / (1 - u))) +
        Real.exp ((s - 1) * Real.log (u / (1 - u))) -
        2 * Real.exp (s * Real.log (u / (1 - u)))) ∂betaMeasure n n := by
    refine integral_mono (integrable_sq_mul_exp_logOdds hn hs)
      (((integrable_exp_logOdds hn h1).add (integrable_exp_logOdds hn h2)).sub
        ((integrable_exp_logOdds hn h0).const_mul 2)) fun u => ?_
    set y := Real.log (u / (1 - u))
    have hb := sq_le_exp_add_exp_neg_sub_two y
    have e1 : Real.exp ((s + 1) * y) = Real.exp (s * y) * Real.exp y := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp ((s - 1) * y) = Real.exp (s * y) * Real.exp (-y) := by
      rw [← Real.exp_add]; ring_nf
    simp only
    rw [e1, e2]
    nlinarith [Real.exp_pos (s * y)]
  refine hmono.trans_eq ?_
  have hadd : Integrable (fun u : ℝ => Real.exp ((s + 1) * Real.log (u / (1 - u))) +
      Real.exp ((s - 1) * Real.log (u / (1 - u)))) (betaMeasure n n) :=
    (integrable_exp_logOdds hn h1).add (integrable_exp_logOdds hn h2)
  rw [integral_sub hadd ((integrable_exp_logOdds hn h0).const_mul 2),
    integral_add (integrable_exp_logOdds hn h1) (integrable_exp_logOdds hn h2),
    integral_const_mul, integral_exp_mul_log_beta hn h1, integral_exp_mul_log_beta hn h2,
    integral_exp_mul_log_beta hn h0]
  have hA : 0 < n + s - 1 := by linarith
  have hB : 0 < n - s - 1 := by linarith
  have g1 : Real.Gamma (n + (s + 1)) = (n + s) * (n + s - 1) * Real.Gamma (n + s - 1) := by
    rw [show n + (s + 1) = (n + s) + 1 by ring, Real.Gamma_add_one (by linarith),
      show n + s = (n + s - 1) + 1 by ring, Real.Gamma_add_one hA.ne']
    ring_nf
  have g2 : Real.Gamma (n - (s + 1)) = Real.Gamma (n - s - 1) := by ring_nf
  have g3 : Real.Gamma (n + (s - 1)) = Real.Gamma (n + s - 1) := by ring_nf
  have g4 : Real.Gamma (n - (s - 1)) = (n - s) * (n - s - 1) * Real.Gamma (n - s - 1) := by
    rw [show n - (s - 1) = (n - s) + 1 by ring, Real.Gamma_add_one (by linarith),
      show n - s = (n - s - 1) + 1 by ring, Real.Gamma_add_one hB.ne']
    ring_nf
  have g5 : Real.Gamma (n + s) = (n + s - 1) * Real.Gamma (n + s - 1) := by
    rw [show n + s = (n + s - 1) + 1 by ring, Real.Gamma_add_one hA.ne']
    ring_nf
  have g6 : Real.Gamma (n - s) = (n - s - 1) * Real.Gamma (n - s - 1) := by
    rw [show n - s = (n - s - 1) + 1 by ring, Real.Gamma_add_one hB.ne']
    ring_nf
  rw [g1, g2, g3, g4, g5, g6]
  have hg := (Real.Gamma_pos_of_pos hn).ne'
  field_simp
  ring


private theorem log_Gamma_succ {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) = Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

/-- Log-convexity of `Γ` bounds the symmetric gamma quotient:
`Γ(n+s) Γ(n-s) / Γ(n)² ≤ exp (s (2s+1) / (n-s-1))` for `0 ≤ s < n - 1`. -/
theorem gamma_quotient_le {n s : ℝ} (hs : 0 ≤ s) (hsn : s + 1 < n) :
    Real.Gamma (n + s) * Real.Gamma (n - s) / Real.Gamma n ^ 2 ≤
      Real.exp (s * (2 * s + 1) / (n - s - 1)) := by
  have hn : 0 < n := by linarith
  have hB : 0 < n - s - 1 := by linarith
  have hg := Real.Gamma_pos_of_pos hn
  have hgp := Real.Gamma_pos_of_pos (by linarith : 0 < n + s)
  have hgm := Real.Gamma_pos_of_pos (by linarith : 0 < n - s)
  have hpos : 0 < Real.Gamma (n + s) * Real.Gamma (n - s) / Real.Gamma n ^ 2 := by positivity
  rw [← Real.exp_log hpos, Real.exp_le_exp, Real.log_div (by positivity) (by positivity),
    Real.log_mul hgp.ne' hgm.ne', Real.log_pow]
  rcases hs.eq_or_lt with rfl | hs'
  · simp
    linarith
  have hconv := Real.convexOn_log_Gamma
  have h1 := hconv.slope_mono_adjacent (x := n) (y := n + s) (z := n + s + 1)
    (Set.mem_Ioi.mpr hn) (Set.mem_Ioi.mpr (by linarith)) (by linarith) (by linarith)
  have h2 := hconv.slope_mono_adjacent (x := n - s - 1) (y := n - s) (z := n)
    (Set.mem_Ioi.mpr hB) (Set.mem_Ioi.mpr hn) (by linarith) (by linarith)
  simp only [Function.comp] at h1 h2
  rw [log_Gamma_succ (by linarith : 0 < n + s), show n + s + 1 - (n + s) = 1 by ring,
    div_one, show n + s - n = s by ring, div_le_iff₀ hs'] at h1
  have hstep : Real.log (Real.Gamma (n - s)) - Real.log (Real.Gamma (n - s - 1)) =
      Real.log (n - s - 1) := by
    have := log_Gamma_succ hB
    rwa [show n - s - 1 + 1 = n - s by ring] at this
  rw [hstep, show n - s - (n - s - 1) = 1 by ring, div_one, show n - (n - s) = s by ring,
    le_div_iff₀ hs'] at h2
  have hlog : Real.log (n + s) - Real.log (n - s - 1) ≤ (2 * s + 1) / (n - s - 1) := by
    rw [← Real.log_div (by linarith) hB.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hfinal : s * (Real.log (n + s) - Real.log (n - s - 1)) ≤
      s * (2 * s + 1) / (n - s - 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlog hs
  push_cast
  nlinarith


/-- The explicit constant `8 (4K² + 2) exp (4K² + 2K)` in the weighted moment bound. -/
def momentBound (K : ℝ) : ℝ := 8 * (4 * K ^ 2 + 2) * Real.exp (4 * K ^ 2 + 2 * K)

private theorem sq_mul_exp_abs_le (t y : ℝ) :
    y ^ 2 * Real.exp (t * |y|) ≤ y ^ 2 * Real.exp (t * y) + y ^ 2 * Real.exp (-t * y) := by
  have h1 : Real.exp (t * |y|) ≤ Real.exp (t * y) + Real.exp (-t * y) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-t * y)]
    · rw [abs_of_nonpos hy, show t * -y = -t * y by ring]
      linarith [Real.exp_pos (t * y)]
  nlinarith [sq_nonneg y]

/-- The weight `Y² e^(t|Y|)` is integrable whenever `t + 1 < n`. -/
theorem integrable_sq_mul_exp_abs_logOdds {n t : ℝ} (ht : 0 ≤ t) (htn : t + 1 < n) :
    Integrable (fun u : ℝ => Real.log (u / (1 - u)) ^ 2 *
      Real.exp (t * |Real.log (u / (1 - u))|)) (betaMeasure n n) := by
  have hn0 : 0 < n := by linarith
  have ip := integrable_sq_mul_exp_logOdds hn0 (s := t) (by rw [abs_of_nonneg ht]; exact htn)
  have im := integrable_sq_mul_exp_logOdds hn0 (s := -t)
    (by rw [abs_neg, abs_of_nonneg ht]; exact htn)
  exact (ip.add im).mono' ((measurable_logOdds.pow_const 2).mul (Real.measurable_exp.comp
    ((continuous_abs.measurable.comp measurable_logOdds).const_mul t))).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact sq_mul_exp_abs_le t _)

/-- Weighted second moments of symmetric beta log odds:
`E[Y² e^(t|Y|)] ≤ 8 exp(2t(2t+1)/n) (4t² + 2n) / n²` whenever `2(t+1) ≤ n`. -/
theorem integral_sq_mul_exp_abs_logOdds_le {n t : ℝ} (ht : 0 ≤ t) (hn : 2 * (t + 1) ≤ n) :
    ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 * Real.exp (t * |Real.log (u / (1 - u))|)
        ∂betaMeasure n n ≤
      8 * Real.exp (2 * t * (2 * t + 1) / n) * (4 * t ^ 2 + 2 * n) / n ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hp : |t| + 1 < n := by rw [abs_of_nonneg ht]; linarith
  have hm : |-t| + 1 < n := by rw [abs_neg, abs_of_nonneg ht]; linarith
  have ip := integrable_sq_mul_exp_logOdds hn0 hp
  have im := integrable_sq_mul_exp_logOdds hn0 hm
  have hpt : ∀ u : ℝ, Real.log (u / (1 - u)) ^ 2 * Real.exp (t * |Real.log (u / (1 - u))|) ≤
      Real.log (u / (1 - u)) ^ 2 * Real.exp (t * Real.log (u / (1 - u))) +
        Real.log (u / (1 - u)) ^ 2 * Real.exp (-t * Real.log (u / (1 - u))) := by
    intro u
    set y := Real.log (u / (1 - u))
    have h1 : Real.exp (t * |y|) ≤ Real.exp (t * y) + Real.exp (-t * y) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
        linarith [Real.exp_pos (-t * y)]
      · rw [abs_of_nonpos hy, show t * -y = -t * y by ring]
        linarith [Real.exp_pos (t * y)]
    nlinarith [sq_nonneg y]
  have hint : Integrable (fun u : ℝ => Real.log (u / (1 - u)) ^ 2 *
      Real.exp (t * |Real.log (u / (1 - u))|)) (betaMeasure n n) :=
    (ip.add im).mono' ((measurable_logOdds.pow_const 2).mul (Real.measurable_exp.comp
      ((continuous_abs.measurable.comp measurable_logOdds).const_mul t))).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt u)
  have hadd : Integrable (fun u : ℝ =>
      Real.log (u / (1 - u)) ^ 2 * Real.exp (t * Real.log (u / (1 - u))) +
        Real.log (u / (1 - u)) ^ 2 * Real.exp (-t * Real.log (u / (1 - u))))
      (betaMeasure n n) := ip.add im
  refine (integral_mono hint hadd hpt).trans ?_
  rw [integral_add ip im]
  have b1 := integral_sq_mul_exp_logOdds_le hn0 hp
  have b2 := integral_sq_mul_exp_logOdds_le hn0 hm
  have hM := gamma_quotient_le ht (by linarith : t + 1 < n)
  have hA : n / 2 ≤ n + t - 1 := by linarith
  have hB : n / 2 ≤ n - t - 1 := by linarith
  have hM' : Real.Gamma (n + t) * Real.Gamma (n - t) / Real.Gamma n ^ 2 ≤
      Real.exp (2 * t * (2 * t + 1) / n) := by
    refine hM.trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ (by linarith) hn0]
    nlinarith
  have hfrac : (4 * t ^ 2 + 2 * n - 2) / ((n + t - 1) * (n - t - 1)) ≤
      4 * (4 * t ^ 2 + 2 * n) / n ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    have hprod : n ^ 2 / 4 ≤ (n + t - 1) * (n - t - 1) := by nlinarith
    nlinarith
  have hMpos : 0 ≤ Real.Gamma (n + t) * Real.Gamma (n - t) / Real.Gamma n ^ 2 := by
    have := Real.Gamma_pos_of_pos (by linarith : 0 < n + t)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < n - t)
    positivity
  have hfpos : 0 ≤ (4 * t ^ 2 + 2 * n - 2) / ((n + t - 1) * (n - t - 1)) := by
    apply div_nonneg <;> nlinarith
  rw [show n + -t = n - t by ring, show n - -t = n + t by ring, mul_comm (Real.Gamma (n - t)),
    show (-t) ^ 2 = t ^ 2 by ring, show n - t - 1 = n + -t - 1 by ring,
    show n + t - 1 = n - -t - 1 by ring] at b2
  rw [show n + -t - 1 = n - t - 1 by ring, show n - -t - 1 = n + t - 1 by ring,
    mul_comm (n - t - 1)] at b2
  have key := mul_le_mul hM' hfrac hfpos (Real.exp_pos _).le
  have hfin : 2 * (Real.exp (2 * t * (2 * t + 1) / n) * (4 * (4 * t ^ 2 + 2 * n) / n ^ 2)) =
      8 * Real.exp (2 * t * (2 * t + 1) / n) * (4 * t ^ 2 + 2 * n) / n ^ 2 := by ring
  linarith

/-- The uniform moment estimate (RealRooted #2065, comment 7304914414, equation (3)):
`E[Y_n² e^(K √n |Y_n|)] ≤ momentBound K / n` once `2 (K √n + 1) ≤ n`. -/
theorem integral_sq_mul_exp_sqrt_le {n K : ℝ} (hK : 0 ≤ K) (hn1 : 1 ≤ n)
    (hn : 2 * (K * Real.sqrt n + 1) ≤ n) :
    ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 *
        Real.exp (K * Real.sqrt n * |Real.log (u / (1 - u))|) ∂betaMeasure n n ≤
      momentBound K / n := by
  have hn0 : 0 < n := by linarith
  have hs := Real.sqrt_nonneg n
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsq := Real.sq_sqrt hn0.le
  refine (integral_sq_mul_exp_abs_logOdds_le (by positivity) hn).trans ?_
  have hexp : 2 * (K * Real.sqrt n) * (2 * (K * Real.sqrt n) + 1) / n ≤ 4 * K ^ 2 + 2 * K := by
    rw [div_le_iff₀ hn0]
    nlinarith [mul_nonneg hK hs]
  have h4 : (4 * (K * Real.sqrt n) ^ 2 + 2 * n) / n ^ 2 = (4 * K ^ 2 + 2) / n := by
    rw [mul_pow, hsq]
    field_simp
  calc 8 * Real.exp (2 * (K * Real.sqrt n) * (2 * (K * Real.sqrt n) + 1) / n) *
        (4 * (K * Real.sqrt n) ^ 2 + 2 * n) / n ^ 2 =
        8 * Real.exp (2 * (K * Real.sqrt n) * (2 * (K * Real.sqrt n) + 1) / n) *
          ((4 * (K * Real.sqrt n) ^ 2 + 2 * n) / n ^ 2) := by ring
    _ ≤ 8 * Real.exp (4 * K ^ 2 + 2 * K) * ((4 * K ^ 2 + 2) / n) := by
        rw [h4]
        gcongr
    _ = momentBound K / n := by
        rw [momentBound]
        ring

/-- The variance bound `E[Y_n²] ≤ 2 / (n - 1)`. -/
theorem integral_sq_logOdds_le {n : ℝ} (hn : 1 < n) :
    ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 ∂betaMeasure n n ≤ 2 / (n - 1) := by
  have h := integral_sq_mul_exp_logOdds_le (s := 0) (by linarith) (by simpa using hn)
  simp only [zero_mul, Real.exp_zero, mul_one, add_zero, sub_zero] at h
  refine h.trans_eq ?_
  have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < n)).ne'
  have h1 : n - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The cosine normalization is close to one: `1 - κ² / (n - 1) ≤ E cos (κ Y_n)`. -/
theorem one_sub_le_integral_cos_logOdds {n : ℝ} (hn : 1 < n) (κ : ℝ) :
    1 - κ ^ 2 / (n - 1) ≤ ∫ u : ℝ, Real.cos (κ * Real.log (u / (1 - u))) ∂betaMeasure n n := by
  have hn0 : 0 < n := by linarith
  have := isProbabilityMeasureBeta hn0 hn0
  have hsq : Integrable (fun u : ℝ => Real.log (u / (1 - u)) ^ 2) (betaMeasure n n) := by
    simpa using integrable_sq_mul_exp_logOdds (s := 0) hn0 (by simpa using hn)
  have hcos : Integrable (fun u : ℝ => Real.cos (κ * Real.log (u / (1 - u))))
      (betaMeasure n n) :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp (measurable_logOdds.const_mul κ)).aestronglyMeasurable
      (ae_of_all _ fun u => by simpa using Real.abs_cos_le_one _)
  have hsub : Integrable (fun u : ℝ => 1 - κ ^ 2 / 2 * Real.log (u / (1 - u)) ^ 2)
      (betaMeasure n n) := (integrable_const 1).sub (hsq.const_mul (κ ^ 2 / 2))
  have hmono := integral_mono hsub hcos
    fun u => by
      have := Real.one_sub_sq_div_two_le_cos (x := κ * Real.log (u / (1 - u)))
      simp only
      nlinarith
  rw [integral_sub (integrable_const 1) (hsq.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul] at hmono
  have hv := integral_sq_logOdds_le hn
  have hk : κ ^ 2 / 2 * ∫ u : ℝ, Real.log (u / (1 - u)) ^ 2 ∂betaMeasure n n ≤
      κ ^ 2 / 2 * (2 / (n - 1)) := mul_le_mul_of_nonneg_left hv (by positivity)
  have : κ ^ 2 / 2 * (2 / (n - 1)) = κ ^ 2 / (n - 1) := by
    field_simp
  linarith


/-! ### Elementary complex bounds -/

private theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h := (norm_sinh_le_cosh_re (z * Complex.I)).trans (cosh_le_exp_abs _)
  rwa [Complex.sinh_mul_I, norm_mul, Complex.norm_I, mul_one, Complex.mul_I_re, abs_neg] at h

private theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h := (norm_cosh_le_cosh_re (z * Complex.I)).trans (cosh_le_exp_abs _)
  rwa [Complex.cosh_mul_I, Complex.mul_I_re, abs_neg] at h

private theorem abs_im_mul_ofReal_le (v : ℂ) {t : ℝ} (ht : |t| ≤ 1) :
    |(v * t).im| ≤ |v.im| := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ht

private theorem hasDerivAt_mul_ofReal (v : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => v * (t : ℂ)) v t := by
  simpa using ((hasDerivAt_id t).ofReal_comp).const_mul v

private theorem norm_sin_sub_sin_mul_le (v : ℂ) {a : ℝ} (ha : |a| ≤ 1) :
    ‖Complex.sin (v * a) - Complex.sin v‖ ≤ ‖v‖ * (1 - a) * Real.exp |v.im| := by
  have hab : a ≤ 1 := (le_abs_self a).trans ha
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => Complex.sin (v * t))
    (f' := fun t => Complex.cos (v * t) * v) (C := ‖v‖ * Real.exp |v.im|) (a := a) (b := 1)
    (fun t _ => ((Complex.hasDerivAt_sin _).comp t
      (hasDerivAt_mul_ofReal v t)).hasDerivWithinAt)
    (fun t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le a], ht.2.le⟩
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_cos_le_exp_abs_im _).trans
        (Real.exp_le_exp.mpr (abs_im_mul_ofReal_le v ht'))) (norm_nonneg _)) 1
    ⟨hab, le_rfl⟩
  rw [norm_sub_rev] at h
  simpa [mul_comm, mul_assoc, mul_left_comm] using h

private theorem norm_cos_sub_cos_mul_le (v : ℂ) {a : ℝ} (ha : |a| ≤ 1) :
    ‖Complex.cos (v * a) - Complex.cos v‖ ≤ ‖v‖ * (1 - a) * Real.exp |v.im| := by
  have hab : a ≤ 1 := (le_abs_self a).trans ha
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => Complex.cos (v * t))
    (f' := fun t => -Complex.sin (v * t) * v) (C := ‖v‖ * Real.exp |v.im|) (a := a) (b := 1)
    (fun t _ => ((Complex.hasDerivAt_cos _).comp t
      (hasDerivAt_mul_ofReal v t)).hasDerivWithinAt)
    (fun t ht => by
      have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, neg_abs_le a], ht.2.le⟩
      rw [norm_mul, norm_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_sin_le_exp_abs_im _).trans
        (Real.exp_le_exp.mpr (abs_im_mul_ofReal_le v ht'))) (norm_nonneg _)) 1
    ⟨hab, le_rfl⟩
  rw [norm_sub_rev] at h
  simpa [mul_comm, mul_assoc, mul_left_comm] using h

private theorem norm_sinh_le_mul_exp (z : ℂ) : ‖Complex.sinh z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => Complex.sinh (z * t))
    (f' := fun t => Complex.cosh (z * t) * z) (C := ‖z‖ * Real.exp ‖z‖) (a := 0) (b := 1)
    (fun t _ => ((Complex.hasDerivAt_sinh _).comp t
      (hasDerivAt_mul_ofReal z t)).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ((norm_cosh_le_exp _).trans
        (Real.exp_le_exp.mpr ?_)) (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le) 1 ⟨zero_le_one, le_rfl⟩
  simpa using h

private theorem norm_cosh_sub_one_le (z : ℂ) : ‖Complex.cosh z - 1‖ ≤ ‖z‖ ^ 2 * Real.exp ‖z‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => Complex.cosh (z * t))
    (f' := fun t => Complex.sinh (z * t) * z) (C := ‖z‖ ^ 2 * Real.exp ‖z‖) (a := 0) (b := 1)
    (fun t _ => ((Complex.hasDerivAt_cosh _).comp t
      (hasDerivAt_mul_ofReal z t)).hasDerivWithinAt)
    (fun t ht => by
      have hzt : ‖z * (t : ℂ)‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_right (norm_nonneg _) ht.2.le
      rw [norm_mul]
      calc ‖Complex.sinh (z * t)‖ * ‖z‖ ≤ (‖z‖ * Real.exp ‖z‖) * ‖z‖ := by
            gcongr
            exact (norm_sinh_le_mul_exp _).trans (by gcongr)
        _ = ‖z‖ ^ 2 * Real.exp ‖z‖ := by ring) 1 ⟨zero_le_one, le_rfl⟩
  simpa using h


/-! ### Pointwise kernel estimates -/

/-- The constant `4 (p² + 1) τ²` of the pointwise kernel estimates. -/
def kernelConst (c d : ℝ) : ℝ := 4 * (kernelCoth c d ^ 2 + 1) * kernelRate c d ^ 2

/-- The kernel frequency `τ = √(d/c) / 2` is positive. -/
theorem kernelRate_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : 0 < kernelRate c d :=
  div_pos (Real.sqrt_pos.mpr (div_pos hd hc)) two_pos

private theorem abs_sin_kernel_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (y : ℝ) :
    |Real.sin (kernelRate c d * y)| ≤ kernelRate c d * |y| := by
  refine Real.abs_sin_le_abs.trans_eq ?_
  rw [abs_mul, abs_of_pos (kernelRate_pos hc hd)]

private theorem one_sub_cos_kernel_le (c d y : ℝ) :
    1 - Real.cos (kernelRate c d * y) ≤ kernelRate c d ^ 2 * y ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := kernelRate c d * y)
  rw [mul_pow] at this
  linarith

private theorem hyp_bounds {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {v : ℂ} {L : ℝ}
    (hL : ‖v‖ ≤ L) (y : ℝ) :
    ‖Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y))‖ ≤
        Real.exp (kernelCoth c d * kernelRate c d * L * |y|) ∧
      ‖Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y))‖ ≤
        kernelCoth c d * kernelRate c d * L * |y| *
          Real.exp (kernelCoth c d * kernelRate c d * L * |y|) ∧
      ‖Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) - 1‖ ≤
        (kernelCoth c d * kernelRate c d * L * |y|) ^ 2 *
          Real.exp (kernelCoth c d * kernelRate c d * L * |y|) := by
  have hp := kernelCoth_pos hc hd
  have hτ := kernelRate_pos hc hd
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hL
  have hz : ‖(kernelCoth c d : ℂ) * v * Real.sin (kernelRate c d * y)‖ ≤
      kernelCoth c d * kernelRate c d * L * |y| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hp]
    have := abs_sin_kernel_le hc hd y
    calc kernelCoth c d * ‖v‖ * |Real.sin (kernelRate c d * y)| ≤
        kernelCoth c d * L * (kernelRate c d * |y|) := by gcongr
      _ = _ := by ring
  have hz0 := norm_nonneg ((kernelCoth c d : ℂ) * v * Real.sin (kernelRate c d * y))
  refine ⟨(norm_cosh_le_exp _).trans (Real.exp_le_exp.mpr hz),
    (norm_sinh_le_mul_exp _).trans (by gcongr), (norm_cosh_sub_one_le _).trans (by gcongr)⟩

private theorem trig_bound_mul (v : ℂ) (k : ℝ) :
    ‖Complex.sin (v * Real.cos k)‖ ≤ Real.exp |v.im| ∧
      ‖Complex.cos (v * Real.cos k)‖ ≤ Real.exp |v.im| := by
  have h := abs_im_mul_ofReal_le v (Real.abs_cos_le_one k)
  exact ⟨(norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr h),
    (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr h)⟩

/-- Pointwise kernel estimate behind equation (4): for `‖v‖ ≤ L`,
`‖Ψ(v,y) - sin v‖ ≤ C (1+L)² y² e^|Im v| e^(pτL|y|)`. -/
theorem norm_betaKernel_sub_sin_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {v : ℂ} {L : ℝ}
    (hL : ‖v‖ ≤ L) (y : ℝ) :
    ‖betaKernel c d v y - Complex.sin v‖ ≤ kernelConst c d * (1 + L) ^ 2 * y ^ 2 *
      (Real.exp |v.im| * Real.exp (kernelCoth c d * kernelRate c d * L * |y|)) := by
  have hp := kernelCoth_pos hc hd
  have hτ := kernelRate_pos hc hd
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hL
  obtain ⟨hC, hS, hC1⟩ := hyp_bounds hc hd hL y
  obtain ⟨hsn, hcs⟩ := trig_bound_mul v (kernelRate c d * y)
  have hsv : ‖Complex.sin v‖ ≤ Real.exp |v.im| := norm_sin_le_exp_abs_im v
  have hβ := abs_sin_kernel_le hc hd y
  have hα := one_sub_cos_kernel_le c d y
  have hα1 := Real.cos_le_one (kernelRate c d * y)
  have hdiff := norm_sin_sub_sin_mul_le v (Real.abs_cos_le_one (kernelRate c d * y))
  set α := Real.cos (kernelRate c d * y)
  set β := Real.sin (kernelRate c d * y)
  set p := kernelCoth c d
  set τ := kernelRate c d
  set E := Real.exp |v.im|
  set G := Real.exp (p * τ * L * |y|)
  set C := Complex.cosh (p * v * β)
  set S := Complex.sinh (p * v * β)
  have hE := Real.exp_pos |v.im|
  have hG := Real.exp_pos (p * τ * L * |y|)
  have hy2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
  have hid : betaKernel c d v y - Complex.sin v =
      ((α - 1 : ℝ) : ℂ) * Complex.sin (v * α) * C + (Complex.sin (v * α) - Complex.sin v) * C +
        Complex.sin v * (C - 1) - ((p⁻¹ * β : ℝ) : ℂ) * Complex.cos (v * α) * S := by
    simp only [betaKernel, C, S, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_one]
    ring
  have t1 : ‖((α - 1 : ℝ) : ℂ) * Complex.sin (v * α) * C‖ ≤ 1 / 2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    calc -(α - 1) * ‖Complex.sin (v * α)‖ * ‖C‖ ≤ (τ ^ 2 * y ^ 2 / 2) * E * G := by
          gcongr
          linarith
      _ = _ := by ring
  have t2 : ‖(Complex.sin (v * α) - Complex.sin v) * C‖ ≤ L / 2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul]
    calc ‖Complex.sin (v * α) - Complex.sin v‖ * ‖C‖ ≤ (L * (τ ^ 2 * y ^ 2 / 2) * E) * G := by
          gcongr
          refine hdiff.trans ?_
          gcongr
      _ = _ := by ring
  have t3 : ‖Complex.sin v * (C - 1)‖ ≤ p ^ 2 * L ^ 2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul]
    calc ‖Complex.sin v‖ * ‖C - 1‖ ≤ E * ((p * τ * L * |y|) ^ 2 * G) := by gcongr
      _ = p ^ 2 * L ^ 2 * (τ ^ 2 * (|y| * |y|) * (E * G)) := by ring
      _ = _ := by rw [hy2]
  have t4 : ‖((p⁻¹ * β : ℝ) : ℂ) * Complex.cos (v * α) * S‖ ≤ L * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hp)]
    calc p⁻¹ * |β| * ‖Complex.cos (v * α)‖ * ‖S‖ ≤
        p⁻¹ * (τ * |y|) * E * (p * τ * L * |y| * G) := by gcongr
      _ = (p⁻¹ * p) * L * (τ ^ 2 * (|y| * |y|) * (E * G)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp.ne', hy2, one_mul]
  have hW : 0 ≤ τ ^ 2 * y ^ 2 * (E * G) := by positivity
  rw [hid]
  calc _ ≤ ‖((α - 1 : ℝ) : ℂ) * Complex.sin (v * α) * C‖ +
        ‖(Complex.sin (v * α) - Complex.sin v) * C‖ + ‖Complex.sin v * (C - 1)‖ +
        ‖((p⁻¹ * β : ℝ) : ℂ) * Complex.cos (v * α) * S‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (1 / 2 + L / 2 + p ^ 2 * L ^ 2 + L) * (τ ^ 2 * y ^ 2 * (E * G)) := by
        linarith
    _ ≤ (4 * (p ^ 2 + 1) * (1 + L) ^ 2) * (τ ^ 2 * y ^ 2 * (E * G)) := by
        gcongr
        nlinarith
    _ = _ := by
        simp only [kernelConst, p, τ]
        ring


/-- Pointwise kernel estimate for the derivative: for `‖v‖ ≤ L`,
`‖∂_v Ψ(v,y) - cos v‖ ≤ C (1+L)² y² e^|Im v| e^(pτL|y|)`. -/
theorem norm_betaKernelDeriv_sub_cos_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {v : ℂ} {L : ℝ}
    (hL : ‖v‖ ≤ L) (y : ℝ) :
    ‖betaKernelDeriv c d v y - Complex.cos v‖ ≤ kernelConst c d * (1 + L) ^ 2 * y ^ 2 *
      (Real.exp |v.im| * Real.exp (kernelCoth c d * kernelRate c d * L * |y|)) := by
  have hp := kernelCoth_pos hc hd
  have hτ := kernelRate_pos hc hd
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hL
  obtain ⟨hC, hS, hC1⟩ := hyp_bounds hc hd hL y
  obtain ⟨hsn, hcs⟩ := trig_bound_mul v (kernelRate c d * y)
  have hcv : ‖Complex.cos v‖ ≤ Real.exp |v.im| := norm_cos_le_exp_abs_im v
  have hβ := abs_sin_kernel_le hc hd y
  have hα := one_sub_cos_kernel_le c d y
  have hα1 := Real.abs_cos_le_one (kernelRate c d * y)
  have hab := Real.cos_sq_add_sin_sq (kernelRate c d * y)
  have hdiff := norm_cos_sub_cos_mul_le v (Real.abs_cos_le_one (kernelRate c d * y))
  have hid : betaKernelDeriv c d v y - Complex.cos v =
      (((Real.cos (kernelRate c d * y) ^ 2 - Real.sin (kernelRate c d * y) ^ 2) - 1 : ℝ) : ℂ) *
          Complex.cos (v * Real.cos (kernelRate c d * y)) *
          Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
        (Complex.cos (v * Real.cos (kernelRate c d * y)) - Complex.cos v) *
          Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
        Complex.cos v * (Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) - 1) +
        (((kernelCoth c d + (kernelCoth c d)⁻¹) * Real.cos (kernelRate c d * y) *
          Real.sin (kernelRate c d * y) : ℝ) : ℂ) *
          Complex.sin (v * Real.cos (kernelRate c d * y)) *
          Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) := by
    simp only [betaKernelDeriv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_inv, Complex.ofReal_one, Complex.ofReal_pow]
    ring
  set α := Real.cos (kernelRate c d * y)
  set β := Real.sin (kernelRate c d * y)
  set p := kernelCoth c d
  set τ := kernelRate c d
  set E := Real.exp |v.im|
  set G := Real.exp (p * τ * L * |y|)
  set C := Complex.cosh (p * v * β)
  set S := Complex.sinh (p * v * β)
  have hE := Real.exp_pos |v.im|
  have hG := Real.exp_pos (p * τ * L * |y|)
  have hy2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
  have hβ2 : β ^ 2 ≤ τ ^ 2 * y ^ 2 := by
    rw [← sq_abs β, ← hy2]
    nlinarith [abs_nonneg β]
  have h1α : 0 ≤ 1 - α := by linarith [(abs_le.mp hα1).2]
  have t1 : ‖(((α ^ 2 - β ^ 2) - 1 : ℝ) : ℂ) * Complex.cos (v * α) * C‖ ≤
      2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show α ^ 2 - β ^ 2 - 1 = -(2 * β ^ 2) by linarith, abs_neg,
      abs_of_nonneg (by positivity)]
    calc 2 * β ^ 2 * ‖Complex.cos (v * α)‖ * ‖C‖ ≤ (2 * (τ ^ 2 * y ^ 2)) * E * G := by gcongr
      _ = _ := by ring
  have t2 : ‖(Complex.cos (v * α) - Complex.cos v) * C‖ ≤ L / 2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul]
    calc ‖Complex.cos (v * α) - Complex.cos v‖ * ‖C‖ ≤ (L * (τ ^ 2 * y ^ 2 / 2) * E) * G := by
          gcongr
          refine hdiff.trans ?_
          gcongr
      _ = _ := by ring
  have t3 : ‖Complex.cos v * (C - 1)‖ ≤ p ^ 2 * L ^ 2 * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul]
    calc ‖Complex.cos v‖ * ‖C - 1‖ ≤ E * ((p * τ * L * |y|) ^ 2 * G) := by gcongr
      _ = p ^ 2 * L ^ 2 * (τ ^ 2 * (|y| * |y|) * (E * G)) := by ring
      _ = _ := by rw [hy2]
  have t4 : ‖(((p + p⁻¹) * α * β : ℝ) : ℂ) * Complex.sin (v * α) * S‖ ≤
      (p ^ 2 + 1) * L * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < p + p⁻¹)]
    calc (p + p⁻¹) * |α| * |β| * ‖Complex.sin (v * α)‖ * ‖S‖ ≤
        (p + p⁻¹) * 1 * (τ * |y|) * E * (p * τ * L * |y| * G) := by gcongr
      _ = (p * p + p⁻¹ * p) * L * (τ ^ 2 * (|y| * |y|) * (E * G)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp.ne', hy2]; ring
  have hW : 0 ≤ τ ^ 2 * y ^ 2 * (E * G) := by positivity
  rw [hid]
  calc _ ≤ ‖(((α ^ 2 - β ^ 2) - 1 : ℝ) : ℂ) * Complex.cos (v * α) * C‖ +
        ‖(Complex.cos (v * α) - Complex.cos v) * C‖ + ‖Complex.cos v * (C - 1)‖ +
        ‖(((p + p⁻¹) * α * β : ℝ) : ℂ) * Complex.sin (v * α) * S‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (2 + L / 2 + p ^ 2 * L ^ 2 + (p ^ 2 + 1) * L) * (τ ^ 2 * y ^ 2 * (E * G)) := by
        linarith
    _ ≤ (4 * (p ^ 2 + 1) * (1 + L) ^ 2) * (τ ^ 2 * y ^ 2 * (E * G)) := by
        gcongr
        nlinarith
    _ = _ := by
        simp only [kernelConst, p, τ]
        ring

/-- Pointwise curvature-kernel estimate behind equation (5): for `‖v‖ ≤ L`,
`‖(∂²_v + 1) Ψ(v,y)‖ ≤ C (1+L) y² e^|Im v| e^(pτL|y|)`, with only one power of `1 + L`. -/
theorem norm_betaKernelCurv_le_mul_sq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {v : ℂ} {L : ℝ}
    (hL : ‖v‖ ≤ L) (y : ℝ) :
    ‖betaKernelCurv c d v y‖ ≤ kernelConst c d * (1 + L) * y ^ 2 *
      (Real.exp |v.im| * Real.exp (kernelCoth c d * kernelRate c d * L * |y|)) := by
  have hp := kernelCoth_pos hc hd
  have hτ := kernelRate_pos hc hd
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hL
  obtain ⟨hC, hS, -⟩ := hyp_bounds hc hd hL y
  obtain ⟨hsn, hcs⟩ := trig_bound_mul v (kernelRate c d * y)
  have hβ := abs_sin_kernel_le hc hd y
  have hα1 := Real.abs_cos_le_one (kernelRate c d * y)
  have hab := Real.cos_sq_add_sin_sq (kernelRate c d * y)
  have hid : betaKernelCurv c d v y =
      (((kernelCoth c d ^ 2 + 3) * Real.cos (kernelRate c d * y) *
        Real.sin (kernelRate c d * y) ^ 2 : ℝ) : ℂ) *
          Complex.sin (v * Real.cos (kernelRate c d * y)) *
          Complex.cosh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) +
        ((Real.sin (kernelRate c d * y) * (2 * kernelCoth c d * Real.cos (kernelRate c d * y) ^ 2 -
          (kernelCoth c d + (kernelCoth c d)⁻¹) * Real.sin (kernelRate c d * y) ^ 2) : ℝ) : ℂ) *
          Complex.cos (v * Real.cos (kernelRate c d * y)) *
          Complex.sinh (kernelCoth c d * v * Real.sin (kernelRate c d * y)) := by
    simp only [betaKernelCurv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat]
  set α := Real.cos (kernelRate c d * y)
  set β := Real.sin (kernelRate c d * y)
  set p := kernelCoth c d
  set τ := kernelRate c d
  set E := Real.exp |v.im|
  set G := Real.exp (p * τ * L * |y|)
  set C := Complex.cosh (p * v * β)
  set S := Complex.sinh (p * v * β)
  have hE := Real.exp_pos |v.im|
  have hG := Real.exp_pos (p * τ * L * |y|)
  have hy2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
  have hβ2 : β ^ 2 ≤ τ ^ 2 * y ^ 2 := by
    rw [← sq_abs β, ← hy2]
    nlinarith [abs_nonneg β]
  have hα2 : α ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
  have hb1 : β ^ 2 ≤ 1 := by nlinarith [sq_nonneg α]
  have t1 : ‖(((p ^ 2 + 3) * α * β ^ 2 : ℝ) : ℂ) * Complex.sin (v * α) * C‖ ≤
      (p ^ 2 + 3) * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < p ^ 2 + 3), abs_sq]
    calc (p ^ 2 + 3) * |α| * β ^ 2 * ‖Complex.sin (v * α)‖ * ‖C‖ ≤
        (p ^ 2 + 3) * 1 * (τ ^ 2 * y ^ 2) * E * G := by gcongr
      _ = _ := by ring
  have hin : |2 * p * α ^ 2 - (p + p⁻¹) * β ^ 2| ≤ 3 * p + p⁻¹ := by
    have e1 := mul_le_mul_of_nonneg_left hα2 (by positivity : (0 : ℝ) ≤ 2 * p)
    have e2 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ p + p⁻¹)
    have e3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p) (sq_nonneg α)
    have e4 := mul_nonneg (by positivity : (0 : ℝ) ≤ p + p⁻¹) (sq_nonneg β)
    rw [abs_le]
    constructor <;> nlinarith
  have t2 : ‖((β * (2 * p * α ^ 2 - (p + p⁻¹) * β ^ 2) : ℝ) : ℂ) * Complex.cos (v * α) * S‖ ≤
      (3 * p ^ 2 + 1) * L * (τ ^ 2 * y ^ 2 * (E * G)) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |β| * |2 * p * α ^ 2 - (p + p⁻¹) * β ^ 2| * ‖Complex.cos (v * α)‖ * ‖S‖ ≤
        (τ * |y|) * (3 * p + p⁻¹) * E * (p * τ * L * |y| * G) := by gcongr
      _ = (3 * p * p + p⁻¹ * p) * L * (τ ^ 2 * (|y| * |y|) * (E * G)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hp.ne', hy2]; ring
  have hW : 0 ≤ τ ^ 2 * y ^ 2 * (E * G) := by positivity
  rw [hid]
  calc _ ≤ ‖(((p ^ 2 + 3) * α * β ^ 2 : ℝ) : ℂ) * Complex.sin (v * α) * C‖ +
        ‖((β * (2 * p * α ^ 2 - (p + p⁻¹) * β ^ 2) : ℝ) : ℂ) * Complex.cos (v * α) * S‖ :=
        norm_add_le _ _
    _ ≤ ((p ^ 2 + 3) + (3 * p ^ 2 + 1) * L) * (τ ^ 2 * y ^ 2 * (E * G)) := by linarith
    _ ≤ (4 * (p ^ 2 + 1) * (1 + L)) * (τ ^ 2 * y ^ 2 * (E * G)) := by
        gcongr
        nlinarith
    _ = _ := by
        simp only [kernelConst, p, τ]
        ring


/-! ### Uniform estimates -/

/-- The threshold `(2pτ + 2)² + 2d/c + 2` beyond which the uniform estimates hold. -/
def uniformThreshold (c d : ℝ) : ℝ :=
  (2 * (kernelCoth c d * kernelRate c d) + 2) ^ 2 + 2 * (d / c) + 2

/-- The constant `2 C_kernel M(pτ) + 4 d/c` of the uniform estimates. -/
def uniformConst (c d : ℝ) : ℝ :=
  2 * kernelConst c d * momentBound (kernelCoth c d * kernelRate c d) + 4 * (d / c)

private theorem threshold_facts {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℝ}
    (hn : uniformThreshold c d ≤ n) :
    2 ≤ n ∧ 2 * (kernelCoth c d * kernelRate c d * Real.sqrt n + 1) ≤ n ∧
      2 * (d / c) + 1 ≤ n := by
  have hK : 0 ≤ kernelCoth c d * kernelRate c d :=
    (mul_pos (kernelCoth_pos hc hd) (kernelRate_pos hc hd)).le
  have hdc : 0 ≤ d / c := (div_pos hd hc).le
  have hsq : (2 * (kernelCoth c d * kernelRate c d) + 2) ^ 2 ≤ n := by
    rw [uniformThreshold] at hn
    linarith
  have hn0 : 0 ≤ n := le_trans (sq_nonneg _) hsq
  have hs : 2 * (kernelCoth c d * kernelRate c d) + 2 ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le hsq
  have hss := Real.sq_sqrt hn0
  refine ⟨?_, ?_, ?_⟩
  · rw [uniformThreshold] at hn
    nlinarith
  · nlinarith
  · rw [uniformThreshold] at hn
    nlinarith

private theorem cosMoment_bounds {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) :
    1 / 2 ≤ cosMoment c d n ∧ cosMoment c d n ≤ 1 ∧ 1 - cosMoment c d n ≤ 2 * (d / c) / n := by
  obtain ⟨h2, -, h3⟩ := threshold_facts hc hd hn
  have hn0 : (0 : ℝ) < n := by linarith
  have := isProbabilityMeasureBeta hn0 hn0
  have hlow := one_sub_le_integral_cos_logOdds (by linarith : (1 : ℝ) < n) (Real.sqrt (d / c))
  rw [Real.sq_sqrt (div_pos hd hc).le] at hlow
  have hup : cosMoment c d n ≤ 1 := by
    rw [cosMoment]
    refine (integral_mono (integrable_cos_logOdds hn0 _) (integrable_const 1)
      fun u => Real.cos_le_one _).trans_eq ?_
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdc : 0 ≤ d / c := (div_pos hd hc).le
  have hfrac : d / c / (n - 1) ≤ 2 * (d / c) / n := by
    rw [div_le_div_iff₀ (by linarith) hn0]
    nlinarith
  refine ⟨?_, hup, ?_⟩
  · have : d / c / (n - 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [cosMoment]
    linarith
  · rw [cosMoment] at hup ⊢
    linarith

private theorem norm_integral_sub_le_moment {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {F : ℝ → ℂ}
    (hF : Integrable (fun u : ℝ => F (Real.log (u / (1 - u)))) (betaMeasure (n : ℝ) n))
    (F₀ : ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ y, ‖F y - F₀‖ ≤
      A * (y ^ 2 * Real.exp (kernelCoth c d * kernelRate c d * Real.sqrt n * |y|))) :
    ‖(∫ u : ℝ, F (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) n) - F₀‖ ≤
      A * (momentBound (kernelCoth c d * kernelRate c d) / n) := by
  obtain ⟨h2, h3, -⟩ := threshold_facts hc hd hn
  have hn0 : (0 : ℝ) < n := by linarith
  have := isProbabilityMeasureBeta hn0 hn0
  have hK : 0 ≤ kernelCoth c d * kernelRate c d :=
    (mul_pos (kernelCoth_pos hc hd) (kernelRate_pos hc hd)).le
  have hint := integrable_sq_mul_exp_abs_logOdds (n := n)
    (t := kernelCoth c d * kernelRate c d * Real.sqrt n) (by positivity) (by linarith)
  have hmom := integral_sq_mul_exp_sqrt_le hK (by linarith) h3
  have heq : (∫ u : ℝ, F (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) n) - F₀ =
      ∫ u : ℝ, (F (Real.log (u / (1 - u))) - F₀) ∂betaMeasure (n : ℝ) n := by
    rw [integral_sub hF (integrable_const F₀), integral_const, probReal_univ, one_smul]
  rw [heq]
  refine (norm_integral_le_of_norm_le (hint.const_mul A) (ae_of_all _ fun u => hb _)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hmom hA

private theorem exp_kernel_mono {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {L s : ℝ} (hL : L ≤ s)
    (y : ℝ) : Real.exp (kernelCoth c d * kernelRate c d * L * |y|) ≤
      Real.exp (kernelCoth c d * kernelRate c d * s * |y|) := by
  have hK := mul_pos (kernelCoth_pos hc hd) (kernelRate_pos hc hd)
  gcongr


private theorem norm_div_sub_le {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : 1 - ρ ≤ δ) {I f : ℂ} {e B : ℝ}
    (hI : ‖I - f‖ ≤ e) (hf : ‖f‖ ≤ B) (hρle : ρ ≤ 1) :
    ‖I / ρ - f‖ ≤ 2 * e + 2 * δ * B := by
  have hρ0 : 0 < ρ := by linarith
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have heq : I / ρ - f = ((I - f) + ((1 - ρ : ℝ) : ℂ) * f) / ρ := by
    field_simp
    push_cast
    ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_le_iff₀ hρ0]
  have h1 : ‖(I - f) + ((1 - ρ : ℝ) : ℂ) * f‖ ≤ e + δ * B := by
    refine (norm_add_le _ _).trans (add_le_add hI ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul hρ1 hf (norm_nonneg _) ((sub_nonneg.mpr hρle).trans hρ1)
  have he : 0 ≤ e := (norm_nonneg _).trans hI
  have hB : 0 ≤ B := (norm_nonneg _).trans hf
  have hδ : 0 ≤ δ := (sub_nonneg.mpr hρle).trans hρ1
  nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * e + 2 * δ * B) (by linarith : 0 ≤ ρ - 1 / 2)]

private theorem uniform_of_kernel {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {L P E : ℝ} (hL : L ≤ Real.sqrt n) (hP : 1 ≤ P)
    (hE : 0 ≤ E) {X F₀ : ℂ} {F : ℝ → ℂ}
    (hrep : (cosMoment c d n : ℂ) * X =
      ∫ u : ℝ, F (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) n)
    (hF : Integrable (fun u : ℝ => F (Real.log (u / (1 - u)))) (betaMeasure (n : ℝ) n))
    (hF₀ : ‖F₀‖ ≤ E)
    (hb : ∀ y, ‖F y - F₀‖ ≤ kernelConst c d * P * y ^ 2 *
      (E * Real.exp (kernelCoth c d * kernelRate c d * L * |y|))) :
    ‖X - F₀‖ ≤ uniformConst c d * P * E / n := by
  obtain ⟨h2, -, -⟩ := threshold_facts hc hd hn
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hρ, hρ1, hρd⟩ := cosMoment_bounds hc hd hn
  have hkc : 0 ≤ kernelConst c d := by
    have := kernelRate_pos hc hd
    unfold kernelConst
    positivity
  have hP0 : 0 ≤ P := by linarith
  have hX : X = (∫ u : ℝ, F (Real.log (u / (1 - u))) ∂betaMeasure (n : ℝ) n) /
      (cosMoment c d n : ℂ) := by
    rw [← hrep]
    have : (cosMoment c d n : ℂ) ≠ 0 := by exact_mod_cast (cosMoment_pos (c := c) hn1).ne'
    field_simp
  have hI := norm_integral_sub_le_moment hc hd hn hF F₀ (A := kernelConst c d * P * E)
    (by positivity) (fun y => (hb y).trans (by
      have := exp_kernel_mono hc hd hL y
      have : 0 ≤ kernelConst c d * P * y ^ 2 * E := by positivity
      calc _ ≤ kernelConst c d * P * y ^ 2 * (E *
            Real.exp (kernelCoth c d * kernelRate c d * Real.sqrt n * |y|)) := by gcongr
        _ = _ := by ring))
  rw [hX]
  refine (norm_div_sub_le hρ hρd hI hF₀ hρ1).trans ?_
  have hdc : 0 ≤ d / c := (div_pos hd hc).le
  have key : 2 * (2 * (d / c) / n) * E ≤ 4 * (d / c) * P * E / n := by
    rw [le_div_iff₀ hn0]
    have : 2 * (2 * (d / c) / n) * E * n = 4 * (d / c) * E := by
      field_simp
      ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 4 * (d / c) * E)
    linarith
  have key2 : 2 * (kernelConst c d * P * E *
      (momentBound (kernelCoth c d * kernelRate c d) / n)) =
      2 * kernelConst c d * momentBound (kernelCoth c d * kernelRate c d) * P * E / n := by
    field_simp
  have : uniformConst c d * P * E / n =
      2 * kernelConst c d * momentBound (kernelCoth c d * kernelRate c d) * P * E / n +
        4 * (d / c) * P * E / n := by
    rw [uniformConst]
    ring
  linarith

/-- **Uniform estimate (4)** (RealRooted #2065, comment 7304914414): beyond the explicit
threshold, for `‖v‖ ≤ L ≤ √n`,
`‖g_n(v) - sin v‖ ≤ C (1 + L)² e^|Im v| / n` with `C = uniformConst c d`. -/
theorem norm_aeval_scaledPolynomial_sub_sin_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {v : ℂ} {L : ℝ} (hv : ‖v‖ ≤ L) (hL : L ≤ Real.sqrt n) :
    ‖aeval v (scaledPolynomial c d n) - Complex.sin v‖ ≤
      uniformConst c d * (1 + L) ^ 2 * Real.exp |v.im| / n := by
  have h2 := (threshold_facts hc hd hn).1
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hv
  exact uniform_of_kernel hc hd hn hL (by nlinarith) (Real.exp_pos _).le
    (cosMoment_mul_aeval_scaledPolynomial hc hd (by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)) v)
    (integrable_betaKernel hc hd (by linarith) v) (norm_sin_le_exp_abs_im v)
    (norm_betaKernel_sub_sin_le hc hd hv)

/-- **Uniform estimate (4')** for the derivative: beyond the threshold, for
`‖v‖ ≤ L ≤ √n`, `‖g_n'(v) - cos v‖ ≤ C (1 + L)² e^|Im v| / n`. -/
theorem norm_aeval_derivative_sub_cos_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {v : ℂ} {L : ℝ} (hv : ‖v‖ ≤ L) (hL : L ≤ Real.sqrt n) :
    ‖aeval v (derivative (scaledPolynomial c d n)) - Complex.cos v‖ ≤
      uniformConst c d * (1 + L) ^ 2 * Real.exp |v.im| / n := by
  have h2 := (threshold_facts hc hd hn).1
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hv
  exact uniform_of_kernel hc hd hn hL (by nlinarith) (Real.exp_pos _).le
    (cosMoment_mul_aeval_derivative hc hd (by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)) v)
    (integrable_betaKernelDeriv hc hd (by linarith) v) (norm_cos_le_exp_abs_im v)
    (norm_betaKernelDeriv_sub_cos_le hc hd hv)

/-- **Uniform curvature estimate (5)**: beyond the threshold, for `‖v‖ ≤ L ≤ √n`,
`‖g_n''(v) + g_n(v)‖ ≤ C (1 + L) e^|Im v| / n`, with only one power of `1 + L`. -/
theorem norm_aeval_curv_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {v : ℂ} {L : ℝ} (hv : ‖v‖ ≤ L) (hL : L ≤ Real.sqrt n) :
    ‖aeval v (derivative (derivative (scaledPolynomial c d n))) +
        aeval v (scaledPolynomial c d n)‖ ≤
      uniformConst c d * (1 + L) * Real.exp |v.im| / n := by
  have h2 := (threshold_facts hc hd hn).1
  have hL0 : 0 ≤ L := (norm_nonneg v).trans hv
  have h := uniform_of_kernel hc hd hn hL (P := 1 + L) (by linarith) (Real.exp_pos _).le
    (F₀ := 0)
    (cosMoment_mul_aeval_curv hc hd (by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)) v)
    (integrable_betaKernelCurv hc hd (by linarith) v) (by rw [norm_zero]; positivity)
    (fun y => by simpa using norm_betaKernelCurv_le_mul_sq hc hd hv y)
  simpa using h


/-! ### Real zeros of functions close to `sin` -/

open scoped Real

/-- `F` has derivative `F'`, and on `[0, L]` they are `ε`-close to `sin` and `cos`. -/
private def SinApprox (F F' : ℝ → ℝ) (L ε : ℝ) : Prop :=
  (∀ x, HasDerivAt F (F' x) x) ∧
    ∀ x, 0 ≤ x → x ≤ L → |F x - Real.sin x| ≤ ε ∧ |F' x - Real.cos x| ≤ ε

private theorem abs_le_of_abs_sin_le {t ε : ℝ} (ht : |t| ≤ π / 2) (hs : |Real.sin t| ≤ ε) :
    |t| ≤ π / 2 * ε := by
  have hπ := Real.pi_pos
  have key : 2 / π * |t| ≤ ε := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht ⊢
      exact (Real.mul_le_sin h ht).trans ((le_abs_self _).trans hs)
    · rw [abs_of_nonpos h] at ht ⊢
      refine (Real.mul_le_sin (by linarith) ht).trans ?_
      rw [Real.sin_neg]
      exact (neg_le_abs _).trans hs
  have : |t| = π / 2 * (2 / π * |t|) := by field_simp
  rw [this]
  gcongr

private theorem SinApprox.zero_near {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (k : ℕ) {x : ℝ} (hx : |x - k * π| ≤ π / 2) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hFx : F x = 0) :
    |x - k * π| ≤ π / 2 * ε := by
  refine abs_le_of_abs_sin_le hx ?_
  have h := (hF.2 x hx0 hxL).1
  rw [hFx, zero_sub, abs_neg] at h
  have hs : Real.sin x = (-1) ^ k * Real.sin (x - k * π) := by
    rw [← Real.sin_add_nat_mul_pi, sub_add_cancel]
  rw [hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h
  exact h

private theorem neg_one_pow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

private theorem abs_neg_one_pow_mul_eq {k : ℕ} {a : ℝ} : |(-1) ^ k * a| = |a| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private theorem SinApprox.deriv_sign {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (hε : ε ≤ 1 / 4) (k : ℕ) {x : ℝ} (hx : |x - k * π| ≤ π / 8) (hx0 : 0 ≤ x)
    (hxL : x ≤ L) : 1 / 2 ≤ (-1) ^ k * F' x := by
  have h := (hF.2 x hx0 hxL).2
  have hc : (-1) ^ k * Real.cos x = Real.cos (x - k * π) := by
    rw [← sub_add_cancel x (k * π), Real.cos_add_nat_mul_pi, add_sub_cancel_right, ← mul_assoc,
      neg_one_pow_mul_self, one_mul]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := x - k * π)
  have ht2 : (x - k * π) ^ 2 ≤ (π / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have he : |(-1) ^ k * (F' x - Real.cos x)| ≤ ε := by
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsplit : (-1) ^ k * F' x = Real.cos (x - k * π) + (-1) ^ k * (F' x - Real.cos x) := by
    rw [← hc]
    ring
  rw [hsplit]
  have := neg_abs_le ((-1) ^ k * (F' x - Real.cos x))
  nlinarith

private theorem SinApprox.unique {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (hε : ε ≤ 1 / 4) (k : ℕ) {a b : ℝ} (ha : |a - k * π| ≤ π / 2) (hb : |b - k * π| ≤ π / 2)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (haL : a ≤ L) (hbL : b ≤ L) (hFa : F a = 0) (hFb : F b = 0) :
    a = b := by
  have hπ0 := Real.pi_pos
  have hεa := hF.zero_near k ha ha0 haL hFa
  have hεb := hF.zero_near k hb hb0 hbL hFb
  have hsmall : π / 2 * ε ≤ π / 8 := by nlinarith
  have key : ∀ {a b : ℝ}, a < b → 0 ≤ a → b ≤ L → |a - k * π| ≤ π / 8 →
      |b - k * π| ≤ π / 8 → F a = 0 → F b = 0 → False := by
    intro a b hab ha0 hbL ha hb hFa hFb
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero (f := F) (f' := F') hab
      (fun x _ => (hF.1 x).continuousAt.continuousWithinAt) (hFa.trans hFb.symm)
      (fun x _ => hF.1 x)
    have hξk : |ξ - k * π| ≤ π / 8 := by
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith [hξ.1, hξ.2]
    have := hF.deriv_sign hε k hξk (by linarith [hξ.1]) (by linarith [hξ.2])
    rw [hξ0, mul_zero] at this
    norm_num at this
  rcases lt_trichotomy a b with h | h | h
  · exact (key h ha0 hbL (hεa.trans hsmall) (hεb.trans hsmall) hFa hFb).elim
  · exact h
  · exact (key h hb0 haL (hεb.trans hsmall) (hεa.trans hsmall) hFb hFa).elim

private theorem SinApprox.sign_right {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (hε : ε ≤ 1 / 4) (k : ℕ) (hL : k * π + π / 2 ≤ L) : 0 < (-1) ^ k * F (k * π + π / 2) := by
  have hπ0 := Real.pi_pos
  have h := (hF.2 (k * π + π / 2) (by positivity) hL).1
  have hs : Real.sin (k * π + π / 2) = (-1) ^ k := by
    rw [add_comm, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  rw [hs] at h
  have he : |(-1) ^ k * (F (k * π + π / 2) - (-1) ^ k)| ≤ ε := by
    rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsplit : (-1) ^ k * F (k * π + π / 2) =
      1 + (-1) ^ k * (F (k * π + π / 2) - (-1) ^ k) := by
    rw [mul_sub, neg_one_pow_mul_self]
    ring
  rw [hsplit]
  linarith [neg_abs_le ((-1) ^ k * (F (k * π + π / 2) - (-1) ^ k))]

private theorem SinApprox.sign_left {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (hε : ε ≤ 1 / 4) {k : ℕ} (hk : 1 ≤ k) (hL : k * π - π / 2 ≤ L) :
    (-1) ^ k * F (k * π - π / 2) < 0 := by
  have hπ0 := Real.pi_pos
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := (hF.2 (k * π - π / 2) (by nlinarith) hL).1
  have hs : Real.sin (k * π - π / 2) = -(-1) ^ k := by
    rw [sub_eq_neg_add, Real.sin_add_nat_mul_pi, Real.sin_neg, Real.sin_pi_div_two]
    ring
  rw [hs] at h
  have he : |(-1) ^ k * (F (k * π - π / 2) + (-1) ^ k)| ≤ ε := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rwa [sub_neg_eq_add] at h
  have hsplit : (-1) ^ k * F (k * π - π / 2) =
      -1 + (-1) ^ k * (F (k * π - π / 2) + (-1) ^ k) := by
    rw [mul_add, neg_one_pow_mul_self]
    ring
  rw [hsplit]
  linarith [le_abs_self ((-1) ^ k * (F (k * π - π / 2) + (-1) ^ k))]

private theorem SinApprox.exists_zero_between {F F' : ℝ → ℝ} {L ε : ℝ}
    (hF : SinApprox F F' L ε) {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (ha : (-1) ^ k * F a < 0) (hb : 0 < (-1) ^ k * F b) : ∃ x ∈ Set.Ioo a b, F x = 0 := by
  have hc : ContinuousOn (fun x => (-1) ^ k * F x) (Set.Icc a b) :=
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun x =>
      (hF.1 x).continuousAt)).continuousOn
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab hc ⟨ha, hb⟩
  refine ⟨x, hx, ?_⟩
  have h1 := neg_one_pow_mul_self k
  have : (-1) ^ k * ((-1) ^ k * F x) = F x := by rw [← mul_assoc, h1, one_mul]
  rw [← this, show (-1) ^ k * F x = 0 from hx0, mul_zero]

private theorem SinApprox.no_zero_small {F F' : ℝ → ℝ} {L ε : ℝ} (hF : SinApprox F F' L ε)
    (hε : ε ≤ 1 / 4) (hF0 : F 0 = 0) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ π / 2) (hxL : x ≤ L) :
    F x ≠ 0 := by
  intro hFx
  have hπ0 := Real.pi_pos
  have hnear := hF.zero_near 0 (x := x) (by simp [abs_of_pos hx0, hx]) hx0.le hxL hFx
  simp only [CharP.cast_eq_zero, zero_mul, sub_zero, abs_of_pos hx0] at hnear
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope F F' hx0
    (fun y _ => (hF.1 y).continuousAt.continuousWithinAt) (fun y _ => hF.1 y)
  rw [hFx, hF0, sub_self, zero_div] at hξe
  have := hF.deriv_sign hε 0 (x := ξ) (by
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero, abs_of_pos hξ.1]
    nlinarith [hξ.2]) hξ.1.le (by linarith [hξ.2])
  rw [hξe, pow_zero, one_mul] at this
  norm_num at this


/-! ### Real roots of the rows -/

private theorem uniformConst_nonneg {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 ≤ uniformConst c d := by
  have := kernelRate_pos hc hd
  have := div_pos hd hc
  unfold uniformConst kernelConst momentBound
  positivity

private theorem real_estimates {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {L : ℝ} (hL : L ≤ Real.sqrt n) {x : ℝ} (hx0 : 0 ≤ x)
    (hxL : x ≤ L) :
    |(scaledPolynomial c d n).eval x - Real.sin x| ≤ uniformConst c d * (1 + L) ^ 2 / n ∧
      |(derivative (scaledPolynomial c d n)).eval x - Real.cos x| ≤
        uniformConst c d * (1 + L) ^ 2 / n ∧
      |(derivative (derivative (scaledPolynomial c d n))).eval x +
          (scaledPolynomial c d n).eval x| ≤ uniformConst c d * (1 + L) / n := by
  have hv : ‖(x : ℂ)‖ ≤ L := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hev : ∀ p : ℝ[X], aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := fun p =>
    aeval_algebraMap_apply_eq_algebraMap_eval x p
  have him : |(x : ℂ).im| = 0 := by rw [Complex.ofReal_im, abs_zero]
  have h1 := norm_aeval_scaledPolynomial_sub_sin_le hc hd hn hv hL
  have h2 := norm_aeval_derivative_sub_cos_le hc hd hn hv hL
  have h3 := norm_aeval_curv_le hc hd hn hv hL
  rw [hev, ← Complex.ofReal_sin, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    him, Real.exp_zero, mul_one] at h1
  rw [hev, ← Complex.ofReal_cos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    him, Real.exp_zero, mul_one] at h2
  rw [hev, hev, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, him, Real.exp_zero,
    mul_one] at h3
  exact ⟨h1, h2, h3⟩

private theorem row_sinApprox {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {L : ℝ} (hL : L ≤ Real.sqrt n) :
    SinApprox (fun x => (scaledPolynomial c d n).eval x)
      (fun x => (derivative (scaledPolynomial c d n)).eval x) L
      (uniformConst c d * (1 + L) ^ 2 / n) :=
  ⟨fun x => (scaledPolynomial c d n).hasDerivAt x, fun _ hx0 hxL =>
    ⟨(real_estimates hc hd hn hL hx0 hxL).1, (real_estimates hc hd hn hL hx0 hxL).2.1⟩⟩

private theorem eval_zero_scaledPolynomial (c d : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).eval 0 = 0 := by
  rw [eval_scaledPolynomial, zero_mul]

/-- Copied from the private lemma of the same name in `QuadraticLahCurvature`. -/
private theorem eval_derivative_scaledPolynomial (c d v : ℝ) (n : ℕ) :
    (scaledPolynomial c d n).derivative.eval v =
      (normalizedPolynomial c d n).eval (-v ^ 2 / rootScale c d ^ 2) -
        2 * v ^ 2 / rootScale c d ^ 2 *
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) := by
  simp only [scaledPolynomial, derivative_mul, derivative_X, one_mul, derivative_comp,
    derivative_C, zero_mul, zero_add, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_pow]
  have heq : -(rootScale c d ^ 2)⁻¹ * v ^ 2 = -v ^ 2 / rootScale c d ^ 2 := by ring
  rw [heq]
  ring

/-- At a positive zero `v` of `g_n` the root `r = -v²/S²` of `Q_n` is simple exactly when
`g_n'(v) ≠ 0`. -/
private theorem root_facts {c d : ℝ} {n : ℕ} {v : ℝ} (hv : 0 < v)
    (hg : (scaledPolynomial c d n).eval v = 0) :
    (normalizedPolynomial c d n).IsRoot (-v ^ 2 / rootScale c d ^ 2) ∧
      (derivative (scaledPolynomial c d n)).eval v =
        -(2 * v ^ 2 / rootScale c d ^ 2) *
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) := by
  have hr : (normalizedPolynomial c d n).IsRoot (-v ^ 2 / rootScale c d ^ 2) := by
    rw [eval_scaledPolynomial] at hg
    exact (mul_eq_zero.mp hg).resolve_left hv.ne'
  refine ⟨hr, ?_⟩
  rw [eval_derivative_scaledPolynomial, hr.eq_zero]
  ring

/-- The curvature `3 + r Q_n''(r)/Q_n'(r)` at the root attached to a zero of `g_n` is close
to `3/2`. -/
private theorem curvature_close {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n : ℕ}
    (hn : uniformThreshold c d ≤ n) {L : ℝ} (hL : L ≤ Real.sqrt n) {v : ℝ} (hv : 0 < v)
    (hvL : v ≤ L) (hg : (scaledPolynomial c d n).eval v = 0)
    (hg' : 1 / 2 ≤ |(derivative (scaledPolynomial c d n)).eval v|) :
    (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) ≠ 0 ∧
      |3 + (-v ^ 2 / rootScale c d ^ 2) *
          (normalizedPolynomial c d n).derivative.derivative.eval
            (-v ^ 2 / rootScale c d ^ 2) /
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) - 3 / 2| ≤
        uniformConst c d * (1 + L) ^ 2 / n := by
  obtain ⟨hr, hder⟩ := root_facts hv hg
  have hS := rootScale_pos hc hd
  have hQ' : (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hder
    rw [hder, abs_zero] at hg'
    norm_num at hg'
  refine ⟨hQ', ?_⟩
  rw [curvature_normalizedPolynomial_eq_scaledPolynomial hc hd n v hv.ne' hr hQ',
    add_sub_cancel_left]
  have h3 := (real_estimates hc hd hn hL hv.le hvL).2.2
  rw [hg, add_zero] at h3
  have hn0 : (0 : ℝ) < n := by linarith [(threshold_facts hc hd hn).1]
  have hC := uniformConst_nonneg hc hd
  have hL0 : 0 ≤ L := hv.le.trans hvL
  have hg0 : 0 < |(derivative (scaledPolynomial c d n)).eval v| := by linarith
  rw [abs_div, abs_mul, div_le_iff₀ hg0, abs_of_pos (by positivity : 0 < v / 2)]
  calc v / 2 * |(derivative (derivative (scaledPolynomial c d n))).eval v| ≤
      L / 2 * (uniformConst c d * (1 + L) / n) := by gcongr
    _ ≤ uniformConst c d * (1 + L) ^ 2 / n * (1 / 2) := by
        have : uniformConst c d * (1 + L) ^ 2 / n * (1 / 2) -
            L / 2 * (uniformConst c d * (1 + L) / n) = uniformConst c d * (1 + L) / n / 2 := by
          ring
        linarith [show 0 ≤ uniformConst c d * (1 + L) / n / 2 by positivity]
    _ ≤ _ := by gcongr


private theorem eps_le_quarter {c d : ℝ} {n m : ℕ} (hn0 : (0 : ℝ) < n)
    (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n) :
    uniformConst c d * (1 + (m + 1) * π) ^ 2 / n ≤ 1 / 4 := by
  rw [div_le_iff₀ hn0]
  linarith

private theorem interval_facts {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {x : ℝ}
    (hx : x ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2)) :
    |x - k * π| ≤ π / 2 ∧ 0 ≤ x ∧ x ≤ (m + 1) * π ∧ x ≤ k * π + π / 2 := by
  have hπ := Real.pi_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  refine ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by nlinarith [hx.1], ?_,
    hx.2.le⟩
  nlinarith [hx.2]

/-- Root count, simplicity and location on the growing range, in the odd variable: for
`1 ≤ k ≤ m`, `g_n` has exactly one zero `v` in `(kπ - π/2, kπ + π/2)`; it is simple with
`(-1)^k g_n'(v) ≥ 1/2`, and `|v - kπ| ≤ (π/2) C (1 + kπ + π/2)² / n`. -/
theorem existsUnique_zero_scaledPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m k : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ v ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2), (scaledPolynomial c d n).eval v = 0 ∧
      1 / 2 ≤ (-1) ^ k * (derivative (scaledPolynomial c d n)).eval v ∧
      (∀ w ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2),
        (scaledPolynomial c d n).eval w = 0 → w = v) ∧
      |v - k * π| ≤ π / 2 * (uniformConst c d * (1 + (k * π + π / 2)) ^ 2 / n) := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith [(threshold_facts hc hd hn).1]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hF := row_sinApprox hc hd hn hmn
  have hε := eps_le_quarter hn0 hm
  have hR : k * π + π / 2 ≤ (m + 1) * π := by nlinarith
  obtain ⟨v, hv, hv0⟩ := hF.exists_zero_between (k := k) (by linarith)
    (hF.sign_left hε hk1 (by linarith)) (hF.sign_right hε k hR)
  obtain ⟨hvk, hv0', hvL, hvL'⟩ := interval_facts hk1 hkm hv
  have hnear := hF.zero_near k hvk hv0' hvL hv0
  refine ⟨v, hv, hv0, hF.deriv_sign hε k (hnear.trans (by nlinarith)) hv0' hvL,
    fun w hw hw0 => ?_, ?_⟩
  · obtain ⟨hwk, hw0', hwL, -⟩ := interval_facts hk1 hkm hw
    exact hF.unique hε k hwk hvk hw0' hv0' hwL hvL hw0 hv0
  · exact (row_sinApprox hc hd hn (hR.trans hmn)).zero_near k hvk hv0' hvL' hv0

/-- On the certified range the curvature `3 + r Q_n''(r)/Q_n'(r)` at the root
`r = -v²/S²` attached to the `k`-th zero is `3/2 + O((1 + k)²/n)`, explicitly within
`C (1 + kπ + π/2)² / n`. -/
theorem abs_curvature_sub_three_halves_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m k : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) (hk1 : 1 ≤ k) (hkm : k ≤ m) {v : ℝ}
    (hv : v ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2))
    (hv0 : (scaledPolynomial c d n).eval v = 0) :
    (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) ≠ 0 ∧
      |3 + (-v ^ 2 / rootScale c d ^ 2) *
          (normalizedPolynomial c d n).derivative.derivative.eval
            (-v ^ 2 / rootScale c d ^ 2) /
          (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) - 3 / 2| ≤
        uniformConst c d * (1 + (k * π + π / 2)) ^ 2 / n := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith [(threshold_facts hc hd hn).1]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hF := row_sinApprox hc hd hn hmn
  have hε := eps_le_quarter hn0 hm
  have hR : k * π + π / 2 ≤ (m + 1) * π := by nlinarith
  obtain ⟨hvk, hv0', hvL, hvL'⟩ := interval_facts hk1 hkm hv
  have hnear := hF.zero_near k hvk hv0' hvL hv0
  have hsign := hF.deriv_sign hε k (hnear.trans (by nlinarith)) hv0' hvL
  have hpos : 0 < v := by nlinarith [hv.1]
  refine curvature_close hc hd hn (hR.trans hmn) hpos hvL' hv0 ?_
  rw [← abs_neg_one_pow_mul_eq (k := k)]
  exact hsign.trans (le_abs_self _)


/-- Positive curvature pushes the next row's `k`-th zero strictly below the current one: if `v`
is a zero of `g_n` in `(kπ - π/2, kπ + π/2)`, then `g_{n+1}` vanishes somewhere in
`(kπ - π/2, v)`. -/
theorem exists_zero_succ_lt {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m k : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) (hk1 : 1 ≤ k) (hkm : k ≤ m) {v : ℝ}
    (hv : v ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2))
    (hv0 : (scaledPolynomial c d n).eval v = 0) :
    ∃ w ∈ Set.Ioo (k * π - π / 2) v, (scaledPolynomial c d (n + 1)).eval w = 0 := by
  have hπ := Real.pi_pos
  have h2 := (threshold_facts hc hd hn).1
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hF := row_sinApprox hc hd hn hmn
  have hε := eps_le_quarter hn0 hm
  obtain ⟨hvk, hv0', hvL, -⟩ := interval_facts hk1 hkm hv
  have hnear := hF.zero_near k hvk hv0' hvL hv0
  have hsign := hF.deriv_sign hε k (hnear.trans (by nlinarith)) hv0' hvL
  have hpos : 0 < v := by nlinarith [hv.1]
  obtain ⟨hQ', hcurv⟩ := abs_curvature_sub_three_halves_le hc hd hn hm hmn hk1 hkm hv hv0
  obtain ⟨hr, hder⟩ := root_facts hpos hv0
  have hS := rootScale_pos hc hd
  have hcurv' : 0 < 3 + (-v ^ 2 / rootScale c d ^ 2) *
      (normalizedPolynomial c d n).derivative.derivative.eval (-v ^ 2 / rootScale c d ^ 2) /
      (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2) := by
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have : uniformConst c d * (1 + (k * π + π / 2)) ^ 2 / n ≤
        uniformConst c d * (1 + (m + 1) * π) ^ 2 / n := by
      have := uniformConst_nonneg hc hd
      gcongr
      nlinarith
    linarith [(abs_le.mp hcurv).1]
  have hn1' : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hrneg : -v ^ 2 / rootScale c d ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hpos 2)) (pow_pos hS 2)
  have hnext := eval_succ_mul_derivative_neg hc hd n hn1' _ hrneg hr hQ' hcurv'
  have hsucc := eval_scaledPolynomial c d v (n + 1)
  set A := (normalizedPolynomial c d (n + 1)).eval (-v ^ 2 / rootScale c d ^ 2)
  set B := (normalizedPolynomial c d n).derivative.eval (-v ^ 2 / rootScale c d ^ 2)
  have hD : 0 < 2 * v ^ 2 / rootScale c d ^ 2 := by positivity
  have hss := neg_one_pow_mul_self k
  have hsB : (-1) ^ k * B < 0 := by
    rw [hder] at hsign
    nlinarith
  have hprod : ((-1) ^ k * A) * ((-1) ^ k * B) < 0 := by
    rw [show ((-1) ^ k * A) * ((-1) ^ k * B) = ((-1) ^ k * (-1) ^ k) * (A * B) by ring, hss,
      one_mul]
    exact hnext
  have hsA : 0 < (-1) ^ k * A := by
    by_contra h
    push Not at h
    nlinarith
  have hval : 0 < (-1) ^ k * (scaledPolynomial c d (n + 1)).eval v := by
    rw [hsucc, show (-1) ^ k * (v * A) = v * ((-1) ^ k * A) by ring]
    exact mul_pos hpos hsA
  have hmn' : (m + 1) * π ≤ Real.sqrt (n + 1 : ℕ) :=
    hmn.trans (Real.sqrt_le_sqrt (by push_cast; linarith))
  have hG := row_sinApprox hc hd (n := n + 1) (by push_cast; linarith) hmn'
  have hε' := eps_le_quarter (c := c) (d := d) (m := m) hn1 (by push_cast; linarith)
  exact hG.exists_zero_between (k := k) hv.1.le (hG.sign_left hε' hk1 (by linarith [hv.1]))
    hval

/-- On the certified range, every positive zero of `g_n` below `mπ + π/2` is one of the
zeros of `existsUnique_zero_scaledPolynomial`: it lies in `(kπ - π/2, kπ + π/2)` for some
`1 ≤ k ≤ m`. -/
theorem exists_mem_of_zero_scaledPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) {v : ℝ} (hv : v ∈ Set.Ioo 0 (m * π + π / 2))
    (hv0 : (scaledPolynomial c d n).eval v = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ v ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2) := by
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith [(threshold_facts hc hd hn).1]
  have hF := row_sinApprox hc hd hn hmn
  have hε := eps_le_quarter hn0 hm
  have hvL : v ≤ (m + 1) * π := by linarith [hv.2]
  have hbig : π / 2 < v := by
    by_contra h
    push Not at h
    exact hF.no_zero_small hε (eval_zero_scaledPolynomial c d n) hv.1 h hvL hv0
  set k := ⌊v / π + 1 / 2⌋₊ with hkdef
  have hq : 0 ≤ v / π + 1 / 2 := by have := div_pos hv.1 hπ; linarith
  have hfl := Nat.floor_le hq
  have hlt := Nat.lt_floor_add_one (v / π + 1 / 2)
  rw [← hkdef] at hfl hlt
  have hvπ : v / π * π = v := div_mul_cancel₀ v hπ.ne'
  have hlo : k * π - π / 2 ≤ v := by nlinarith
  have hhi : v < k * π + π / 2 := by nlinarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ v / π + 1 / 2 := by
      have : 1 / 2 ≤ v / π := by rw [le_div_iff₀ hπ]; linarith
      linarith
    exact Nat.le_floor (by exact_mod_cast this)
  have hkm : k ≤ m := by
    have : v / π + 1 / 2 < m + 1 := by
      have : v / π < m + 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith [hv.2]
      linarith
    have := Nat.floor_lt hq |>.mpr (by exact_mod_cast this : v / π + 1 / 2 < ((m + 1 : ℕ) : ℝ))
    lia
  refine ⟨k, hk1, hkm, lt_of_le_of_ne hlo fun h => ?_, hhi⟩
  have hs := hF.sign_left hε hk1 (by linarith)
  rw [h, hv0, mul_zero] at hs
  exact lt_irrefl _ hs


/-! ### Roots of `Q_n` on the growing range -/

/-- The window `(-((kπ + π/2)/S)², -((kπ - π/2)/S)²)` containing the `k`-th root of `Q_n`
nearest zero; it is the image of `(kπ - π/2, kπ + π/2)` under `v ↦ -v²/S²`. -/
def rootWindow (c d : ℝ) (k : ℕ) : Set ℝ :=
  Set.Ioo (-((k * π + π / 2) / rootScale c d) ^ 2) (-((k * π - π / 2) / rootScale c d) ^ 2)

/-- The windows are ordered: every point of the `(k+1)`-st window lies below every point of
the `k`-th window. -/
theorem lt_of_mem_rootWindow_succ {c d : ℝ} {k : ℕ} {x y : ℝ} (hx : x ∈ rootWindow c d (k + 1))
    (hy : y ∈ rootWindow c d k) : x < y := by
  refine hx.2.trans (le_of_eq ?_ |>.trans_lt hy.1)
  push_cast
  ring

private theorem neg_sq_div_mem_Ioo {S a b v : ℝ} (hS : 0 < S) (ha : 0 ≤ a)
    (hv : v ∈ Set.Ioo a b) : -v ^ 2 / S ^ 2 ∈ Set.Ioo (-(b / S) ^ 2) (-(a / S) ^ 2) := by
  have h1 : a ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv.1 ha two_ne_zero
  have h2 : v ^ 2 < b ^ 2 := pow_lt_pow_left₀ hv.2 (ha.trans hv.1.le) two_ne_zero
  have hS2 := pow_pos hS 2
  rw [div_pow, div_pow, neg_div]
  exact ⟨neg_lt_neg (div_lt_div_of_pos_right h2 hS2),
    neg_lt_neg (div_lt_div_of_pos_right h1 hS2)⟩

private theorem exists_of_mem_Ioo {S a b r : ℝ} (hS : 0 < S) (ha : 0 ≤ a) (hb0 : 0 < b)
    (hr : r ∈ Set.Ioo (-(b / S) ^ 2) (-(a / S) ^ 2)) :
    ∃ v ∈ Set.Ioo a b, r = -v ^ 2 / S ^ 2 ∧ v = S * Real.sqrt (-r) := by
  have hr0 : 0 ≤ -r := by linarith [hr.2, sq_nonneg (a / S)]
  have hsq := Real.sq_sqrt hr0
  have haS : 0 ≤ a / S := div_nonneg ha hS.le
  have hlo : a / S < Real.sqrt (-r) := (Real.lt_sqrt haS).mpr (by linarith [hr.2])
  have hb : 0 < b / S := div_pos hb0 hS
  have hhi : Real.sqrt (-r) < b / S := (Real.sqrt_lt' hb).mpr (by linarith [hr.1])
  refine ⟨S * Real.sqrt (-r), ⟨?_, ?_⟩, ?_, rfl⟩
  · rwa [div_lt_iff₀ hS, mul_comm] at hlo
  · rwa [lt_div_iff₀ hS, mul_comm] at hhi
  · rw [mul_pow, hsq]
    field_simp


private theorem isRoot_iff_eval_scaled {c d : ℝ} {n : ℕ} {v : ℝ} (hv : 0 < v) :
    (normalizedPolynomial c d n).IsRoot (-v ^ 2 / rootScale c d ^ 2) ↔
      (scaledPolynomial c d n).eval v = 0 := by
  rw [eval_scaledPolynomial, IsRoot.def, mul_eq_zero, or_iff_right hv.ne']

private theorem succ_hyps {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) :
    uniformThreshold c d ≤ (n + 1 : ℕ) ∧
      4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ (n + 1 : ℕ) ∧
      (m + 1) * π ≤ Real.sqrt (n + 1 : ℕ) := by
  have := (threshold_facts hc hd hn).1
  refine ⟨by push_cast; linarith, by push_cast; linarith,
    hmn.trans (Real.sqrt_le_sqrt (by push_cast; linarith))⟩

private theorem root_window_unique {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n k : ℕ}
    (hk1 : 1 ≤ k) {v : ℝ}
    (huniq : ∀ w ∈ Set.Ioo (k * π - π / 2) (k * π + π / 2),
      (scaledPolynomial c d n).eval w = 0 → w = v)
    {r : ℝ} (hr : r ∈ rootWindow c d k) (hr0 : (normalizedPolynomial c d n).IsRoot r) :
    r = -v ^ 2 / rootScale c d ^ 2 := by
  have hπ := Real.pi_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  obtain ⟨w, hw, rfl, -⟩ := exists_of_mem_Ioo (rootScale_pos hc hd) (by nlinarith)
    (by positivity) hr
  rw [huniq w hw ((isRoot_iff_eval_scaled (by nlinarith [hw.1])).mp hr0)]

/-- **Strict interlacing on the growing range** (RealRooted #2684; #2065, comment
7304914414).  Assume `n` is beyond `uniformThreshold c d`, `4 C (1 + (m+1)π)² ≤ n` and
`(m+1)π ≤ √n`, where `C = uniformConst c d`.  For `1 ≤ k ≤ m`, the window
`rootWindow c d k` contains exactly one root `r` of `Q_n` and exactly one root `s` of
`Q_{n+1}`; both are simple, `r < s`, `S √(-r) = kπ + O((1+k)²/n)` and
`3 + r Q_n''(r)/Q_n'(r) = 3/2 + O((1+k)²/n)` with the explicit constants shown.  Together with
`lt_of_mem_rootWindow_succ` this gives `r_{n+1,k} > r_{n,k} > r_{n+1,k+1}`. -/
theorem normalizedPolynomial_roots_interlace {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {n m k : ℕ} (hn : uniformThreshold c d ≤ n)
    (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ r s : ℝ, r ∈ rootWindow c d k ∧ (normalizedPolynomial c d n).IsRoot r ∧
      (normalizedPolynomial c d n).derivative.eval r ≠ 0 ∧
      (∀ r' ∈ rootWindow c d k, (normalizedPolynomial c d n).IsRoot r' → r' = r) ∧
      s ∈ rootWindow c d k ∧ (normalizedPolynomial c d (n + 1)).IsRoot s ∧
      (normalizedPolynomial c d (n + 1)).derivative.eval s ≠ 0 ∧
      (∀ s' ∈ rootWindow c d k, (normalizedPolynomial c d (n + 1)).IsRoot s' → s' = s) ∧
      r < s ∧
      |rootScale c d * Real.sqrt (-r) - k * π| ≤
        π / 2 * (uniformConst c d * (1 + (k * π + π / 2)) ^ 2 / n) ∧
      |3 + r * (normalizedPolynomial c d n).derivative.derivative.eval r /
          (normalizedPolynomial c d n).derivative.eval r - 3 / 2| ≤
        uniformConst c d * (1 + (k * π + π / 2)) ^ 2 / n := by
  have hπ := Real.pi_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hS := rootScale_pos hc hd
  have ha : 0 ≤ k * π - π / 2 := by nlinarith
  obtain ⟨hn', hm', hmn'⟩ := succ_hyps hc hd hn hm hmn
  obtain ⟨v, hv, hv0, -, huniq, hloc⟩ :=
    existsUnique_zero_scaledPolynomial hc hd hn hm hmn hk1 hkm
  obtain ⟨u, hu, hu0, -, huniq', -⟩ :=
    existsUnique_zero_scaledPolynomial hc hd hn' hm' hmn' hk1 hkm
  obtain ⟨w, hw, hw0⟩ := exists_zero_succ_lt hc hd hn hm hmn hk1 hkm hv hv0
  have huv : u < v := by
    rw [← huniq' w ⟨hw.1, hw.2.trans hv.2⟩ hw0]
    exact hw.2
  have hv0' : 0 < v := by linarith [hv.1]
  have hu0' : 0 < u := by linarith [hu.1]
  obtain ⟨hQ', hcurv⟩ := abs_curvature_sub_three_halves_le hc hd hn hm hmn hk1 hkm hv hv0
  have hQ'' := (abs_curvature_sub_three_halves_le hc hd hn' hm' hmn' hk1 hkm hu hu0).1
  refine ⟨-v ^ 2 / rootScale c d ^ 2, -u ^ 2 / rootScale c d ^ 2, neg_sq_div_mem_Ioo hS ha hv,
    (isRoot_iff_eval_scaled hv0').mpr hv0, hQ',
    fun r' hr' hr'0 => root_window_unique hc hd hk1 huniq hr' hr'0,
    neg_sq_div_mem_Ioo hS ha hu, (isRoot_iff_eval_scaled hu0').mpr hu0, hQ'',
    fun s' hs' hs'0 => root_window_unique hc hd hk1 huniq' hs' hs'0, ?_, ?_, hcurv⟩
  · rw [neg_div, neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ huv hu0'.le two_ne_zero) (pow_pos hS 2)
  · have : rootScale c d * Real.sqrt (-(-v ^ 2 / rootScale c d ^ 2)) = v := by
      rw [neg_div, neg_neg, ← div_pow, Real.sqrt_sq (div_nonneg hv0'.le hS.le)]
      field_simp
    rw [this]
    exact hloc

/-- On the certified range the roots of `normalizedPolynomial_roots_interlace` are all the
roots of `Q_n` in `(-((mπ + π/2)/S)², 0)`: each such root lies in some window
`rootWindow c d k` with `1 ≤ k ≤ m`. -/
theorem exists_mem_rootWindow_of_isRoot {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {n m : ℕ}
    (hn : uniformThreshold c d ≤ n) (hm : 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n)
    (hmn : (m + 1) * π ≤ Real.sqrt n) {r : ℝ}
    (hr : r ∈ Set.Ioo (-((m * π + π / 2) / rootScale c d) ^ 2) 0)
    (hr0 : (normalizedPolynomial c d n).IsRoot r) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ r ∈ rootWindow c d k := by
  have hπ := Real.pi_pos
  have hS := rootScale_pos hc hd
  have hr' : r ∈ Set.Ioo (-((m * π + π / 2) / rootScale c d) ^ 2)
      (-(0 / rootScale c d) ^ 2) := by
    rwa [zero_div, zero_pow two_ne_zero, neg_zero]
  obtain ⟨v, hv, rfl, -⟩ := exists_of_mem_Ioo hS le_rfl (by positivity) hr'
  obtain ⟨k, hk1, hkm, hvk⟩ := exists_mem_of_zero_scaledPolynomial hc hd hn hm hmn hv
    ((isRoot_iff_eval_scaled hv.1).mp hr0)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  exact ⟨k, hk1, hkm, neg_sq_div_mem_Ioo hS (by nlinarith) hvk⟩


/-- The hypotheses of `normalizedPolynomial_roots_interlace` hold on a square-root range: there
are `η > 0` and `N`, depending only on `c, d`, such that for `n ≥ N` every `m ≤ η √n` is
admissible.  Explicitly `η = 1/(4π(√C + 1))` with `C = uniformConst c d`. -/
theorem exists_sqrt_range_admissible {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ η > 0, ∃ N : ℝ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, (m : ℝ) ≤ η * Real.sqrt n →
      uniformThreshold c d ≤ n ∧ 4 * uniformConst c d * (1 + (m + 1) * π) ^ 2 ≤ n ∧
        (m + 1) * π ≤ Real.sqrt n := by
  have hπ := Real.pi_pos
  set t := Real.sqrt (uniformConst c d)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t ^ 2 = uniformConst c d := Real.sq_sqrt (uniformConst_nonneg hc hd)
  set e := 4 * (t + 1)
  have he : 0 < e := by positivity
  refine ⟨1 / (π * e), by positivity, max (uniformThreshold c d) (((1 + π) * e) ^ 2),
    fun n hn m hm => ?_⟩
  have hT : uniformThreshold c d ≤ n := (le_max_left _ _).trans hn
  have hN : ((1 + π) * e) ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) ≤ n := le_trans (sq_nonneg _) hN
  set s := Real.sqrt n
  have hs : (1 + π) * e ≤ s := Real.le_sqrt_of_sq_le hN
  have hss : s ^ 2 = n := Real.sq_sqrt hn0
  have hm' : m * π * e ≤ s := by
    rw [mul_assoc, ← le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, one_mul] at hm
    exact hm
  have hX : 2 * (t + 1) * (1 + (m + 1) * π) ≤ s := by
    have : 2 * (t + 1) * (1 + (m + 1) * π) = ((1 + π) * e + m * π * e) / 2 := by
      simp only [e]
      ring
    rw [this]
    linarith
  have hX0 : 0 ≤ 1 + (m + 1) * π := by positivity
  refine ⟨hT, ?_, ?_⟩
  · have h1 : (2 * (t + 1) * (1 + (m + 1) * π)) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX 2
    rw [← htt, ← hss]
    nlinarith [sq_nonneg (1 + (m + 1) * π)]
  · nlinarith

end RealRooted.QuadraticLah
