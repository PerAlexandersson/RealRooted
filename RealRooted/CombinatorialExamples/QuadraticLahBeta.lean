module

public import Mathlib.Probability.Distributions.Beta
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import Mathlib.Tactic

/-!
# Exponential moments of symmetric beta log odds

For `U` with law `Beta(n,n)`, the variable `log (U / (1 - U))` has exponential
moments precisely on `(-n,n)`, with the gamma quotient used in RealRooted #2684.
We reuse Tau Ceti's mixed beta moments. The source of the application is the
unpublished proof in RealRooted #2065, comment 7304914414, equation (1).
-/

public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace RealRooted.QuadraticLah

private theorem exp_mul_log_div (s u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.exp (s * Real.log (u / (1 - u))) = u ^ s * (1 - u) ^ (-s) := by
  rw [Real.log_div hu.1.ne' (sub_pos.mpr hu.2).ne',
    Real.rpow_def_of_pos hu.1, Real.rpow_def_of_pos (sub_pos.mpr hu.2),
    ← Real.exp_add]
  congr 1
  ring

/-- The exponential moments of symmetric beta log odds are finite exactly for `|s| < n`. -/
theorem integrable_exp_mul_log_beta_iff {n : ℝ} (hn : 0 < n) (s : ℝ) :
    Integrable (fun u : ℝ => Real.exp (s * Real.log (u / (1 - u)))) (betaMeasure n n) ↔
      |s| < n := by
  have hae : (fun u : ℝ => Real.exp (s * Real.log (u / (1 - u)))) =ᵐ[betaMeasure n n]
      (fun u => u ^ s * (1 - u) ^ (-s)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure n n] with u hu
    exact exp_mul_log_div s u hu
  rw [integrable_congr hae,
    TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hn hn]
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The real moment generating function of `log (U / (1 - U))` for `U ~ Beta(n,n)`. -/
theorem integral_exp_mul_log_beta {n s : ℝ} (hn : 0 < n) (hs : |s| < n) :
    ∫ u : ℝ, Real.exp (s * Real.log (u / (1 - u))) ∂betaMeasure n n =
      Real.Gamma (n + s) * Real.Gamma (n - s) / Real.Gamma n ^ 2 := by
  have hs' := abs_lt.mp hs
  have hae : (fun u : ℝ => Real.exp (s * Real.log (u / (1 - u)))) =ᵐ[betaMeasure n n]
      (fun u => u ^ s * (1 - u) ^ (-s)) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure n n] with u hu
    exact exp_mul_log_div s u hu
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hn hn
      (by linarith) (by linarith), ProbabilityTheory.beta, ProbabilityTheory.beta]
  have heq : n + s + (n + -s) = n + n := by ring
  rw [heq]
  have hgn := (Real.Gamma_pos_of_pos hn).ne'
  have hg2n := (Real.Gamma_pos_of_pos (add_pos hn hn)).ne'
  field_simp
  simp only [sub_eq_add_neg]

/-- Symmetry of the beta law makes its log odds centered. -/
theorem integral_log_beta (n : ℝ) :
    ∫ u : ℝ, Real.log (u / (1 - u)) ∂betaMeasure n n = 0 := by
  have hreflect : (∫ u : ℝ, Real.log (u / (1 - u)) ∂betaMeasure n n) =
      ∫ u : ℝ, Real.log ((1 - u) / (1 - (1 - u))) ∂betaMeasure n n := by
    conv_lhs => rw [← TauCeti.Probability.betaMeasure_map_one_sub n n]
    have hm : Measurable (fun u : ℝ => Real.log (u / (1 - u))) :=
      Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
    exact integral_map (μ := betaMeasure n n) (φ := fun u : ℝ => 1 - u)
      (by fun_prop) hm.aestronglyMeasurable
  have hae : (fun u : ℝ => Real.log ((1 - u) / (1 - (1 - u)))) =ᵐ[betaMeasure n n]
      (fun u => -Real.log (u / (1 - u))) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure n n] with u hu
    rw [sub_sub_cancel, Real.log_div (sub_pos.mpr hu.2).ne' hu.1.ne',
      Real.log_div hu.1.ne' (sub_pos.mpr hu.2).ne']
    ring
  rw [integral_congr_ae hae, integral_neg] at hreflect
  linarith

private theorem complex_exp_mul_log_div (s : ℂ) (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Complex.exp (s * (Real.log (u / (1 - u)) : ℂ)) =
      (u : ℂ) ^ s * ((1 - u : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hu.2).ne'),
    ← Complex.ofReal_log hu.1.le, ← Complex.ofReal_log (sub_pos.mpr hu.2).le,
    Real.log_div hu.1.ne' (sub_pos.mpr hu.2).ne', Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

private theorem beta_kernel_mul_complex_exp (n u : ℝ) (s : ℂ)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (u ^ (n - 1) * (1 - u) ^ (n - 1)) •
        Complex.exp (s * (Real.log (u / (1 - u)) : ℂ)) =
      (u : ℂ) ^ ((n : ℂ) + s - 1) * (1 - (u : ℂ)) ^ ((n : ℂ) - s - 1) := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
  have hv0 : (1 - (u : ℂ)) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hu.2).ne'
  rw [complex_exp_mul_log_div s u hu, Complex.real_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
    Complex.ofReal_cpow (sub_pos.mpr hu.2).le, Complex.ofReal_sub, Complex.ofReal_one]
  have heq : (n : ℂ) + s - 1 = ((n : ℂ) - 1) + s := by ring
  have heq' : (n : ℂ) - s - 1 = ((n : ℂ) - 1) + -s := by ring
  rw [heq, heq', Complex.cpow_add _ _ hu0, Complex.cpow_add _ _ hv0]
  ring

/-- The complex moment generating function on its full convergence strip. -/
theorem integral_complex_exp_mul_log_beta {n : ℝ} (hn : 0 < n) (s : ℂ)
    (hs : |s.re| < n) :
    ∫ u : ℝ, Complex.exp (s * (Real.log (u / (1 - u)) : ℂ)) ∂betaMeasure n n =
      Complex.Gamma ((n : ℂ) + s) * Complex.Gamma ((n : ℂ) - s) /
        Complex.Gamma (n : ℂ) ^ 2 := by
  have hs' := abs_lt.mp hs
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hn hn]
  have hint : (∫ u in Ioo (0 : ℝ) 1,
      (u ^ (n - 1) * (1 - u) ^ (n - 1)) •
        Complex.exp (s * (Real.log (u / (1 - u)) : ℂ))) =
      Complex.betaIntegral ((n : ℂ) + s) ((n : ℂ) - s) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact beta_kernel_mul_complex_exp n u s hu
  rw [hint, Complex.betaIntegral_eq_Gamma_mul_div _ _ (by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith) (by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith)]
  have heq : (n : ℂ) + s + ((n : ℂ) - s) = (n + n : ℝ) := by push_cast; ring
  rw [heq, ProbabilityTheory.beta, Complex.real_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, ← Complex.Gamma_ofReal]
  have hgn : Complex.Gamma (n : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos hn).ne'
  have hg2n : Complex.Gamma ((n + n : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos (add_pos hn hn)).ne'
  have hg2n' : Complex.Gamma ((n * (1 + 1) : ℝ) : ℂ) ≠ 0 := by
    simpa only [mul_add, mul_one] using hg2n
  field_simp [hgn, hg2n, hg2n']

/-- The cosine normalization is the positive squared gamma ratio. -/
theorem integral_cos_mul_log_beta {n : ℝ} (hn : 0 < n) (k : ℝ) :
    ∫ u : ℝ, Real.cos (k * Real.log (u / (1 - u))) ∂betaMeasure n n =
      ‖Complex.Gamma ((n : ℂ) + Complex.I * k)‖ ^ 2 / Real.Gamma n ^ 2 := by
  have := isProbabilityMeasureBeta hn hn
  let f : ℝ → ℂ := fun u =>
    Complex.exp ((Complex.I * k) * (Real.log (u / (1 - u)) : ℂ))
  have hm : Measurable (fun u : ℝ => Real.log (u / (1 - u))) :=
    Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))
  have hmf : Measurable f := by
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm))
  have hi : Integrable f (betaMeasure n n) := by
    refine (integrable_const (1 : ℝ)).mono' hmf.aestronglyMeasurable ?_
    filter_upwards [] with u
    simp only [f, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
      Real.exp_zero, le_refl]
  have h := integral_complex_exp_mul_log_beta hn (Complex.I * k) (by simpa using hn)
  have hc : Complex.Gamma ((n : ℂ) - Complex.I * k) =
      (starRingEnd ℂ) (Complex.Gamma ((n : ℂ) + Complex.I * k)) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.Gamma_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_div] at h
  have hre := integral_re hi
  change (∫ u : ℝ, (f u).re ∂betaMeasure n n) = (∫ u : ℝ, f u ∂betaMeasure n n).re
    at hre
  have heval (u : ℝ) : (f u).re = Real.cos (k * Real.log (u / (1 - u))) := by
    simp only [f, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      mul_zero, zero_add, Real.exp_zero]
  simp only [heval] at hre
  rw [show (∫ u : ℝ, f u ∂betaMeasure n n) = _ from h, Complex.ofReal_re] at hre
  exact hre

/-- The normalization `ρ_n = E cos(k Y_n)` is strictly positive on every positive beta row. -/
theorem integral_cos_mul_log_beta_pos {n : ℝ} (hn : 0 < n) (k : ℝ) :
    0 < ∫ u : ℝ, Real.cos (k * Real.log (u / (1 - u))) ∂betaMeasure n n := by
  rw [integral_cos_mul_log_beta hn k]
  apply div_pos
  · apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    apply Complex.Gamma_ne_zero_of_re_pos
    simpa using hn
  · exact sq_pos_of_pos (Real.Gamma_pos_of_pos hn)

end RealRooted.QuadraticLah
