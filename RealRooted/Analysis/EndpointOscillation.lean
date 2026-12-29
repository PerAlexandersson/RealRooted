module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Oscillatory integrals with an arcsine measure

An increasing phase `Φ` and a nondecreasing integration-by-parts weight `A μ / Φ'` give a lower
bound for the oscillatory integral `∫ A(τ) cos Φ(τ) μ(τ) dτ` against the arcsine density
`μ = (2 / π) P' / √(1 - P²)`. All coordinate, amplitude and phase conditions are explicit.

* `abs_intervalIntegral_mul_cos_le_two_mul`: integration by parts on a compact window with a
  nondecreasing `C¹` weight `B = A μ / Φ'` gives `|∫ A cos Φ μ| ≤ 2 B(t)`;
* `abs_intervalIntegral_le_of_forall_Ioo`: passage to an improper integral at the left end;
* `le_neg_one_pow_mul_setIntegral_cos_arcsine`: the lower bound, in terms of the lower envelope
  `endpointCosineEnvelope c ε` of the endpoint cosine window;
* `riemann_sum_le_endpointCosineEnvelope`: a lower Riemann sum, uniform in `c`, bounds the
  remaining one-dimensional integral, so that it can be certified numerically.

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowEndpointOscillation.lean`).
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace RealRooted

/-- Lower envelope of the endpoint cosine window. -/
def endpointCosineEnvelope (c ε : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..((π / 2 + c) / (1 + ε)),
    min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) * ψ ^ (-(1 / 2 : ℝ))

private lemma endpoint_min_cos_nonneg {c ε ψ : ℝ} (hc1 : c < π / 2) (hε0 : 0 < ε)
    (hε1 : ε < 1) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ (π / 2 + c) / (1 + ε)) :
    0 ≤ min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) := by
  have h1 : (1 + ε) * ψ ≤ π / 2 + c := by
    rw [le_div_iff₀ (by linarith)] at hψ1; linarith
  have h2 : (1 - ε) * ψ ≤ (1 + ε) * ψ := by nlinarith
  have h3 : 0 ≤ (1 - ε) * ψ := mul_nonneg (by linarith) hψ0
  apply le_min
  · apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith
  · apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith

private lemma endpoint_min_cos_integrableOn (c ε X : ℝ) :
    IntegrableOn (fun ψ => min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) *
      ψ ^ (-(1 / 2 : ℝ))) (Ioc 0 X) := by
  have hg : IntegrableOn (fun ψ : ℝ => ψ ^ (-(1 / 2 : ℝ))) (Ioc 0 X) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := X) (by norm_num)).1
  refine hg.mono' ?_ ?_
  · exact (by fun_prop : Measurable (fun ψ : ℝ => min (cos (c - (1 + ε) * ψ))
      (cos (c - (1 - ε) * ψ)) * ψ ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall ?_)
    intro ψ hψ
    have hp : 0 ≤ ψ ^ (-(1 / 2 : ℝ)) := rpow_nonneg hψ.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    have : |min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ))| ≤ 1 := by
      rw [abs_le]; constructor
      · exact le_min (neg_one_le_cos _) (neg_one_le_cos _)
      · exact (min_le_left _ _).trans (cos_le_one _)
    nlinarith

private lemma endpointCosineEnvelope_ofReal {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < π / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ endpointCosineEnvelope c ε ∧ ENNReal.ofReal (endpointCosineEnvelope c ε) =
      ∫⁻ ψ in Ioo 0 ((π / 2 + c) / (1 + ε)),
        ENNReal.ofReal (min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) *
          ψ ^ (-(1 / 2 : ℝ))) := by
  have hX : 0 ≤ (π / 2 + c) / (1 + ε) := by have := pi_pos; positivity
  have hnn : ∀ ψ ∈ Ioc 0 ((π / 2 + c) / (1 + ε)), 0 ≤ min (cos (c - (1 + ε) * ψ))
      (cos (c - (1 - ε) * ψ)) * ψ ^ (-(1 / 2 : ℝ)) := fun ψ hψ =>
    mul_nonneg (endpoint_min_cos_nonneg hc1 hε0 hε1 hψ.1.le hψ.2) (rpow_nonneg hψ.1.le _)
  have hm : endpointCosineEnvelope c ε = ∫ ψ in Ioc 0 ((π / 2 + c) / (1 + ε)),
      min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) * ψ ^ (-(1 / 2 : ℝ)) := by
    rw [endpointCosineEnvelope, intervalIntegral.integral_of_le hX]
  refine ⟨?_, ?_⟩
  · rw [hm]; exact setIntegral_nonneg measurableSet_Ioc hnn
  · rw [hm, ofReal_integral_eq_lintegral_ofReal (endpoint_min_cos_integrableOn c ε _)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hnn))]
    exact setLIntegral_congr Ioo_ae_eq_Ioc.symm


/-- Integration by parts on a compact window `[a', t]` with a nondecreasing `C¹` weight
`B = A μ / Φ'`: `|∫ A cos Φ μ| ≤ 2 B(t)`. -/
theorem abs_intervalIntegral_mul_cos_le_two_mul {a' t : ℝ} (h : a' ≤ t)
    {A μ Φ Φ' : ℝ → ℝ}
    (hBd : ∀ τ ∈ Icc a' t, DifferentiableAt ℝ (fun τ => A τ * μ τ / Φ' τ) τ)
    (hBm : ∀ τ ∈ Icc a' t, 0 ≤ deriv (fun τ => A τ * μ τ / Φ' τ) τ)
    (hB0 : 0 ≤ A a' * μ a' / Φ' a')
    (hΦ : ∀ τ ∈ Icc a' t, HasDerivAt Φ (Φ' τ) τ) (hΦ'c : ContinuousOn Φ' (Icc a' t))
    (hΦ' : ∀ τ ∈ Icc a' t, Φ' τ ≠ 0) :
    |∫ τ in a'..t, A τ * cos (Φ τ) * μ τ| ≤ 2 * (A t * μ t / Φ' t) := by
  set B : ℝ → ℝ := fun τ => A τ * μ τ / Φ' τ with hBdef
  have hI : Icc a' t = uIcc a' t := (uIcc_of_le h).symm
  have hu : ∀ x ∈ uIcc a' t, HasDerivAt B (deriv B x) x := fun x hx =>
    (hBd x (hI ▸ hx)).hasDerivAt
  have hBc : ContinuousOn B (uIcc a' t) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hu' : IntervalIntegrable (deriv B) volume a' t :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg hBc
      (fun x hx => hu x (Ioo_subset_Icc_self (by simpa [uIcc, h] using hx) |> fun hx' => by
        simpa [uIcc_of_le h] using hx'))
      (fun x hx => hBm x (Ioo_subset_Icc_self (by simpa [h] using hx)))
  have hv : ∀ x ∈ uIcc a' t, HasDerivAt (fun τ => sin (Φ τ)) (cos (Φ x) * Φ' x) x :=
    fun x hx => (hΦ x (hI ▸ hx)).sin
  have hΦc : ContinuousOn Φ (Icc a' t) := fun x hx =>
    (hΦ x hx).continuousAt.continuousWithinAt
  have hv' : IntervalIntegrable (fun x => cos (Φ x) * Φ' x) volume a' t := by
    apply ContinuousOn.intervalIntegrable
    rw [← hI]
    exact (continuous_cos.comp_continuousOn hΦc).mul hΦ'c
  have heq : ∫ τ in a'..t, A τ * cos (Φ τ) * μ τ =
      ∫ τ in a'..t, B τ * (cos (Φ τ) * Φ' τ) := by
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    have := hΦ' τ (hI ▸ hτ)
    simp only [hBdef]
    field_simp
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'
  have hnorm : ‖∫ x in a'..t, deriv B x * sin (Φ x)‖ ≤ ∫ x in a'..t, deriv B x := by
    refine intervalIntegral.norm_integral_le_of_norm_le h (Filter.Eventually.of_forall
      (fun x hx => ?_)) hu'
    have h0 := hBm x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (abs_sin_le_one _)
  rw [Real.norm_eq_abs] at hnorm
  have hBt : 0 ≤ B t := by
    have : 0 ≤ ∫ x in a'..t, deriv B x :=
      intervalIntegral.integral_nonneg h (fun x hx => hBm x hx)
    linarith
  rw [heq, ibp]
  change |B t * sin (Φ t) - B a' * sin (Φ a') - _| ≤ 2 * B t
  have hs1 := abs_le.1 (abs_sin_le_one (Φ t))
  have hs2 := abs_le.1 (abs_sin_le_one (Φ a'))
  have hn := abs_le.1 hnorm
  have e1 := mul_nonneg hBt (by linarith : 0 ≤ 1 - sin (Φ t))
  have e2 := mul_nonneg hBt (by linarith : 0 ≤ 1 + sin (Φ t))
  have e3 := mul_nonneg hB0 (by linarith : 0 ≤ 1 - sin (Φ a'))
  have e4 := mul_nonneg hB0 (by linarith : 0 ≤ 1 + sin (Φ a'))
  rw [abs_le]; constructor <;> nlinarith

/-- Passing to the improper integral at the left end: a bound on `|∫_{a'}^t f|` for all
`a' ∈ (a, t)` holds for `a' = a`. -/
theorem abs_intervalIntegral_le_of_forall_Ioo {a t C : ℝ} (hat : a < t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a t)) (h : ∀ a' ∈ Ioo a t, |∫ τ in a'..t, f τ| ≤ C) :
    |∫ τ in a..t, f τ| ≤ C := by
  have hf' : IntegrableOn f (uIcc a t) := by
    rw [uIcc_of_le hat.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hf' a left_mem_uIcc
  rw [uIcc_of_le hat.le] at hc
  have hc' : ContinuousWithinAt (fun x => ∫ τ in x..t, f τ) (Ioi a) a :=
    hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioo_mem_nhdsGT hat) Ioo_subset_Icc_self)
  have ht := (continuous_abs.continuousAt.tendsto).comp hc'.tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hat] with x hx
  exact h x hx


private lemma endpoint_rpow_bound {z ψ : ℝ} (hz : 0 < z) (hψ : 0 < ψ) (h2z : 0 < 2 * z - ψ) :
    (1 / √(2 * z)) * ψ ^ (-(1 / 2 : ℝ)) ≤ 1 / √(ψ * (2 * z - ψ)) := by
  have e : (1 / √(2 * z)) * ψ ^ (-(1 / 2 : ℝ)) = 1 / √(2 * z * ψ) := by
    rw [rpow_neg hψ.le, ← sqrt_eq_rpow, sqrt_mul (by positivity) ψ]
    have := sqrt_pos.2 hψ
    have := sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * z)
    field_simp
  rw [e]
  exact one_div_le_one_div_of_le (sqrt_pos.2 (mul_pos hψ h2z))
    (sqrt_le_sqrt (by nlinarith))

private lemma endpoint_subst_identity {z P P' K m : ℝ} (hz : 0 < z) (hP' : 0 < P') (hP1 : P < 1)
    (hP0 : -1 < P) :
    |z * -P'| * (K * (2 / π) * (m / √(z * (1 - P) * (2 * z - z * (1 - P))))) =
      K * m * (2 / π * P' / √(1 - P ^ 2)) := by
  have hs1 : 0 < √(1 - P ^ 2) := sqrt_pos.2 (by nlinarith)
  have hsq : √(z * (1 - P) * (2 * z - z * (1 - P))) = z * √(1 - P ^ 2) := by
    have : z * (1 - P) * (2 * z - z * (1 - P)) = z ^ 2 * (1 - P ^ 2) := by ring
    rw [this, sqrt_mul (sq_nonneg z), sqrt_sq hz.le]
  rw [hsq, abs_of_neg (mul_neg_of_pos_of_neg hz (neg_lt_zero.2 hP'))]
  have := pi_pos
  field_simp

/-- **Lower bound for an oscillatory integral against an arcsine density.**  Let `P` increase
from `0` to `1` on `[a, b]`, let `μ = (2 / π) P' / √(1 - P²)`, and let the phase `Φ` increase to
`Φ b = k π + c` with `Φ' / P'` within `ε z` of `z` near the right end.  If the weight
`A μ / Φ'` is nondecreasing and `A` is `κ`-almost increasing and bounded below by `Alo`, then
`(-1)ᵏ ∫ A cos Φ μ` is at least an explicit multiple of `κ · endpointCosineEnvelope c ε`
minus an integration-by-parts error. -/
theorem le_neg_one_pow_mul_setIntegral_cos_arcsine {a b : ℝ} (hab : a < b) {k : ℕ}
    {c z ε κ Alo : ℝ}
    {A Φ Φ' μ P P' : ℝ → ℝ}
    -- the parametrisation `p = P τ` and the arcsine density
    (hPc : ContinuousOn P (Icc a b)) (hP : ∀ τ ∈ Ioo a b, HasDerivAt P (P' τ) τ)
    (hP' : ∀ τ ∈ Ioo a b, 0 < P' τ) (hPa : P a = 0) (hPb : P b = 1)
    (hμ : ∀ τ ∈ Ioo a b, μ τ = 2 / π * P' τ / √(1 - P τ ^ 2))
    -- the phase
    (hΦc : ContinuousOn Φ (Icc a b)) (hΦ : ∀ τ ∈ Ioo a b, HasDerivAt Φ (Φ' τ) τ)
    (hΦ'c : ContinuousOn Φ' (Ioo a b)) (hΦ' : ∀ τ ∈ Ioo a b, 0 < Φ' τ)
    (hΦb : Φ b = k * π + c) (hc0 : 0 < c) (hc1 : c < π / 2)
    -- the IBP weight
    (hBd : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ (fun τ => A τ * μ τ / Φ' τ) τ)
    (hB : MonotoneOn (fun τ => A τ * μ τ / Φ' τ) (Ioo a b))
    -- the window `|Φ_p - z| ≤ ε z` on `p ≥ p** = 1 - (π/2 + c)/(z(1-ε))`
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hz : 0 < z)
    (hwin : ∀ τ ∈ Ioo a b, 1 - (π / 2 + c) / (z * (1 - ε)) ≤ P τ →
      |Φ' τ / P' τ - z| ≤ ε * z)
    (hψ : (π / 2 + c) / (1 + ε) < z)
    -- the amplitude
    (hA0 : ∀ τ ∈ Ioo a b, 0 ≤ A τ)
    (hAmono : ∀ τ ∈ Ioo a b, ∀ τ' ∈ Ioo a b, τ ≤ τ' → κ * A τ ≤ A τ')
    (hκ : 0 ≤ κ) (hAlo : ∀ τ ∈ Ioo a b, Alo ≤ A τ)
    (hbr : 0 ≤ κ * endpointCosineEnvelope c ε - 2 / ((1 - ε) *
      √((π / 2 + c) / (1 + ε) * (1 - (π / 2 + c) / (1 + ε) / (2 * z)))))
    (hint : IntegrableOn (fun τ => A τ * cos (Φ τ) * μ τ) (Ioo a b)) :
    2 / π * Alo * (1 / √(2 * z)) * (κ * endpointCosineEnvelope c ε - 2 / ((1 - ε) *
        √((π / 2 + c) / (1 + ε) * (1 - (π / 2 + c) / (1 + ε) / (2 * z))))) ≤
      (-1 : ℝ) ^ k * ∫ τ in Ioo a b, A τ * cos (Φ τ) * μ τ := by
  have hpi := pi_pos
  set ψs := (π / 2 + c) / (1 + ε) with hψs
  have hψs0 : 0 < ψs := by positivity
  set ps := 1 - ψs / z with hps
  have hps0 : 0 < ps := by
    have : ψs / z < 1 := (div_lt_one hz).2 hψ
    linarith
  have hps1 : ps < 1 := by have : 0 < ψs / z := by positivity
                           linarith
  have hpp : 1 - (π / 2 + c) / (z * (1 - ε)) ≤ ps := by
    have : ψs / z ≤ (π / 2 + c) / (z * (1 - ε)) := by
      rw [hψs, div_div, mul_comm (1 + ε) z]
      exact div_le_div_of_nonneg_left (by linarith) (mul_pos hz (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hz.le)
    linarith
  -- `P` is strictly increasing
  have hPmono : StrictMonoOn P (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hPc
    (fun x hx => by
      rw [interior_Icc] at hx; rw [(hP x hx).deriv]; exact hP' x hx)
  -- the splitting point `τ*`, `P τ* = p*`
  obtain ⟨ts, hts, hPts⟩ : ∃ ts ∈ Ioo a b, P ts = ps :=
    intermediate_value_Ioo hab.le hPc ⟨by rw [hPa]; exact hps0, by rw [hPb]; exact hps1⟩
  -- window in multiplicative form
  have hwin' : ∀ τ ∈ Ioo a b, ps ≤ P τ →
      z * (1 - ε) * P' τ ≤ Φ' τ ∧ Φ' τ ≤ z * (1 + ε) * P' τ := by
    intro τ hτ hpτ
    have h := abs_le.1 (hwin τ hτ (hpp.trans hpτ))
    have hP0 := hP' τ hτ
    constructor
    · have : z - ε * z ≤ Φ' τ / P' τ := by linarith [h.1]
      rw [le_div_iff₀ hP0] at this; linarith
    · have : Φ' τ / P' τ ≤ z + ε * z := by linarith [h.2]
      rw [div_le_iff₀ hP0] at this; linarith
  -- bounds on `ψ_true = Φ(b) - Φ(τ)` on `[τ*, b)`
  have hψt : ∀ τ ∈ Ico ts b, z * (1 - ε) * (1 - P τ) ≤ Φ b - Φ τ ∧
      Φ b - Φ τ ≤ z * (1 + ε) * (1 - P τ) := by
    intro τ hτ
    have hsub : Icc τ b ⊆ Icc a b := Icc_subset_Icc (hts.1.trans_le hτ.1).le le_rfl
    have hint' : ∀ x ∈ interior (Icc τ b), x ∈ Ioo a b ∧ ps ≤ P x := by
      intro x hx
      rw [interior_Icc] at hx
      have hxab : x ∈ Ioo a b := ⟨(hts.1.trans_le hτ.1).trans hx.1, hx.2⟩
      refine ⟨hxab, ?_⟩
      rw [← hPts]
      exact hPmono.le_iff_le ⟨hts.1.le, hts.2.le⟩ (Ioo_subset_Icc_self hxab) |>.2
        (hτ.1.trans hx.1.le)
    have hm1 : MonotoneOn (fun x => Φ x - z * (1 - ε) * P x) (Icc τ b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ b)
        ((hΦc.mono hsub).sub ((hPc.mono hsub).const_smul (z * (1 - ε)))) ?_ ?_
      · intro x hx
        obtain ⟨hxab, -⟩ := hint' x hx
        exact (((hΦ x hxab).sub ((hP x hxab).const_mul _))).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨hxab, hpx⟩ := hint' x hx
        have hd : HasDerivAt (fun x => Φ x - z * (1 - ε) * P x)
            (Φ' x - z * (1 - ε) * P' x) x := (hΦ x hxab).sub ((hP x hxab).const_mul _)
        rw [hd.deriv]
        linarith [(hwin' x hxab hpx).1]
    have hm2 : MonotoneOn (fun x => z * (1 + ε) * P x - Φ x) (Icc τ b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ b)
        (((hPc.mono hsub).const_smul (z * (1 + ε))).sub (hΦc.mono hsub)) ?_ ?_
      · intro x hx
        obtain ⟨hxab, -⟩ := hint' x hx
        exact ((((hP x hxab).const_mul _)).sub (hΦ x hxab)).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨hxab, hpx⟩ := hint' x hx
        have hd : HasDerivAt (fun x => z * (1 + ε) * P x - Φ x)
            (z * (1 + ε) * P' x - Φ' x) x := ((hP x hxab).const_mul _).sub (hΦ x hxab)
        rw [hd.deriv]
        linarith [(hwin' x hxab hpx).2]
    have hτb : τ ≤ b := hτ.2.le
    have e1 := hm1 (left_mem_Icc.2 hτb) (right_mem_Icc.2 hτb) hτb
    have e2 := hm2 (left_mem_Icc.2 hτb) (right_mem_Icc.2 hτb) hτb
    simp only [hPb] at e1 e2
    constructor <;> nlinarith
  -- the IBP weight
  set Bf : ℝ → ℝ := fun τ => A τ * μ τ / Φ' τ with hBf
  have hμ0 : ∀ τ ∈ Ioo a b, 0 ≤ μ τ := fun τ hτ => by
    rw [hμ τ hτ]; exact div_nonneg (mul_nonneg (by positivity) (hP' τ hτ).le) (sqrt_nonneg _)
  have hB0 : ∀ τ ∈ Ioo a b, 0 ≤ Bf τ := fun τ hτ =>
    div_nonneg (mul_nonneg (hA0 τ hτ) (hμ0 τ hτ)) (hΦ' τ hτ).le
  have hBm : ∀ τ ∈ Ioo a b, 0 ≤ deriv Bf τ := fun τ hτ => by
    rw [← derivWithin_of_isOpen isOpen_Ioo hτ]; exact hB.derivWithin_nonneg
  -- step 2: the IBP part on `(a, τ*]`
  have hIBP : |∫ τ in Ioc a ts, A τ * cos (Φ τ) * μ τ| ≤ 2 * Bf ts := by
    rw [← intervalIntegral.integral_of_le hts.1.le]
    refine abs_intervalIntegral_le_of_forall_Ioo hts.1
      (hint.mono_set (Ioc_subset_Ioo_right hts.2)) ?_
    intro a' ha'
    have hsub : Icc a' ts ⊆ Ioo a b := Icc_subset_Ioo ha'.1 hts.2
    exact abs_intervalIntegral_mul_cos_le_two_mul ha'.2.le (fun τ hτ => hBd τ (hsub hτ))
      (fun τ hτ => hBm τ (hsub hτ)) (hB0 a' (hsub (left_mem_Icc.2 ha'.2.le)))
      (fun τ hτ => hΦ τ (hsub hτ)) (hΦ'c.mono hsub)
      (fun τ hτ => (hΦ' τ (hsub hτ)).ne')
  -- step 6: the weight at `τ*`
  have hQ : 0 < √(1 - ps ^ 2) := sqrt_pos.2 (by nlinarith)
  have hid : √(1 - ps ^ 2) * z = √(2 * z) * √(ψs * (1 - ψs / (2 * z))) := by
    have : √(2 * z) * √(ψs * (1 - ψs / (2 * z))) = √((1 - ps ^ 2) * z ^ 2) := by
      rw [← sqrt_mul (by positivity)]; congr 1; rw [hps]; field_simp; ring
    rw [this, sqrt_mul' _ (sq_nonneg z), sqrt_sq hz.le]
  have hW : 0 < √(ψs * (1 - ψs / (2 * z))) := by
    rw [← mul_lt_mul_iff_of_pos_left (sqrt_pos.2 (by positivity : (0:ℝ) < 2 * z)), ← hid,
      mul_zero]
    positivity
  have hBts : Bf ts ≤ A ts * (2 / π) * (1 / √(2 * z)) /
      ((1 - ε) * √(ψs * (1 - ψs / (2 * z)))) := by
    have hR : A ts * (2 / π) * (1 / √(2 * z)) / ((1 - ε) * √(ψs * (1 - ψs / (2 * z)))) =
        A ts * (2 / π) * (P' ts / (√(1 - ps ^ 2) * (z * (1 - ε) * P' ts))) := by
      have : √(ψs * (1 - ψs / (2 * z))) = √(1 - ps ^ 2) * z / √(2 * z) := by
        rw [hid]; field_simp
      have h2z : 0 < √(2 * z) := sqrt_pos.2 (by positivity)
      have hP0 := (hP' ts hts).ne'
      rw [this]; field_simp
    have hL : Bf ts = A ts * (2 / π) * (P' ts / (√(1 - ps ^ 2) * Φ' ts)) := by
      simp only [hBf]; rw [hμ ts hts, hPts]
      have := (hΦ' ts hts).ne'
      field_simp
    rw [hR, hL]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 ts hts) (by positivity))
    refine div_le_div_of_nonneg_left (hP' ts hts).le (mul_pos hQ (mul_pos (mul_pos hz (by linarith))
      (hP' ts hts))) ?_
    exact mul_le_mul_of_nonneg_left (hwin' ts hts hPts.ge).1 hQ.le
  -- steps 3-5: the main part on `(τ*, b)`
  set K0 := κ * A ts with hK0
  have hK00 : 0 ≤ K0 := mul_nonneg hκ (hA0 ts hts)
  have hsab : Ioo ts b ⊆ Ioo a b := Ioo_subset_Ioo_left hts.1.le
  set m : ℝ → ℝ := fun ψ => min (cos (c - (1 + ε) * ψ)) (cos (c - (1 - ε) * ψ)) with hm
  have hPτ : ∀ τ ∈ Ioo ts b, ps < P τ ∧ P τ < 1 := by
    intro τ hτ
    have h1 := hPmono ⟨hts.1.le, hts.2.le⟩ (Ioo_subset_Icc_self (hsab hτ)) hτ.1
    have h2 := hPmono (Ioo_subset_Icc_self (hsab hτ)) ⟨hab.le, le_rfl⟩ hτ.2
    rw [hPts] at h1; rw [hPb] at h2
    exact ⟨h1, h2⟩
  have hpt : ∀ τ ∈ Ioo ts b, K0 * m (z * (1 - P τ)) * μ τ ≤
      (-1) ^ k * (A τ * cos (Φ τ) * μ τ) := by
    intro τ hτ
    have hτab := hsab hτ
    obtain ⟨h1, h2⟩ := hPτ τ hτ
    have hψ0 : 0 < z * (1 - P τ) := mul_pos hz (by linarith)
    have hψ1 : z * (1 - P τ) < ψs := by
      have : 1 - P τ < ψs / z := by linarith
      rwa [lt_div_iff₀ hz, mul_comm] at this
    obtain ⟨t1, t2⟩ := hψt τ ⟨hτ.1.le, hτ.2⟩
    have hF : (-1) ^ k * (A τ * cos (Φ τ) * μ τ) =
        A τ * cos (c - (Φ b - Φ τ)) * μ τ := by
      have : c - (Φ b - Φ τ) = Φ τ - k * π := by rw [hΦb]; ring
      rw [this, cos_sub_nat_mul_pi]; ring
    have hlo : (1 + ε) * (z * (1 - P τ)) ≤ π / 2 + c := by
      have : (1 + ε) * (z * (1 - P τ)) ≤ (1 + ε) * ψs :=
        mul_le_mul_of_nonneg_left hψ1.le (by linarith)
      rw [hψs, mul_div_cancel₀ _ (by linarith : (1 + ε) ≠ 0)] at this; exact this
    have hcos : m (z * (1 - P τ)) ≤ cos (c - (Φ b - Φ τ)) := by
      simp only [hm]
      have e1 : z * (1 - ε) * (1 - P τ) = (1 - ε) * (z * (1 - P τ)) := by ring
      have e2 : z * (1 + ε) * (1 - P τ) = (1 + ε) * (z * (1 - P τ)) := by ring
      have e3 : 0 ≤ (1 - ε) * (z * (1 - P τ)) := mul_nonneg (by linarith) hψ0.le
      have e4 : 0 ≤ ε * (z * (1 - P τ)) := mul_nonneg hε0.le hψ0.le
      have e5 : (1 + ε) * (z * (1 - P τ)) = (1 - ε) * (z * (1 - P τ)) +
        2 * (ε * (z * (1 - P τ))) := by ring
      rw [e1] at t1; rw [e2] at t2
      refine strictConcaveOn_cos_Icc.concaveOn.min_le_of_mem_Icc ?_ ?_ ?_
      · constructor <;> linarith
      · constructor <;> linarith
      · constructor <;> linarith
    have hm0 : 0 ≤ m (z * (1 - P τ)) :=
      endpoint_min_cos_nonneg hc1 hε0 (by linarith) hψ0.le hψ1.le
    rw [hF]
    refine mul_le_mul_of_nonneg_right ?_ (hμ0 τ hτab)
    exact mul_le_mul (hAmono ts hts τ hτab hτ.1.le) hcos hm0 (hA0 τ hτab)
  have hFint : IntegrableOn (fun τ => (-1) ^ k * (A τ * cos (Φ τ) * μ τ)) (Ioo ts b) :=
    (hint.mono_set hsab).const_mul _
  have hF0 : ∀ τ ∈ Ioo ts b, 0 ≤ (-1) ^ k * (A τ * cos (Φ τ) * μ τ) := fun τ hτ =>
    le_trans (mul_nonneg (mul_nonneg hK00
      (endpoint_min_cos_nonneg hc1 hε0 (by linarith)
        (mul_pos hz (by linarith [(hPτ τ hτ).2])).le
        (by have := (hPτ τ hτ).1
            have : 1 - P τ < ψs / z := by linarith
            rw [lt_div_iff₀ hz, mul_comm] at this; exact this.le)))
      (hμ0 τ (hsab hτ))) (hpt τ hτ)
  obtain ⟨hmf0, hmf⟩ :=
    endpointCosineEnvelope_ofReal (c := c) (ε := ε) hc0.le hc1 hε0 (by linarith)
  have hmain : K0 * (2 / π) * (1 / √(2 * z)) * endpointCosineEnvelope c ε ≤
      ∫ τ in Ioo ts b, (-1) ^ k * (A τ * cos (Φ τ) * μ τ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo hF0),
      ofReal_integral_eq_lintegral_ofReal hFint
        ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hF0))]
    have hC : 0 ≤ K0 * (2 / π) * (1 / √(2 * z)) := by positivity
    -- the substitution `ψ = z (1 - P τ)`
    set g : ℝ → ℝ := fun τ => z * (1 - P τ) with hg
    have hg' : ∀ τ ∈ Ioo ts b, HasDerivWithinAt g (z * -P' τ) (Ioo ts b) τ := fun τ hτ =>
      (((hP τ (hsab hτ)).const_sub 1).const_mul z).hasDerivWithinAt
    have hginj : InjOn g (Ioo ts b) := by
      intro x hx y hy hxy
      simp only [hg] at hxy
      have : P x = P y := by
        have := mul_left_cancel₀ hz.ne' hxy; linarith
      exact hPmono.injOn (Ioo_subset_Icc_self (hsab hx)) (Ioo_subset_Icc_self (hsab hy)) this
    have himg : Ioo 0 ψs ⊆ g '' Ioo ts b := by
      intro y hy
      have hyP : 1 - y / z ∈ Ioo (P ts) (P b) := by
        rw [hPts, hPb, hps]
        have h1 : y / z < ψs / z := div_lt_div_of_pos_right hy.2 hz
        have h2 : 0 < y / z := div_pos hy.1 hz
        constructor <;> linarith
      obtain ⟨τ, hτ, hPτ'⟩ := intermediate_value_Ioo hts.2.le
        (hPc.mono (Icc_subset_Icc hts.1.le le_rfl)) hyP
      refine ⟨τ, hτ, ?_⟩
      simp only [hg, hPτ']; field_simp; ring
    calc ENNReal.ofReal (K0 * (2 / π) * (1 / √(2 * z)) * endpointCosineEnvelope c ε)
        = ∫⁻ ψ in Ioo 0 ψs, ENNReal.ofReal (K0 * (2 / π) * (1 / √(2 * z)) *
            (m ψ * ψ ^ (-(1 / 2 : ℝ)))) := by
          rw [ENNReal.ofReal_mul hC, hmf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo (fun ψ hψ => ?_)
          rw [← ENNReal.ofReal_mul hC]
      _ ≤ ∫⁻ ψ in Ioo 0 ψs,
            ENNReal.ofReal (K0 * (2 / π) * (m ψ / √(ψ * (2 * z - ψ)))) := by
          refine setLIntegral_mono' measurableSet_Ioo (fun ψ hψ => ENNReal.ofReal_le_ofReal ?_)
          have hm0 : 0 ≤ m ψ := endpoint_min_cos_nonneg hc1 hε0 (by linarith) hψ.1.le hψ.2.le
          have h2z : 0 < 2 * z - ψ := by linarith [hψ.2]
          have hle := endpoint_rpow_bound hz hψ.1 h2z
          have := mul_le_mul_of_nonneg_left hle
            (mul_nonneg (mul_nonneg hK00 (by positivity : (0 : ℝ) ≤ 2 / π)) hm0)
          calc K0 * (2 / π) * (1 / √(2 * z)) * (m ψ * ψ ^ (-(1 / 2 : ℝ)))
              = K0 * (2 / π) * m ψ * ((1 / √(2 * z)) * ψ ^ (-(1 / 2 : ℝ))) := by ring
            _ ≤ K0 * (2 / π) * m ψ * (1 / √(ψ * (2 * z - ψ))) := this
            _ = K0 * (2 / π) * (m ψ / √(ψ * (2 * z - ψ))) := by ring
      _ ≤ ∫⁻ ψ in g '' Ioo ts b,
            ENNReal.ofReal (K0 * (2 / π) * (m ψ / √(ψ * (2 * z - ψ)))) :=
          lintegral_mono_set himg
      _ = ∫⁻ τ in Ioo ts b, ENNReal.ofReal |z * -P' τ| *
            ENNReal.ofReal (K0 * (2 / π) * (m (g τ) / √(g τ * (2 * z - g τ)))) :=
          lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hg' hginj _
      _ = ∫⁻ τ in Ioo ts b, ENNReal.ofReal (K0 * m (z * (1 - P τ)) * μ τ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo (fun τ hτ => ?_)
          rw [← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1
          obtain ⟨h1, h2⟩ := hPτ τ hτ
          rw [hμ τ (hsab hτ)]
          exact endpoint_subst_identity hz (hP' τ (hsab hτ)) h2 (by linarith)
      _ ≤ ∫⁻ τ in Ioo ts b, ENNReal.ofReal ((-1) ^ k * (A τ * cos (Φ τ) * μ τ)) :=
          setLIntegral_mono' measurableSet_Ioo
            (fun τ hτ => ENNReal.ofReal_le_ofReal (hpt τ hτ))
  -- assembly
  have hsplit : ∫ τ in Ioo a b, A τ * cos (Φ τ) * μ τ =
      (∫ τ in Ioc a ts, A τ * cos (Φ τ) * μ τ) +
        ∫ τ in Ioo ts b, A τ * cos (Φ τ) * μ τ := by
    rw [← Ioc_union_Ioo_eq_Ioo hts.1.le hts.2]
    refine setIntegral_union ?_ measurableSet_Ioo
      (hint.mono_set (Ioc_subset_Ioo_right hts.2)) (hint.mono_set hsab)
    exact Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'.1)
  have h1 : -(2 * Bf ts) ≤ (-1 : ℝ) ^ k * ∫ τ in Ioc a ts, A τ * cos (Φ τ) * μ τ := by
    have : |(-1 : ℝ) ^ k * ∫ τ in Ioc a ts, A τ * cos (Φ τ) * μ τ| ≤ 2 * Bf ts := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hIBP
    linarith [neg_abs_le ((-1 : ℝ) ^ k * ∫ τ in Ioc a ts, A τ * cos (Φ τ) * μ τ)]
  rw [hsplit, mul_add]
  rw [integral_const_mul] at hmain
  set W := √(ψs * (1 - ψs / (2 * z)))
  have hfin : 2 / π * A ts * (1 / √(2 * z)) *
      (κ * endpointCosineEnvelope c ε - 2 / ((1 - ε) * W)) =
      K0 * (2 / π) * (1 / √(2 * z)) * endpointCosineEnvelope c ε -
        2 * (A ts * (2 / π) * (1 / √(2 * z)) / ((1 - ε) * W)) := by
    rw [hK0]; ring
  have hlo : 2 / π * Alo * (1 / √(2 * z)) *
      (κ * endpointCosineEnvelope c ε - 2 / ((1 - ε) * W)) ≤
      2 / π * A ts * (1 / √(2 * z)) *
        (κ * endpointCosineEnvelope c ε - 2 / ((1 - ε) * W)) := by
    refine mul_le_mul_of_nonneg_right ?_ hbr
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (hAlo ts hts) (by positivity)
  linarith

/-- Soundness of the quadrature for `endpointCosineEnvelope`: with `ψ = s²`, the envelope is
`∫_0^{√ψ*} 2 min(cos(c-(1+ε)s²), cos(c-(1-ε)s²)) ds`.  The integrand is `≥ 0` on the whole
range and `ψ*` increases in `c`, so a lower Riemann sum on `[0, smax]`, `smax² ≤ ψ*(clo)`, with
piecewise lower bounds `m i` (from endpoint `cos` values by concavity) is uniform in `c`. -/
theorem riemann_sum_le_endpointCosineEnvelope {clo chi ε : ℝ} (N : ℕ) (hN : 0 < N)
    (hc0 : 0 < clo) (hc1 : chi < π / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {smax : ℝ}
    (hs0 : 0 < smax)
    (hs : smax ^ 2 ≤ (π / 2 + clo) / (1 + ε)) (m : ℕ → ℝ)
    (hm : ∀ i < N, ∀ cc ∈ Icc clo chi, ∀ s ∈ Icc (smax * i / N) (smax * (i + 1) / N),
      m i ≤ min (cos (cc - (1 + ε) * s ^ 2)) (cos (cc - (1 - ε) * s ^ 2))) :
    ∀ cc ∈ Icc clo chi,
      ∑ i ∈ Finset.range N, 2 * m i * (smax / N) ≤ endpointCosineEnvelope cc ε := by
  intro cc hcc
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set φ : ℝ → ℝ :=
    fun s => 2 * min (cos (cc - (1 + ε) * s ^ 2)) (cos (cc - (1 - ε) * s ^ 2)) with hφ
  have hφc : Continuous φ := by fun_prop
  have hsψ : smax ^ 2 ≤ (π / 2 + cc) / (1 + ε) :=
    hs.trans (div_le_div_of_nonneg_right (by linarith [hcc.1]) (by linarith))
  -- Riemann sum below the integral of `φ` on `[0, smax]`
  set x : ℕ → ℝ := fun i => smax * i / N with hx
  have hstep : ∀ i < N, 2 * m i * (smax / N) ≤ ∫ s in x i..x (i + 1), φ s := by
    intro i hi
    have hxi : x (i + 1) - x i = smax / N := by
      simp only [hx]; push_cast; field_simp; ring
    have hle : x i ≤ x (i + 1) := by linarith [div_pos hs0 hNr]
    have h1 : ∫ s in x i..x (i + 1), (2 * m i) = 2 * m i * (smax / N) := by
      rw [intervalIntegral.integral_const, hxi, smul_eq_mul, mul_comm]
    rw [← h1]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hφc.intervalIntegrable _ _) ?_
    intro s hs'
    have := hm i hi cc hcc s (by simpa [hx] using hs')
    simp only [hφ]; linarith
  have hsum :
      ∑ i ∈ Finset.range N, 2 * m i * (smax / N) ≤ ∫ s in (0 : ℝ)..smax, φ s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := φ) (μ := volume) (a := x)
      (n := N) (fun k _ => hφc.intervalIntegrable _ _)
    have hx0 : x 0 = 0 := by simp [hx]
    have hxN : x N = smax := by simp only [hx]; field_simp
    rw [hx0, hxN] at h
    rw [← h]
    exact Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.1 hi)
  refine hsum.trans ?_
  -- the integral of `φ` on `[0, smax]` is at most the envelope (substitution `ψ = s²`)
  obtain ⟨hmf0, hmf⟩ := endpointCosineEnvelope_ofReal (c := cc) (ε := ε)
    (by linarith [hcc.1]) (by linarith [hcc.2]) hε0 (by linarith)
  have hφnn : ∀ s ∈ Ioc 0 smax, 0 ≤ φ s := by
    intro s hs'
    have : s ^ 2 ≤ smax ^ 2 := pow_le_pow_left₀ hs'.1.le hs'.2 2
    have := endpoint_min_cos_nonneg (c := cc) (ε := ε) (ψ := s ^ 2) (by linarith [hcc.2]) hε0
      (by linarith) (sq_nonneg s) (by linarith)
    simp only [hφ]; linarith
  rw [← ENNReal.ofReal_le_ofReal_iff hmf0, hmf, intervalIntegral.integral_of_le hs0.le,
    ofReal_integral_eq_lintegral_ofReal (hφc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hφnn)),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  have himg : (fun s : ℝ => s ^ 2) '' Ioo 0 smax ⊆ Ioo 0 ((π / 2 + cc) / (1 + ε)) := by
    rintro _ ⟨s, hs', rfl⟩
    exact ⟨by have := hs'.1; positivity,
      lt_of_lt_of_le (pow_lt_pow_left₀ hs'.2 hs'.1.le two_ne_zero) hsψ⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set himg)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun s => 2 * s) (fun s _ => by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt)
    (fun s hs t ht hst => by
      simpa [hs.1.le, ht.1.le] using (sq_eq_sq₀ hs.1.le ht.1.le).1 hst)]
  refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs' => ?_)
  have hs0' : 0 < s := hs'.1
  have hrp : (s ^ 2) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [rpow_neg (sq_nonneg s), ← sqrt_eq_rpow, sqrt_sq hs0'.le]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hrp, abs_of_pos (by positivity)]
  congr 1
  simp only [hφ]
  field_simp

end RealRooted
