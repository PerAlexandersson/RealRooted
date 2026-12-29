module

public import RealRooted.Interlacing.QuadraticOrbitLimitMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The limiting root measure of the quadratic orbit at `ρ = 2`: the Marchenko–Pastur law

RealRooted issue #2114 states that for `ρ = 2` the limiting root measure `μ_2` of the orbit
`P 0 = 1`, `P (n + 1) = X P_n'' + 2 X P_n' + (X + γ) P_n` has density
`(1 / (2 π)) √((4 - y) / y)` on `(0, 4)` (the Marchenko–Pastur law of ratio one), and in §3 that
`μ_ρ` has support exactly `[0, b(ρ)]`.  At `ρ = 2` this explicit density gives the full support
without the analytic continuation of the Cauchy transform used in §3 of the issue.

* `quadraticOrbitLimitMoment_two_eq_catalan`: the limiting moments at `ρ = 2` are the Catalan
  numbers;
* `marchenkoPasturDensity`, `marchenkoPasturMeasure`: the law with density
  `(1 / (2 π)) √((4 - y) / y)` on `[0, 4]`; `integral_pow_marchenkoPasturMeasure`: its moments
  are the Catalan numbers; `marchenkoPasturMeasure_Ioo_pos`: it charges every open subinterval
  of `[0, 4]`;
* `IsQuadraticDifferentialOrbit.limit_eq_marchenkoPastur`: for `ρ = 2` and `γ ≥ 0`, every weak
  limit of the empirical root measures is the Marchenko–Pastur law (issue #2114, the density at
  `ρ = 2`);
* `IsQuadraticDifferentialOrbit.limit_Ioo_pos_of_two`: such a limit charges every open
  subinterval of `[0, 4]`, so its support is exactly `[0, 4] = [0, b(2)]` (issue #2114, §3 at
  `ρ = 2`).

At `ρ = 2` we have `q(u) = (1 - u)²`, and the differential equation
`u' (q(u) + t q'(u)) = q(u)` of the inverse series `u = ∑ m_k t ^ (k + 1)` (#2110) reduces to
`u = t + u²`, the functional equation of the Catalan generating function.  The moments of the
Marchenko–Pastur law are computed by the substitution `y = 4 sin² x` and Wallis' integrals.
-/

public section

open Filter Topology Set MeasureTheory
open scoped Real ENNReal

noncomputable section

namespace RealRooted

/-! ### The limiting moments at `ρ = 2` -/

section Catalan

open PowerSeries

/-- A power series `D` with `D(0) = 0` and `(1 - E) D' + 2 D = 0`, where `E(0) = 0`,
vanishes. -/
private lemma eq_zero_of_derivative_eq {D E : ℝ⟦X⟧} (hE : constantCoeff E = 0)
    (hD0 : constantCoeff D = 0) (h : (1 - E) * d⁄dX D + (D + D) = 0) : D = 0 := by
  have key : ∀ n, ∀ j ≤ n, coeff j D = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [Nat.le_zero.1 hj, coeff_zero_eq_constantCoeff_apply, hD0]
    | succ n ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact ih j (by lia)
      · have hc := congrArg (coeff n) h
        have hsum : coeff n (E * d⁄dX D) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
          · rw [h0, coeff_zero_eq_constantCoeff_apply, hE, zero_mul]
          · have : p.2 + 1 ≤ n := by
              have := Finset.mem_antidiagonal.1 hp
              lia
            rw [coeff_derivative, ih _ this, zero_mul, mul_zero]
        rw [sub_mul, one_mul, map_add, map_sub, hsum, map_add, ih n le_rfl, coeff_derivative,
          map_zero] at hc
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        have : coeff (n + 1) D * ((n : ℝ) + 1) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right hn
  ext n
  simpa using key n n le_rfl

/-- At `ρ = 2` the inverse series satisfies `u = X + u²`. -/
private lemma inverseSeries_two : inverseSeries 2 = X + inverseSeries 2 ^ 2 := by
  have hode := inverseSeries_ode 2
  simp only [map_ofNat] at hode
  set u := inverseSeries 2
  have hu0 : constantCoeff u = 0 := by simp [u, inverseSeries]
  have h1 : (1 - u) * (d⁄dX u * (1 - u - 2 * X) - (1 - u)) = 0 := by
    linear_combination hode
  have hne : (1 : ℝ⟦X⟧) - u ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hu0] at this
  have h2 := (mul_eq_zero.1 h1).resolve_left hne
  have hD : (1 - (u + 2 * X)) * d⁄dX (u - u ^ 2 - X) +
      ((u - u ^ 2 - X) + (u - u ^ 2 - X)) = 0 := by
    have hd : d⁄dX (u - u ^ 2 - X) = d⁄dX u * (1 - 2 * u) - 1 := by
      simp only [map_sub, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [hd]
    linear_combination (1 - 2 * u) * h2
  have hE : constantCoeff (u + 2 * X) = 0 := by simp [hu0]
  have hD0 : constantCoeff (u - u ^ 2 - X) = 0 := by simp [hu0]
  linear_combination eq_zero_of_derivative_eq hE hD0 hD

/-- At `ρ = 2` the moment series `A = ∑ m_k t ^ k` satisfies `A = 1 + t A²`. -/
private lemma momentSeries_two : momentSeries 2 = 1 + X * momentSeries 2 ^ 2 := by
  have h := inverseSeries_two
  rw [inverseSeries] at h
  refine mul_left_cancel₀ (X_ne_zero (R := ℝ)) ?_
  linear_combination h

/-- **The limiting moments at `ρ = 2` are the Catalan numbers**: `m_k = C_k`. -/
theorem quadraticOrbitLimitMoment_two_eq_catalan (k : ℕ) :
    quadraticOrbitLimitMoment 2 k = catalan k := by
  have hc : ∀ n, coeff n (momentSeries 2) = quadraticOrbitLimitMoment 2 n := fun n => by
    simp [momentSeries]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rw [← hc, momentSeries_two]
      simp
    · rw [← hc, momentSeries_two, map_add, coeff_succ_X_mul, pow_two, coeff_mul, catalan_succ',
        Nat.cast_sum]
      simp only [coeff_one, Nat.add_one_ne_zero, ite_false, zero_add, Nat.cast_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rw [hc, hc, ih p.1 (by lia), ih p.2 (by lia)]

end Catalan

/-! ### The Marchenko–Pastur law -/

/-- The density `(1 / (2 π)) √((4 - y) / y)` of the Marchenko–Pastur law of ratio one, the
limiting root measure of the quadratic orbit at `ρ = 2` (RealRooted issue #2114). -/
def marchenkoPasturDensity (y : ℝ) : ℝ := (2 * π)⁻¹ * √((4 - y) / y)

/-- The Marchenko–Pastur law of ratio one: density `marchenkoPasturDensity` on `[0, 4]`. -/
def marchenkoPasturMeasure : Measure ℝ :=
  (volume.restrict (Icc 0 4)).withDensity fun y => ENNReal.ofReal (marchenkoPasturDensity y)

private lemma marchenkoPasturDensity_nonneg (y : ℝ) : 0 ≤ marchenkoPasturDensity y := by
  unfold marchenkoPasturDensity
  positivity

private lemma marchenkoPasturDensity_pos {y : ℝ} (hy : y ∈ Ioo 0 4) :
    0 < marchenkoPasturDensity y := by
  have h1 : 0 < 4 - y := by linarith [hy.2]
  have h2 : 0 < y := hy.1
  unfold marchenkoPasturDensity
  positivity

private lemma measurable_marchenkoPasturDensity : Measurable marchenkoPasturDensity := by
  unfold marchenkoPasturDensity
  fun_prop

/-- Wallis: `∫₀^π sin x ^ (2 k) = π C(2k, k) / 4 ^ k`. -/
private lemma integral_sin_pow_two_mul (k : ℕ) :
    ∫ x in (0 : ℝ)..π, Real.sin x ^ (2 * k) = π * k.centralBinom / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_sin_pow, ih]
    have h := Nat.succ_mul_centralBinom_succ k
    have h' : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast h
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hcb : ((k + 1).centralBinom : ℝ) = 2 * (2 * k + 1) * k.centralBinom / (k + 1) := by
      rw [eq_div_iff hk, ← h']
      ring
    simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add]
    rw [hcb]
    push_cast
    field_simp
    ring

/-- `∫₀^π sin x ^ (2 k) cos x ^ 2 = π C(2k, k) / (4 ^ k (2 k + 2))`. -/
private lemma integral_sin_pow_mul_cos_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..π, Real.sin x ^ (2 * k) * Real.cos x ^ 2 =
      π * k.centralBinom / 4 ^ k / (2 * k + 2) := by
  have hc : ∀ x, Real.sin x ^ (2 * k) * Real.cos x ^ 2 =
      Real.sin x ^ (2 * k) - Real.sin x ^ (2 * k + 2) := fun x => by
    rw [Real.cos_sq', pow_add]
    ring
  simp_rw [hc]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_sin_pow]
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
    zero_div, zero_add]
  rw [integral_sin_pow_two_mul]
  push_cast
  field_simp
  ring

/-- `∫₀^{π/2} sin x ^ (2 k) cos x ^ 2 = π C(2k, k) / (4 ^ k (4 k + 4))`, by the symmetry
`x ↦ π - x`. -/
private lemma integral_sin_pow_mul_cos_sq_half (k : ℕ) :
    ∫ x in (0 : ℝ)..π / 2, Real.sin x ^ (2 * k) * Real.cos x ^ 2 =
      π * k.centralBinom / 4 ^ k / (2 * k + 2) / 2 := by
  set h : ℝ → ℝ := fun x => Real.sin x ^ (2 * k) * Real.cos x ^ 2 with hdef
  have hcont : Continuous h := by
    rw [hdef]
    fun_prop
  have hsymm : ∫ x in (0 : ℝ)..π / 2, h (π - x) = ∫ x in π / 2..π, h x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> ring
  have hh : (fun x => h (π - x)) = h := funext fun x => by
    simp only [h, Real.sin_pi_sub, Real.cos_pi_sub, neg_sq]
  rw [hh] at hsymm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := π / 2) (c := π) (f := h) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)
  rw [← hsymm, integral_sin_pow_mul_cos_sq] at hadd
  linarith

/-- The substitution `y = 4 sin² x` on a point of `(0, π / 2)`. -/
private lemma marchenkoPastur_subst {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) (k : ℕ) :
    8 * Real.sin x * Real.cos x *
        (marchenkoPasturDensity (4 * Real.sin x ^ 2) * (4 * Real.sin x ^ 2) ^ k) =
      4 ^ (k + 1) / π * (Real.sin x ^ (2 * k) * Real.cos x ^ 2) := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hsq : (4 - 4 * Real.sin x ^ 2) / (4 * Real.sin x ^ 2) = (Real.cos x / Real.sin x) ^ 2 := by
    rw [div_pow]
    field_simp
    linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq x
  rw [marchenkoPasturDensity, hsq, Real.sqrt_sq (by positivity), mul_pow, ← pow_mul]
  field_simp
  ring

/-- `∫_{[0, 4]} y ^ k (1 / (2 π)) √((4 - y) / y) dy = C_k`. -/
private lemma setIntegral_marchenkoPasturDensity_pow (k : ℕ) :
    ∫ y in Icc (0 : ℝ) 4, marchenkoPasturDensity y * y ^ k = catalan k := by
  have hf : ContinuousOn (fun x => 4 * Real.sin x ^ 2) (Icc 0 (π / 2)) := by fun_prop
  have hff' : ∀ x ∈ Ioo 0 (π / 2),
      HasDerivAt (fun x => 4 * Real.sin x ^ 2) (8 * Real.sin x * Real.cos x) x := fun x _ =>
    (((Real.hasDerivAt_sin x).pow 2).const_mul 4).congr_deriv (by ring)
  have hf' : ∀ x ∈ Ioo 0 (π / 2), 0 ≤ 8 * Real.sin x * Real.cos x := fun x hx => by
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    positivity
  have h := integral_Icc_deriv_smul_of_deriv_nonneg (g := fun y => marchenkoPasturDensity y * y ^ k)
    hf hff' hf' (by positivity)
  simp only [Real.sin_zero, Real.sin_pi_div_two, smul_eq_mul] at h
  norm_num at h
  rw [← h, integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo
    fun x hx => marchenkoPastur_subst hx k, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity), integral_sin_pow_mul_cos_sq_half]
  have hdvd := Nat.succ_dvd_centralBinom k
  rw [catalan_eq_centralBinom_div, Nat.cast_div hdvd (by positivity)]
  push_cast
  field_simp
  ring

private lemma integrableOn_marchenkoPasturDensity :
    IntegrableOn marchenkoPasturDensity (Icc 0 4) := by
  by_contra h
  have h1 := setIntegral_marchenkoPasturDensity_pow 0
  simp only [pow_zero, mul_one, catalan_zero, Nat.cast_one] at h1
  rw [integral_undef h] at h1
  exact zero_ne_one h1

/-- The Marchenko–Pastur law is a probability measure. -/
instance isProbabilityMeasure_marchenkoPasturMeasure :
    IsProbabilityMeasure marchenkoPasturMeasure := by
  constructor
  rw [marchenkoPasturMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrableOn_marchenkoPasturDensity
      (Eventually.of_forall marchenkoPasturDensity_nonneg)]
  have h1 := setIntegral_marchenkoPasturDensity_pow 0
  simp only [pow_zero, mul_one, catalan_zero, Nat.cast_one] at h1
  rw [h1, ENNReal.ofReal_one]

/-- **The moments of the Marchenko–Pastur law are the Catalan numbers.** -/
theorem integral_pow_marchenkoPasturMeasure (k : ℕ) :
    ∫ y, y ^ k ∂marchenkoPasturMeasure = catalan k := by
  rw [marchenkoPasturMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (measurable_marchenkoPasturDensity.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (marchenkoPasturDensity_nonneg _), smul_eq_mul]
  exact setIntegral_marchenkoPasturDensity_pow k

/-- The Marchenko–Pastur law lives on `[0, 4]`. -/
theorem marchenkoPasturMeasure_compl_Icc : marchenkoPasturMeasure (Icc 0 4)ᶜ = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

/-- **The Marchenko–Pastur law charges every open subinterval of `[0, 4]`.** -/
theorem marchenkoPasturMeasure_Ioo_pos {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 4) :
    0 < marchenkoPasturMeasure (Ioo c d) := by
  rw [marchenkoPasturMeasure, withDensity_apply _ measurableSet_Ioo,
    setLIntegral_pos_iff measurable_marchenkoPasturDensity.ennreal_ofReal]
  have hsub : Ioo c d ⊆ Function.support (fun y => ENNReal.ofReal (marchenkoPasturDensity y)) ∩
      Ioo c d := fun y hy => ⟨by
        simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact marchenkoPasturDensity_pos ⟨by linarith [hy.1], by linarith [hy.2]⟩, hy⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hc hd)), Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (by linarith)

/-! ### The limit measure at `ρ = 2` -/

variable {P : ℕ → Polynomial ℝ} {γ : ℝ}

/-- **The limiting root measure at `ρ = 2` is the Marchenko–Pastur law** (RealRooted issue
#2114): for `γ ≥ 0`, every weak limit `μ` of the empirical root measures `ν k = μ_{m k}`,
`m → ∞`, has density `(1 / (2 π)) √((4 - y) / y)` on `[0, 4]`. -/
theorem IsQuadraticDifferentialOrbit.limit_eq_marchenkoPastur
    (hP : IsQuadraticDifferentialOrbit P 2 γ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) = marchenkoPasturMeasure := by
  refine eq_of_integral_pow_eq_of_compl_Icc (a := 0) (b := 4 * 2)
    (hP.limit_compl_Icc le_rfl hγ ν hm hν hlim) ?_ fun j => ?_
  · exact measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc le_rfl (by norm_num)))
      marchenkoPasturMeasure_compl_Icc
  · rw [hP.integral_pow_limit le_rfl hγ ν hm hν hlim, quadraticOrbitLimitMoment_two_eq_catalan,
      integral_pow_marchenkoPasturMeasure]

/-- **Full support at `ρ = 2`** (RealRooted issue #2114, §3 for `ρ = 2`): every weak limit of
the empirical root measures charges every open subinterval of `[0, 4]`.  Together with
`IsQuadraticDifferentialOrbit.limit_compl_Icc` this says its support is exactly
`[0, 4] = [0, b(2)]`. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioo_pos_of_two
    (hP : IsQuadraticDifferentialOrbit P 2 γ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {c d : ℝ} (hc : 0 ≤ c)
    (hcd : c < d) (hd : d ≤ 4) :
    0 < (μ : Measure ℝ) (Ioo c d) := by
  rw [hP.limit_eq_marchenkoPastur hγ ν hm hν hlim]
  exact marchenkoPasturMeasure_Ioo_pos hc hcd hd

end RealRooted
