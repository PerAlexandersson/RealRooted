module

public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-!
# Comparing root measures through logarithmic potentials

This is Lemma 1 of the unpublished root-distribution note in RealRooted issue #2370. Let
`f_n, g_n` be monic polynomials of a common degree `n` whose roots lie in a fixed interval
`[-R, 0]`. If `(1 / n) log (f_n(x) / g_n(x)) → 0` for every `x > 0`, then the first
Wasserstein distance of their empirical root measures tends to zero. In particular this holds
under the coefficientwise comparison `e^(-n ε_n) g_n ≤ f_n ≤ e^(n ε_n) g_n` with `ε_n → 0`.

The proof avoids weak compactness. For `x ≥ 2R` the expansion
`log (x - r) = log x - ∑ (r / x) ^ k / k` holds with an error bound independent of the measure,
so convergence of the logarithmic potentials gives convergence of every moment difference, by
induction on the order of the moment (`tendsto_moment_sub_of_tendsto_logPotential_sub`). Moment
differences control integrals of continuous functions by Weierstrass approximation. The
one-dimensional Kantorovich formula `W₁ = ∫ |F_μ - F_ν|` and a comparison of the cumulative
distribution functions with smoothed ramps on a fixed grid then bound the Wasserstein distance by
finitely many such integrals
(`tendsto_wassersteinEDist_of_tendsto_moment_sub`). All statements hold along an arbitrary
filter, which gives uniformity over parameters for free.
-/

public section

noncomputable section

open Polynomial Set Filter Topology MeasureTheory Finset

namespace RealRooted

/-! ### Integrals against measures carried by a compact interval -/

private theorem integrable_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    Integrable g μ := by
  have h := hg.integrableOn_Icc (μ := μ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

private theorem abs_integral_le_of_ae_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ s) {g : ℝ → ℝ} {C : ℝ} (h : ∀ x ∈ s, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := C)
    (hμ.mono fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)
  simpa using this

private theorem tendsto_zero_of_forall_le_add {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ι → ℝ, Tendsto g l (𝓝 0) ∧ ∀ᶠ i in l, |a i| ≤ g i + δ) :
    Tendsto a l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hle⟩ := h (ε / 2) (half_pos hε)
  filter_upwards [hle, Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)] with i hi hgi
  rw [Real.dist_eq, sub_zero] at hgi ⊢
  linarith [(abs_lt.1 hgi).2]

/-! ### From logarithmic potentials to moments -/

private theorem log_sub_expansion {R x r : ℝ} (hx : 0 < x) (hRx : 2 * R ≤ x)
    (hr : r ∈ Icc (-R) 0) (K : ℕ) :
    |Real.log (x - r) - Real.log x + ∑ k ∈ range K, (r / x) ^ (k + 1) / (k + 1)| ≤
      2 * (R / x) ^ (K + 1) := by
  have hr0 : |r / x| ≤ R / x := by
    rw [abs_div, abs_of_pos hx, abs_of_nonpos hr.2]
    exact div_le_div_of_nonneg_right (by linarith [hr.1]) hx.le
  have hR : R / x ≤ 1 / 2 := by rw [div_le_iff₀ hx]; linarith
  have hlt : |r / x| < 1 := by linarith
  have h1 : 0 < 1 - r / x := by linarith [(abs_lt.1 hlt).2]
  have hlog : Real.log (x - r) = Real.log x + Real.log (1 - r / x) := by
    rw [← Real.log_mul hx.ne' h1.ne']
    congr 1
    field_simp
  have h := Real.abs_log_sub_add_sum_range_le hlt K
  rw [hlog]
  calc _ = |(∑ k ∈ range K, (r / x) ^ (k + 1) / (k + 1)) + Real.log (1 - r / x)| := by
        ring_nf
    _ ≤ |r / x| ^ (K + 1) / (1 - |r / x|) := h
    _ ≤ (R / x) ^ (K + 1) / (1 / 2) :=
        div_le_div₀ (pow_nonneg ((abs_nonneg _).trans hr0) _)
          (pow_le_pow_left₀ (abs_nonneg _) hr0 _) (by norm_num) (by linarith)
    _ = 2 * (R / x) ^ (K + 1) := by ring

private theorem logPotential_expansion {μ : Measure ℝ} [IsProbabilityMeasure μ] {R x : ℝ}
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc (-R) 0) (hx : 0 < x) (hRx : 2 * R ≤ x) (K : ℕ) :
    |∫ r, Real.log (x - r) ∂μ - Real.log x +
        ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂μ) / ((k + 1) * x ^ (k + 1))| ≤
      2 * (R / x) ^ (K + 1) := by
  have hcont : ContinuousOn (fun r => Real.log (x - r)) (Icc (-R) 0) :=
    ContinuousOn.log (by fun_prop) fun r hr => by linarith [hr.2]
  have hint := integrable_of_ae_mem_Icc hμ hcont
  have hpow (k : ℕ) : Integrable (fun r : ℝ => (r / x) ^ (k + 1) / (k + 1)) μ :=
    integrable_of_ae_mem_Icc hμ (by fun_prop)
  have heq : ∫ r, (Real.log (x - r) - Real.log x +
      ∑ k ∈ range K, (r / x) ^ (k + 1) / (k + 1)) ∂μ =
      ∫ r, Real.log (x - r) ∂μ - Real.log x +
        ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂μ) / ((k + 1) * x ^ (k + 1)) := by
    have hsub : Integrable (fun r => Real.log (x - r) - Real.log x) μ :=
      hint.sub (integrable_const _)
    rw [integral_add hsub (integrable_finsetSum _ fun k _ => hpow k),
      integral_sub hint (integrable_const _), integral_const,
      integral_finsetSum _ fun k _ => hpow k]
    simp only [probReal_univ, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [div_pow]
    rw [integral_div, integral_div, div_div, mul_comm]
  rw [← heq]
  exact abs_integral_le_of_ae_mem hμ fun r hr => log_sub_expansion hx hRx hr K

private theorem logPotential_sub_expansion {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {R x : ℝ} (hμ : ∀ᵐ r ∂μ, r ∈ Icc (-R) 0)
    (hν : ∀ᵐ r ∂ν, r ∈ Icc (-R) 0) (hx : 0 < x) (hRx : 2 * R ≤ x) (K : ℕ) :
    |(∫ r, Real.log (x - r) ∂μ - ∫ r, Real.log (x - r) ∂ν) +
        ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂μ - ∫ r, r ^ (k + 1) ∂ν) / ((k + 1) * x ^ (k + 1))| ≤
      4 * (R / x) ^ (K + 1) := by
  have h1 := logPotential_expansion hμ hx hRx K
  have h2 := logPotential_expansion hν hx hRx K
  have he : (∫ r, Real.log (x - r) ∂μ - ∫ r, Real.log (x - r) ∂ν) +
      ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂μ - ∫ r, r ^ (k + 1) ∂ν) / ((k + 1) * x ^ (k + 1)) =
      (∫ r, Real.log (x - r) ∂μ - Real.log x +
        ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂μ) / ((k + 1) * x ^ (k + 1))) -
      (∫ r, Real.log (x - r) ∂ν - Real.log x +
        ∑ k ∈ range K, (∫ r, r ^ (k + 1) ∂ν) / ((k + 1) * x ^ (k + 1))) := by
    simp only [sub_div, Finset.sum_sub_distrib]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **Logarithmic potentials determine moments, asymptotically.** For probability measures
carried by `[-R, 0]`, convergence to zero of the differences of the logarithmic potentials
`∫ log (x - r)` at every `x > 0` forces every moment difference to tend to zero. This is the
moment step in the proof of Lemma 1 of issue #2370; only large `x` are used. -/
theorem tendsto_moment_sub_of_tendsto_logPotential_sub {ι : Type*} {l : Filter ι}
    {μ ν : ι → ProbabilityMeasure ℝ} {R : ℝ}
    (hμ : ∀ i, ∀ᵐ r ∂(μ i : Measure ℝ), r ∈ Icc (-R) 0)
    (hν : ∀ i, ∀ᵐ r ∂(ν i : Measure ℝ), r ∈ Icc (-R) 0)
    (h : ∀ x : ℝ, 0 < x → Tendsto (fun i => ∫ r, Real.log (x - r) ∂(μ i : Measure ℝ) -
      ∫ r, Real.log (x - r) ∂(ν i : Measure ℝ)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => ∫ r, r ^ k ∂(μ i : Measure ℝ) - ∫ r, r ^ k ∂(ν i : Measure ℝ)) l
      (𝓝 0) := by
  set S : ℝ := max R 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hsub : Icc (-R) 0 ⊆ Icc (-S) 0 := Icc_subset_Icc (by simp [hS]) le_rfl
  have hμ' i := (hμ i).mono fun r hr => hsub hr
  have hν' i := (hν i).mono fun r hr => hsub hr
  set D : ℕ → ι → ℝ := fun j i =>
    ∫ r, r ^ j ∂(μ i : Measure ℝ) - ∫ r, r ^ j ∂(ν i : Measure ℝ) with hD
  have key : ∀ k, Tendsto (D (k + 1)) l (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine tendsto_zero_of_forall_le_add fun δ hδ => ?_
      set x : ℝ := 2 * S + 4 * (k + 1) * S ^ (k + 2) / δ with hxdef
      have hx4 : 0 ≤ 4 * (k + 1) * S ^ (k + 2) / δ := by positivity
      have hx : 0 < x := by linarith
      have hSx : 2 * S ≤ x := by linarith
      have hRx : 2 * R ≤ x := by linarith [le_max_left R 1]
      refine ⟨fun i => (k + 1) * x ^ (k + 1) *
        (|∫ r, Real.log (x - r) ∂(μ i : Measure ℝ) - ∫ r, Real.log (x - r) ∂(ν i : Measure ℝ)| +
          ∑ j ∈ range k, |D (j + 1) i| / ((j + 1) * x ^ (j + 1))), ?_, ?_⟩
      · have ht := ((h x hx).abs.add (tendsto_finsetSum (range k) fun j hj =>
          (ih j (Finset.mem_range.1 hj)).abs.div_const ((j + 1) * x ^ (j + 1)))).const_mul
          ((k + 1) * x ^ (k + 1))
        simpa using ht
      · refine Eventually.of_forall fun i => ?_
        have hE := logPotential_sub_expansion (hμ' i) (hν' i) hx hSx (k + 1)
        rw [Finset.sum_range_succ] at hE
        set P := ∫ r, Real.log (x - r) ∂(μ i : Measure ℝ) -
          ∫ r, Real.log (x - r) ∂(ν i : Measure ℝ)
        set T := ∑ j ∈ range k, D (j + 1) i / ((j + 1) * x ^ (j + 1)) with hT
        have hTle : |T| ≤ ∑ j ∈ range k, |D (j + 1) i| / ((j + 1) * x ^ (j + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
          rw [abs_div, abs_of_pos (mul_pos (by positivity) (pow_pos hx _))]
        have hc : (0 : ℝ) < (k + 1) * x ^ (k + 1) := by positivity
        have hdk : D (k + 1) i = (k + 1) * x ^ (k + 1) *
            ((P + (T + D (k + 1) i / ((k + 1) * x ^ (k + 1)))) - P - T) := by
          field_simp
          ring
        have hErr : (k + 1) * x ^ (k + 1) * (4 * (S / x) ^ (k + 1 + 1)) ≤ δ := by
          have he : (k + 1) * x ^ (k + 1) * (4 * (S / x) ^ (k + 1 + 1)) =
              4 * (k + 1) * S ^ (k + 2) / x := by
            have hx0 : x ≠ 0 := hx.ne'
            rw [div_pow]
            field_simp
            ring
          rw [he, div_le_iff₀ hx]
          have := (div_le_iff₀ hδ).1 (show 4 * (k + 1) * S ^ (k + 2) / δ ≤ x by linarith)
          linarith
        have hD' : D (k + 1) i = ∫ r, r ^ (k + 1) ∂(μ i : Measure ℝ) -
            ∫ r, r ^ (k + 1) ∂(ν i : Measure ℝ) := rfl
        rw [← hD'] at hE
        rw [hdk, abs_mul, abs_of_pos hc]
        have habs : |P + (T + D (k + 1) i / ((k + 1) * x ^ (k + 1))) - P - T| ≤
            4 * (S / x) ^ (k + 1 + 1) + |P| + |T| := by
          have := abs_sub (P + (T + D (k + 1) i / ((k + 1) * x ^ (k + 1))) - P) T
          have := abs_sub (P + (T + D (k + 1) i / ((k + 1) * x ^ (k + 1)))) P
          linarith
        calc (k + 1) * x ^ (k + 1) * |P + (T + D (k + 1) i / ((k + 1) * x ^ (k + 1))) - P - T|
            ≤ (k + 1) * x ^ (k + 1) * (4 * (S / x) ^ (k + 1 + 1) + |P| + |T|) := by gcongr
          _ ≤ _ := by nlinarith [hTle, hErr]
  rcases k with _ | k
  · simpa [hD] using tendsto_const_nhds
  · exact key k

/-! ### From moments to Wasserstein distance -/

private theorem integral_eval_eq_sum_moment {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (q : ℝ[X]) :
    ∫ x, q.eval x ∂μ = ∑ j ∈ range (q.natDegree + 1), q.coeff j * ∫ x, x ^ j ∂μ := by
  simp_rw [eval_eq_sum_range]
  rw [integral_finsetSum _ fun j _ => integrable_of_ae_mem_Icc hμ (by fun_prop)]
  simp_rw [integral_const_mul]

private theorem tendsto_integral_sub_of_tendsto_moment_sub {ι : Type*} {l : Filter ι}
    {μ ν : ι → ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : ∀ i, ∀ᵐ x ∂(μ i : Measure ℝ), x ∈ Icc a b)
    (hν : ∀ i, ∀ᵐ x ∂(ν i : Measure ℝ), x ∈ Icc a b)
    (h : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂(μ i : Measure ℝ) -
      ∫ x, x ^ k ∂(ν i : Measure ℝ)) l (𝓝 0)) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun i => ∫ x, g x ∂(μ i : Measure ℝ) - ∫ x, g x ∂(ν i : Measure ℝ)) l (𝓝 0) := by
  refine tendsto_zero_of_forall_le_add fun δ hδ => ?_
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b g hg.continuousOn (δ / 2)
    (half_pos hδ)
  refine ⟨fun i => |∫ x, q.eval x ∂(μ i : Measure ℝ) - ∫ x, q.eval x ∂(ν i : Measure ℝ)|,
    ?_, Eventually.of_forall fun i => ?_⟩
  · have ht := (tendsto_finsetSum (range (q.natDegree + 1)) fun j _ =>
      (h j).const_mul (q.coeff j)).abs
    simp only [mul_zero, Finset.sum_const_zero, abs_zero] at ht
    refine ht.congr fun i => ?_
    rw [integral_eval_eq_sum_moment (hμ i), integral_eval_eq_sum_moment (hν i),
      ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  · have hgq (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, x ∈ Icc a b) :
        |∫ x, g x ∂κ - ∫ x, q.eval x ∂κ| ≤ δ / 2 := by
      rw [← integral_sub (integrable_of_ae_mem_Icc hκ hg.continuousOn)
        (integrable_of_ae_mem_Icc hκ q.continuous.continuousOn)]
      exact abs_integral_le_of_ae_mem hκ fun x hx => by
        rw [abs_sub_comm]; exact (hq x hx).le
    have h1 := abs_le.1 (hgq _ (hμ i))
    have h2 := abs_le.1 (hgq _ (hν i))
    have h3 := le_abs_self (∫ x, q.eval x ∂(μ i : Measure ℝ) - ∫ x, q.eval x ∂(ν i : Measure ℝ))
    have h4 := neg_abs_le (∫ x, q.eval x ∂(μ i : Measure ℝ) - ∫ x, q.eval x ∂(ν i : Measure ℝ))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The descending ramp `x ↦ max 0 (min 1 ((t - x) / h))`. It equals `1` for `x ≤ t - h` and
`0` for `x ≥ t`. -/
private def ramp (t h x : ℝ) : ℝ := max 0 (min 1 ((t - x) / h))

private theorem continuous_ramp (t h : ℝ) : Continuous (ramp t h) := by
  unfold ramp
  fun_prop

private theorem ramp_nonneg (t h x : ℝ) : 0 ≤ ramp t h x := le_max_left _ _

private theorem ramp_le_one (t h x : ℝ) : ramp t h x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem ramp_eq_one {t h x : ℝ} (hh : 0 < h) (hx : x ≤ t - h) : ramp t h x = 1 := by
  unfold ramp
  rw [min_eq_left ((le_div_iff₀ hh).2 (by linarith)), max_eq_right zero_le_one]

private theorem ramp_eq_zero {t h x : ℝ} (hh : 0 < h) (hx : t ≤ x) : ramp t h x = 0 := by
  unfold ramp
  exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le))

private theorem ramp_mono {t t' h x : ℝ} (hh : 0 < h) (htt : t ≤ t') :
    ramp t h x ≤ ramp t' h x := by
  unfold ramp
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) hh.le))

private theorem cdf_le_integral_ramp {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {s t h : ℝ} (hh : 0 < h) (hst : s ≤ t - h) :
    ProbabilityTheory.cdf μ s ≤ ∫ x, ramp t h x ∂μ := by
  rw [ProbabilityTheory.cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
    (integrable_of_ae_mem_Icc hμ (continuous_ramp t h).continuousOn) fun x => ?_
  by_cases hx : x ∈ Iic s
  · rw [indicator_of_mem hx, Pi.one_apply, ramp_eq_one hh (by linarith [Set.mem_Iic.1 hx])]
  · rw [indicator_of_notMem hx]
    exact ramp_nonneg _ _ _

private theorem integral_ramp_le_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {s t h : ℝ} (hh : 0 < h) (hts : t ≤ s) :
    ∫ x, ramp t h x ∂μ ≤ ProbabilityTheory.cdf μ s := by
  rw [ProbabilityTheory.cdf_eq_real, ← integral_indicator_one measurableSet_Iic]
  refine integral_mono (integrable_of_ae_mem_Icc hμ (continuous_ramp t h).continuousOn)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic) fun x => ?_
  by_cases hx : x ∈ Iic s
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact ramp_le_one _ _ _
  · rw [indicator_of_notMem hx, ramp_eq_zero hh (by linarith [not_le.1 (mt Set.mem_Iic.2 hx)])]

private theorem integral_ramp_mem {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) (t h : ℝ) :
    0 ≤ ∫ x, ramp t h x ∂μ ∧ ∫ x, ramp t h x ∂μ ≤ 1 := by
  refine ⟨integral_nonneg fun x => ramp_nonneg _ _ _, ?_⟩
  have := integral_mono (integrable_of_ae_mem_Icc hμ (continuous_ramp t h).continuousOn)
    (integrable_const (1 : ℝ)) fun x => ramp_le_one t h x
  simpa using this

private theorem cdf_eq_of_notMem {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b s : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b) (hs : s ∉ Ico a b) :
    ProbabilityTheory.cdf μ s = ProbabilityTheory.cdf ν s := by
  have hcases : s < a ∨ b ≤ s := by
    by_contra hc
    push Not at hc
    exact hs ⟨hc.1, hc.2⟩
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  rcases hcases with hsa | hbs
  · have hsub : Iic s ⊆ {x | ¬ x ∈ Icc a b} := fun x hx hx' =>
      absurd (lt_of_le_of_lt (Set.mem_Iic.1 hx) hsa) (not_lt.2 hx'.1)
    have h0 (κ : Measure ℝ) (hκ : ∀ᵐ x ∂κ, x ∈ Icc a b) : κ.real (Iic s) = 0 := by
      rw [measureReal_def, measure_mono_null hsub (ae_iff.1 hκ), ENNReal.toReal_zero]
    rw [h0 μ hμ, h0 ν hν]
  · have hsub : (Iic s)ᶜ ⊆ {x | ¬ x ∈ Icc a b} := fun x hx hx' =>
      hx (Set.mem_Iic.2 (hx'.2.trans hbs))
    have h1 (κ : Measure ℝ) [IsProbabilityMeasure κ] (hκ : ∀ᵐ x ∂κ, x ∈ Icc a b) :
        κ.real (Iic s) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1
        (measure_mono_null hsub (ae_iff.1 hκ)), ENNReal.toReal_one]
    rw [h1 μ hμ, h1 ν hν]

private theorem sum_range_sub_two (g : ℕ → ℝ) (M : ℕ) :
    ∑ j ∈ range M, (g (j + 1 + 1) - g j) = g (M + 1) + g M - g 1 - g 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The cumulative distribution functions of two laws carried by `[a, a + M h]` differ, on each
grid cell, by at most two smoothed differences plus a window term; integrating the bound gives
the first Wasserstein distance by the one-dimensional Kantorovich formula. -/
private theorem wassersteinEDist_le_ramp {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a h : ℝ} (hh : 0 < h) (M : ℕ)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a (a + M * h)) (hν : ∀ᵐ x ∂ν, x ∈ Icc a (a + M * h)) :
    TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal (h * (2 + 2 * ∑ k ∈ range (M + 2),
      |∫ x, ramp (a + k * h) h x ∂μ - ∫ x, ramp (a + k * h) h x ∂ν|)) := by
  set I : Measure ℝ → ℕ → ℝ := fun κ k => ∫ x, ramp (a + k * h) h x ∂κ with hI
  set D : ℕ → ℝ := fun k => I μ k - I ν k with hD
  set c : ℕ → ℝ := fun j => |D (j + 1 + 1)| + |D j| + (I ν (j + 1 + 1) - I ν j) with hc
  have hIν (j k : ℕ) (hjk : j ≤ k) : I ν j ≤ I ν k :=
    integral_mono (integrable_of_ae_mem_Icc hν (continuous_ramp _ h).continuousOn)
      (integrable_of_ae_mem_Icc hν (continuous_ramp _ h).continuousOn) fun x =>
      ramp_mono hh (by gcongr)
  have hc0 (j : ℕ) : 0 ≤ c j := by
    have := hIν j (j + 1 + 1) (by lia)
    simp only [hc]
    positivity
  have hpt (j : ℕ) (s : ℝ) (hs : s ∈ Ico (a + j * h) (a + (j + 1) * h)) :
      |ProbabilityTheory.cdf μ s - ProbabilityTheory.cdf ν s| ≤ c j := by
    have hs2 : s ≤ a + ((j + 1 + 1 : ℕ) : ℝ) * h - h := by push_cast; linarith [hs.2]
    have e1 := cdf_le_integral_ramp hμ hh hs2
    have e2 := cdf_le_integral_ramp hν hh hs2
    have e3 := integral_ramp_le_cdf hμ hh hs.1
    have e4 := integral_ramp_le_cdf hν hh hs.1
    have hD2 := le_abs_self (D (j + 1 + 1))
    have hDj := neg_abs_le (D j)
    have hD2' := abs_nonneg (D (j + 1 + 1))
    have hDj' := abs_nonneg (D j)
    simp only [hc, hD, hI] at hD2 hDj hD2' hDj' ⊢
    rw [abs_le]
    constructor <;> linarith
  have hbound (s : ℝ) : ‖ProbabilityTheory.cdf μ s - ProbabilityTheory.cdf ν s‖ₑ ≤
      ∑ j ∈ range M, (Ico (a + j * h) (a + (j + 1) * h)).indicator
        (fun _ => ENNReal.ofReal (c j)) s := by
    by_cases hs : s ∈ Ico a (a + M * h)
    · set j : ℕ := ⌊(s - a) / h⌋₊ with hj
      have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 hs.1) hh.le)
      have hlt := Nat.lt_floor_add_one ((s - a) / h)
      rw [← hj] at hfl hlt
      have hsj : s ∈ Ico (a + j * h) (a + (j + 1) * h) := by
        constructor
        · have := (le_div_iff₀ hh).1 hfl
          linarith
        · have := (div_lt_iff₀ hh).1 hlt
          linarith
      have hjM : j < M := by
        have h1 : (s - a) / h < M := (div_lt_iff₀ hh).2 (by linarith [hs.2])
        exact_mod_cast hfl.trans_lt h1
      refine le_trans ?_ (Finset.single_le_sum (f := fun (j : ℕ) => (Ico (a + j * h)
        (a + (j + 1) * h)).indicator (fun _ => ENNReal.ofReal (c j)) s)
        (fun _ _ => zero_le) (Finset.mem_range.2 hjM))
      rw [indicator_of_mem hsj, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hpt j s hsj)
    · rw [cdf_eq_of_notMem hμ hν hs, sub_self, eNorm_zero]
      exact zero_le
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  calc ∫⁻ s, ‖ProbabilityTheory.cdf μ s - ProbabilityTheory.cdf ν s‖ₑ
      ≤ ∫⁻ s, ∑ j ∈ range M, (Ico (a + j * h) (a + (j + 1) * h)).indicator
          (fun _ => ENNReal.ofReal (c j)) s := lintegral_mono hbound
    _ = ∑ j ∈ range M, ENNReal.ofReal (c j * h) := by
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator measurableSet_Ico]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico,
          ← ENNReal.ofReal_mul (hc0 j)]
        congr 2
        ring
    _ = ENNReal.ofReal (∑ j ∈ range M, c j * h) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hc0 j) hh.le).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        have hsplit : ∑ j ∈ range M, c j = ∑ j ∈ range M, |D (j + 1 + 1)| +
            ∑ j ∈ range M, |D j| + ∑ j ∈ range M, (I ν (j + 1 + 1) - I ν j) := by
          simp only [hc, Finset.sum_add_distrib]
        have hw : ∑ j ∈ range M, (I ν (j + 1 + 1) - I ν j) ≤ 2 := by
          rw [sum_range_sub_two (I ν) M]
          have h1 := integral_ramp_mem hν (a + ((M + 1 : ℕ) : ℝ) * h) h
          have h2 := integral_ramp_mem hν (a + (M : ℝ) * h) h
          have h3 := integral_ramp_mem hν (a + ((1 : ℕ) : ℝ) * h) h
          have h4 := integral_ramp_mem hν (a + ((0 : ℕ) : ℝ) * h) h
          simp only [hI]
          linarith [h1.2, h2.2, h3.1, h4.1]
        have hshift : ∑ j ∈ range M, |D (j + 1 + 1)| ≤ ∑ k ∈ range (M + 2), |D k| := by
          rw [show M + 2 = M + 1 + 1 by rfl, Finset.sum_range_succ', Finset.sum_range_succ']
          linarith [abs_nonneg (D 0), abs_nonneg (D (0 + 1))]
        have hsub : ∑ j ∈ range M, |D j| ≤ ∑ k ∈ range (M + 2), |D k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by lia))
            fun _ _ _ => abs_nonneg _
        simp only [hD, hI] at hsplit hshift hsub ⊢
        linarith

/-- **Moments control the Wasserstein distance on a compact interval.** For probability
measures carried by `[a, b]`, convergence to zero of every moment difference forces the first
Wasserstein distance to tend to zero, along an arbitrary filter. -/
theorem tendsto_wassersteinEDist_of_tendsto_moment_sub {ι : Type*} {l : Filter ι}
    {μ ν : ι → ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : ∀ i, ∀ᵐ x ∂(μ i : Measure ℝ), x ∈ Icc a b)
    (hν : ∀ i, ∀ᵐ x ∂(ν i : Measure ℝ), x ∈ Icc a b)
    (h : ∀ k : ℕ, Tendsto (fun i => ∫ x, x ^ k ∂(μ i : Measure ℝ) -
      ∫ x, x ^ k ∂(ν i : Measure ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (TauCeti.wassersteinEDist 1 (μ i : Measure ℝ) (ν i)).toReal) l
      (𝓝 0) := by
  refine tendsto_zero_of_forall_le_add fun δ hδ => ?_
  set L : ℝ := max (b - a) 1 with hLdef
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L / δ)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  set w : ℝ := L / M with hwdef
  have hw : 0 < w := div_pos hL hM0
  have hMw : (M : ℝ) * w = L := by rw [hwdef]; field_simp
  have h2 : 2 * w < δ := by
    rw [hwdef, ← mul_div_assoc, div_lt_iff₀ hM0]
    have := (div_lt_iff₀ hδ).1 hM
    linarith
  have hsupp (κ : Measure ℝ) (hκ : ∀ᵐ x ∂κ, x ∈ Icc a b) :
      ∀ᵐ x ∂κ, x ∈ Icc a (a + M * w) := hκ.mono fun x hx =>
    ⟨hx.1, by rw [hMw]; linarith [hx.2, le_max_left (b - a) 1]⟩
  refine ⟨fun i => w * (2 * ∑ k ∈ range (M + 2),
    |∫ x, ramp (a + k * w) w x ∂(μ i : Measure ℝ) -
      ∫ x, ramp (a + k * w) w x ∂(ν i : Measure ℝ)|), ?_, Eventually.of_forall fun i => ?_⟩
  · have ht := ((tendsto_finsetSum (range (M + 2)) fun k _ =>
      (tendsto_integral_sub_of_tendsto_moment_sub hμ hν h (continuous_ramp (a + k * w) w)).abs
      ).const_mul 2).const_mul w
    simpa using ht
  · have hW := wassersteinEDist_le_ramp hw M (hsupp _ (hμ i)) (hsupp _ (hν i))
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hle := ENNReal.toReal_le_of_le_ofReal (by positivity) hW
    linarith

/-- **Lemma 1 of issue #2370, measure form.** Probability measures carried by a fixed interval
`[-R, 0]` whose logarithmic potentials `∫ log (x - r)` become asymptotically equal at every
`x > 0` become close in the first Wasserstein distance, along an arbitrary filter. -/
theorem tendsto_wassersteinEDist_of_tendsto_logPotential_sub {ι : Type*} {l : Filter ι}
    {μ ν : ι → ProbabilityMeasure ℝ} {R : ℝ}
    (hμ : ∀ i, ∀ᵐ r ∂(μ i : Measure ℝ), r ∈ Icc (-R) 0)
    (hν : ∀ i, ∀ᵐ r ∂(ν i : Measure ℝ), r ∈ Icc (-R) 0)
    (h : ∀ x : ℝ, 0 < x → Tendsto (fun i => ∫ r, Real.log (x - r) ∂(μ i : Measure ℝ) -
      ∫ r, Real.log (x - r) ∂(ν i : Measure ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (TauCeti.wassersteinEDist 1 (μ i : Measure ℝ) (ν i)).toReal) l
      (𝓝 0) :=
  tendsto_wassersteinEDist_of_tendsto_moment_sub hμ hν
    (tendsto_moment_sub_of_tendsto_logPotential_sub hμ hν h)

/-! ### The polynomial form of Lemma 1 -/

private theorem sum_dirac_apply_eq_zero (s : Multiset ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ r ∈ s, r ∉ S) : (s.map Measure.dirac).sum S = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply' _ hS,
      ih fun r hr => h r (Multiset.mem_cons_of_mem hr),
      Set.indicator_of_notMem (h a (Multiset.mem_cons_self a s))]
    simp

/-- The empirical root law of a polynomial rooted in a measurable set is carried by that set. -/
theorem ae_mem_empiricalRootLaw {S : Set ℝ} (hS : MeasurableSet S) {p : ℝ[X]}
    (hp : IsRealRootedIn S p) (hd : p.natDegree ≠ 0) :
    ∀ᵐ x ∂(empiricalRootLaw p : Measure ℝ), x ∈ S := by
  rw [coe_empiricalRootLaw hp.splits hd, ae_iff, empiricalRootMeasure, smul_apply,
    rootCountingMeasure, sum_dirac_apply_eq_zero (S := {a | a ∉ S}) _ hS.compl
      fun r hr hrc => hrc (hp.mem_of_mem_roots hr), smul_zero]

private theorem log_prod_map_sub (s : Multiset ℝ) {x : ℝ} (hs : ∀ r ∈ s, r < x) :
    Real.log (s.map (x - ·)).prod = (s.map fun r => Real.log (x - r)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ r ∈ s, r < x := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have hpos : 0 < (s.map (x - ·)).prod := Multiset.prod_pos fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
      linarith [hs' r hr]
    have ha : 0 < x - a := by linarith [hs a (Multiset.mem_cons_self a s)]
    rw [Multiset.map_cons, Multiset.prod_cons, Real.log_mul ha.ne' hpos.ne', ih hs',
      Multiset.map_cons, Multiset.sum_cons]

/-- A split polynomial with positive leading coefficient is positive to the right of its
roots. -/
theorem eval_pos_of_roots_lt {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff) {x : ℝ}
    (hx : ∀ r ∈ p.roots, r < x) : 0 < p.eval x := by
  rw [hp.eval_eq_prod_roots]
  exact mul_pos hlc (Multiset.prod_pos fun y hy => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    linarith [hx r hr])

/-- The logarithmic potential of the empirical root measure of a split polynomial with positive
leading coefficient, to the right of its roots: `∫ log (x - r) dμ_p = log (p(x) / lc p) / deg p`.
-/
theorem integral_log_empiricalRootMeasure {p : ℝ[X]} (hp : p.Splits) (hlc : 0 < p.leadingCoeff)
    {x : ℝ} (hx : ∀ r ∈ p.roots, r < x) :
    ∫ r, Real.log (x - r) ∂empiricalRootMeasure p =
      (Real.log (p.eval x) - Real.log p.leadingCoeff) / p.natDegree := by
  have hpos : 0 < (p.roots.map (x - ·)).prod := Multiset.prod_pos fun y hy => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    linarith [hx r hr]
  rw [integral_empiricalRootMeasure, hp.eval_eq_prod_roots, Real.log_mul hlc.ne' hpos.ne',
    log_prod_map_sub _ hx]
  ring

/-- **Lemma 1 of issue #2370.** Let `f_i, g_i` be monic polynomials of a common positive degree
`n_i`, with all roots in a fixed interval `[-R, 0]`. If `(1 / n_i) log (f_i(x) / g_i(x)) → 0` for
every `x > 0`, then the first Wasserstein distance of their empirical root measures tends to
zero. The filter is arbitrary. -/
theorem tendsto_wasserstein_of_tendsto_log_div {ι : Type*} {l : Filter ι} {f g : ι → ℝ[X]}
    {R : ℝ} (hfm : ∀ i, (f i).Monic) (hgm : ∀ i, (g i).Monic)
    (hf : ∀ i, IsRealRootedIn (Icc (-R) 0) (f i)) (hg : ∀ i, IsRealRootedIn (Icc (-R) 0) (g i))
    (hd : ∀ i, (f i).natDegree = (g i).natDegree) (hpos : ∀ i, (f i).natDegree ≠ 0)
    (h : ∀ x : ℝ, 0 < x → Tendsto (fun i => Real.log ((f i).eval x / (g i).eval x) /
      (f i).natDegree) l (𝓝 0)) :
    Tendsto (fun i => (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (f i))
      (empiricalRootMeasure (g i))).toReal) l (𝓝 0) := by
  have hgpos i : (g i).natDegree ≠ 0 := hd i ▸ hpos i
  have hW := tendsto_wassersteinEDist_of_tendsto_logPotential_sub (l := l)
    (μ := fun i => empiricalRootLaw (f i)) (ν := fun i => empiricalRootLaw (g i))
    (fun i => ae_mem_empiricalRootLaw measurableSet_Icc (hf i) (hpos i))
    (fun i => ae_mem_empiricalRootLaw measurableSet_Icc (hg i) (hgpos i)) fun x hx => by
      refine (h x hx).congr fun i => ?_
      have hfx : ∀ r ∈ (f i).roots, r < x := fun r hr => by
        linarith [((hf i).mem_of_mem_roots hr).2]
      have hgx : ∀ r ∈ (g i).roots, r < x := fun r hr => by
        linarith [((hg i).mem_of_mem_roots hr).2]
      have hflc : 0 < (f i).leadingCoeff := by rw [(hfm i).leadingCoeff]; exact one_pos
      have hglc : 0 < (g i).leadingCoeff := by rw [(hgm i).leadingCoeff]; exact one_pos
      simp only [coe_empiricalRootLaw (hf i).splits (hpos i),
        coe_empiricalRootLaw (hg i).splits (hgpos i),
        integral_log_empiricalRootMeasure (hf i).splits hflc hfx,
        integral_log_empiricalRootMeasure (hg i).splits hglc hgx, (hfm i).leadingCoeff,
        (hgm i).leadingCoeff, Real.log_one, sub_zero, ← hd i]
      rw [Real.log_div (eval_pos_of_roots_lt (hf i).splits hflc hfx).ne'
        (eval_pos_of_roots_lt (hg i).splits hglc hgx).ne', sub_div]
  refine hW.congr fun i => ?_
  simp only [coe_empiricalRootLaw (hf i).splits (hpos i),
    coe_empiricalRootLaw (hg i).splits (hgpos i)]

/-- **Lemma 1 of issue #2370, coefficientwise form (2).** If, in addition,
`e^(-n_i ε_i) g_i ≤ f_i ≤ e^(n_i ε_i) g_i` coefficientwise with `ε_i → 0`, then the first
Wasserstein distance of the empirical root measures tends to zero. The inequalities include
zero coefficients. -/
theorem tendsto_wasserstein_of_coeff_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ[X]}
    {R : ℝ} {ε : ι → ℝ} (hfm : ∀ i, (f i).Monic) (hgm : ∀ i, (g i).Monic)
    (hf : ∀ i, IsRealRootedIn (Icc (-R) 0) (f i)) (hg : ∀ i, IsRealRootedIn (Icc (-R) 0) (g i))
    (hd : ∀ i, (f i).natDegree = (g i).natDegree) (hpos : ∀ i, (f i).natDegree ≠ 0)
    (hε : Tendsto ε l (𝓝 0))
    (hlo : ∀ i k, Real.exp (-((f i).natDegree * ε i)) * (g i).coeff k ≤ (f i).coeff k)
    (hhi : ∀ i k, (f i).coeff k ≤ Real.exp ((f i).natDegree * ε i) * (g i).coeff k) :
    Tendsto (fun i => (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (f i))
      (empiricalRootMeasure (g i))).toReal) l (𝓝 0) := by
  refine tendsto_wasserstein_of_tendsto_log_div hfm hgm hf hg hd hpos fun x hx => ?_
  refine squeeze_zero_norm (fun i => ?_) (by simpa using hε.abs)
  set n : ℕ := (f i).natDegree with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (hpos i)
  have hgx : ∀ r ∈ (g i).roots, r < x := fun r hr => by
    linarith [((hg i).mem_of_mem_roots hr).2]
  have hfx : ∀ r ∈ (f i).roots, r < x := fun r hr => by
    linarith [((hf i).mem_of_mem_roots hr).2]
  have hglc : 0 < (g i).leadingCoeff := by rw [(hgm i).leadingCoeff]; exact one_pos
  have hflc : 0 < (f i).leadingCoeff := by rw [(hfm i).leadingCoeff]; exact one_pos
  have hG := eval_pos_of_roots_lt (hg i).splits hglc hgx
  have hF := eval_pos_of_roots_lt (hf i).splits hflc hfx
  have hsum (p : ℝ[X]) (hp : p.natDegree = n) :
      p.eval x = ∑ k ∈ range (n + 1), p.coeff k * x ^ k :=
    eval_eq_sum_range' (by lia) x
  have hfg : (f i).eval x ≤ Real.exp (n * ε i) * (g i).eval x := by
    rw [hsum (f i) rfl, hsum (g i) (hd i).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hhi i k) (pow_nonneg hx.le k)
  have hgf : Real.exp (-(n * ε i)) * (g i).eval x ≤ (f i).eval x := by
    rw [hsum (f i) rfl, hsum (g i) (hd i).symm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlo i k) (pow_nonneg hx.le k)
  have hup : Real.log ((f i).eval x / (g i).eval x) ≤ n * ε i := by
    rw [← Real.log_exp (n * ε i)]
    exact Real.log_le_log (div_pos hF hG) ((div_le_iff₀ hG).2 hfg)
  have hlow : -(n * ε i) ≤ Real.log ((f i).eval x / (g i).eval x) := by
    rw [← Real.log_exp (-(n * ε i))]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hG).2 hgf)
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ hn0]
  calc |Real.log ((f i).eval x / (g i).eval x)| ≤ n * |ε i| := by
        rw [abs_le]
        constructor <;> nlinarith [le_abs_self (ε i), neg_abs_le (ε i)]
    _ = |ε i| * n := mul_comm _ _

end RealRooted
