module

public import RealRooted.DerivativeProduct.OrderedBellLimit
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import RealRooted.DerivativeProduct.OrderedBellMelotti
import RealRooted.DerivativeProduct.DiamondRecurrence
import RealRooted.DerivativeProduct.OrderedBellComparison
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic

/-!
# The density of the ordered Bell limit law and Wasserstein convergence

This file completes the limiting statement of RealRooted issue #2367.

* `orderedBellLimitLaw_eq_withDensity`: the limit law `orderedBellLimitLaw`, defined as the image
  of the Cauchy law of scale `π` under `u ↦ -1 / (1 + e ^ (-u))`, has density
  `1 / ((-x) (1 + x) (π ^ 2 + log (-x / (1 + x)) ^ 2))` on `(-1, 0)`. The proof is the
  one-dimensional change of variables along the inverse map `x ↦ log (-x / (1 + x))`.
* `tendsto_wassersteinEDist_of_tendsto_of_ae_mem_Icc`: on a fixed compact interval, weak
  convergence of probability laws implies convergence in the Wasserstein distance `W₁`. We use
  the one-dimensional formula `W₁ (μ, ν) = ∫ |F_μ - F_ν|`, the convergence of distribution
  functions at continuity points, and dominated convergence.
* `tendsto_wasserstein_orderedBell_limitLaw` and its corollaries: the empirical root laws of the
  ordered Bell polynomials, of diamond-product arrays with `max dᵢ = o(N)`, and of diamond powers
  of fixed interval kernels converge to `orderedBellLimitLaw` in `W₁`.
-/

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RealRooted

/-! ### The density of the limit law -/

/-- The density `1 / ((-x) (1 + x) (π ^ 2 + log (-x / (1 + x)) ^ 2))` of the ordered Bell
limit law on `(-1, 0)`. -/
def orderedBellLimitDensity (x : ℝ) : ℝ :=
  1 / ((-x) * (1 + x) * (Real.pi ^ 2 + Real.log (-x / (1 + x)) ^ 2))

/-- The inverse `x ↦ log (-x / (1 + x))` of `orderedBellLimitMap`, written as a difference of
logarithms. -/
private def orderedBellLimitInv (x : ℝ) : ℝ :=
  Real.log (-x) - Real.log (1 + x)

private theorem orderedBellLimitInv_eq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    orderedBellLimitInv x = Real.log (-x / (1 + x)) := by
  rw [orderedBellLimitInv, Real.log_div (by linarith [hx.2]) (by linarith [hx.1])]

private theorem orderedBellLimitMap_inv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    orderedBellLimitMap (orderedBellLimitInv x) = x := by
  have h1 : 0 < -x := by linarith [hx.2]
  have h2 : 0 < 1 + x := by linarith [hx.1]
  rw [orderedBellLimitMap, orderedBellLimitInv, neg_sub, Real.exp_sub, Real.exp_log h2,
    Real.exp_log h1]
  have hx0 : x ≠ 0 := by linarith [hx.2]
  have h : 1 + (1 + x) / -x = (-x)⁻¹ := by
    field_simp
    ring
  rw [h, inv_inv, neg_neg]

private theorem orderedBellLimitInv_map (u : ℝ) :
    orderedBellLimitInv (orderedBellLimitMap u) = u := by
  have hx := orderedBellLimitMap_mem_Ioo u
  rw [orderedBellLimitInv_eq hx, orderedBellLimitMap]
  have he := Real.exp_pos (-u)
  have h : -(-(1 + Real.exp (-u))⁻¹) / (1 + -(1 + Real.exp (-u))⁻¹) = Real.exp u := by
    rw [Real.exp_neg] at he ⊢
    have := Real.exp_pos u
    field_simp
    ring
  rw [h, Real.log_exp]

private theorem hasDerivAt_orderedBellLimitInv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 0) :
    HasDerivAt orderedBellLimitInv (1 / (x * (1 + x))) x := by
  have h1 : -x ≠ 0 := by linarith [hx.2]
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have h := ((hasDerivAt_neg x).log h1).sub (((hasDerivAt_id' x).const_add 1).log h2)
  have hx0 : x ≠ 0 := by linarith [hx.2]
  rw [show (1 / (x * (1 + x))) = -1 / -x - 1 / (1 + x) by field_simp; ring]
  exact h

private theorem cauchyPDF_pi (u : ℝ) :
    cauchyPDF 0 NNReal.pi u = ENNReal.ofReal (Real.pi ^ 2 + u ^ 2)⁻¹ := by
  rw [cauchyPDF_def]
  congr 1
  simp only [cauchyPDFReal_def, NNReal.coe_real_pi, sub_zero]
  have := Real.pi_pos
  field_simp
  ring

/-- **The density of the ordered Bell limit law** (RealRooted issue #2367). The limit law has
density `1 / ((-x) (1 + x) (π ^ 2 + log (-x / (1 + x)) ^ 2))` with respect to Lebesgue
measure on `(-1, 0)`, and no mass outside. -/
theorem orderedBellLimitLaw_eq_withDensity :
    (orderedBellLimitLaw : Measure ℝ) =
      (volume.restrict (Ioo (-1 : ℝ) 0)).withDensity
        fun x => ENNReal.ofReal (orderedBellLimitDensity x) := by
  ext A hA
  change (cauchyMeasure 0 NNReal.pi).map orderedBellLimitMap A = _
  have himg : orderedBellLimitInv '' (A ∩ Ioo (-1) 0) = orderedBellLimitMap ⁻¹' A := by
    ext u
    refine ⟨?_, fun hu => ⟨orderedBellLimitMap u, ⟨hu, orderedBellLimitMap_mem_Ioo u⟩,
      orderedBellLimitInv_map u⟩⟩
    rintro ⟨x, ⟨hxA, hx⟩, rfl⟩
    simpa [mem_preimage, orderedBellLimitMap_inv hx] using hxA
  rw [Measure.map_apply continuous_orderedBellLimitMap.measurable hA,
    cauchyMeasure_of_scale_ne_zero _ NNReal.pi_ne_zero,
    withDensity_apply _ (continuous_orderedBellLimitMap.measurable hA), withDensity_apply _ hA,
    Measure.restrict_restrict hA, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul (hA.inter measurableSet_Ioo)
      (fun x hx => (hasDerivAt_orderedBellLimitInv hx.2).hasDerivWithinAt)
      (fun x hx y hy hxy => by
        rw [← orderedBellLimitMap_inv hx.2, ← orderedBellLimitMap_inv hy.2, hxy])]
  refine setLIntegral_congr_fun (hA.inter measurableSet_Ioo) fun x hx => ?_
  have h1 : 0 < -x := by linarith [hx.2.2]
  have h2 : 0 < 1 + x := by linarith [hx.2.1]
  rw [cauchyPDF_pi, ← ENNReal.ofReal_mul (abs_nonneg _), orderedBellLimitDensity,
    orderedBellLimitInv_eq hx.2]
  congr 1
  rw [show x * (1 + x) = -((-x) * (1 + x)) by ring, one_div, one_div, abs_inv, abs_neg,
    abs_of_pos (mul_pos h1 h2)]
  field_simp

/-! ### Weak convergence on a compact interval implies `W₁` convergence -/

private theorem cdf_eq_zero_of_ae_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b s : ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b) (hs : s < a) : cdf ν s = 0 := by
  have hsub : Iic s ⊆ {x | x ∉ Icc a b} := fun x hx hx' => by
    linarith [mem_Iic.1 hx, hx'.1]
  rw [cdf_eq_real, measureReal_def, measure_mono_null hsub (ae_iff.1 hν), ENNReal.toReal_zero]

private theorem cdf_eq_one_of_ae_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b s : ℝ}
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b) (hs : b ≤ s) : cdf ν s = 1 := by
  have hsub : (Iic s)ᶜ ⊆ {x | x ∉ Icc a b} := fun x hx hx' => hx (hx'.2.trans hs)
  have h : ν (Iic s)ᶜ = 0 := measure_mono_null hsub (ae_iff.1 hν)
  rw [cdf_eq_real, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 h,
    ENNReal.toReal_one]

private theorem enorm_cdf_sub_le_indicator {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b) (s : ℝ) :
    ‖cdf μ s - cdf ν s‖ₑ ≤ (Icc a b).indicator 1 s := by
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs, Pi.one_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one,
      abs_le]
    constructor <;> linarith [cdf_nonneg μ s, cdf_le_one μ s, cdf_nonneg ν s, cdf_le_one ν s]
  · rcases not_and_or.1 hs with hs | hs
    · rw [cdf_eq_zero_of_ae_mem_Icc hμ (not_le.1 hs), cdf_eq_zero_of_ae_mem_Icc hν (not_le.1 hs)]
      simp
    · rw [cdf_eq_one_of_ae_mem_Icc hμ (not_le.1 hs).le,
        cdf_eq_one_of_ae_mem_Icc hν (not_le.1 hs).le]
      simp

private theorem measure_singleton_of_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : ContinuousAt (cdf μ) s) : μ {s} = 0 := by
  rw [← measure_cdf μ, StieltjesFunction.measure_singleton,
    leftLim_eq_of_tendsto (hs.tendsto.mono_left nhdsWithin_le_nhds), sub_self,
    ENNReal.ofReal_zero]

/-- On a fixed compact interval, weak convergence of probability laws on `ℝ` implies
convergence in the Wasserstein distance `W₁`. -/
theorem tendsto_wassersteinEDist_of_tendsto_of_ae_mem_Icc {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : Tendsto μs l (𝓝 μ)) {a b : ℝ}
    (hs : ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure ℝ), x ∈ Icc a b)
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc a b) :
    Tendsto (fun i => TauCeti.wassersteinEDist 1 (μs i : Measure ℝ) μ) l (𝓝 0) := by
  simp_rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  rw [← lintegral_zero]
  refine tendsto_lintegral_filter_of_dominated_convergence ((Icc a b).indicator 1)
    (Eventually.of_forall fun i => ((monotone_cdf _).measurable.sub
      (monotone_cdf _).measurable).eNorm)
    (hs.mono fun i hi => ae_of_all _ (enorm_cdf_sub_le_indicator hi hμ))
    (by
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top)
    ?_
  have hc : ∀ᵐ s ∂(volume : Measure ℝ), ContinuousAt (cdf μ) s :=
    ae_iff.2 ((monotone_cdf _).countable_not_continuousAt.measure_zero _)
  filter_upwards [hc] with s hs
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (E := Iic s) (by rw [frontier_Iic]; exact measure_singleton_of_continuousAt hs)
  have hF : Tendsto (fun i => cdf (μs i : Measure ℝ) s) l (𝓝 (cdf (μ : Measure ℝ) s)) := by
    simp only [cdf_eq_real, measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  have h0 := (hF.sub_const (cdf (μ : Measure ℝ) s)).eNorm
  rwa [sub_self, eNorm_zero] at h0

/-! ### `W₁` convergence of ordered Bell and diamond-product root laws -/

private theorem sum_dirac_apply_eq_zero (s : Multiset ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ r ∈ s, r ∉ S) : (s.map Measure.dirac).sum S = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply' _ hS,
      ih fun r hr => h r (Multiset.mem_cons_of_mem hr),
      Set.indicator_of_notMem (h a (Multiset.mem_cons_self a s))]
    simp

private theorem ae_mem_Icc_empiricalRootLaw {p : ℝ[X]} (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) :
    ∀ᵐ x ∂(empiricalRootLaw p : Measure ℝ), x ∈ Icc (-1 : ℝ) 0 := by
  by_cases h : IsProbabilityMeasure (empiricalRootMeasure p)
  · have he : empiricalRootLaw p = ⟨empiricalRootMeasure p, h⟩ := by
      unfold empiricalRootLaw
      exact dite_eq_left_of_eq_true (eq_true h)
    rw [he]
    change ∀ᵐ x ∂empiricalRootMeasure p, x ∈ Icc (-1 : ℝ) 0
    rw [ae_iff, empiricalRootMeasure, smul_apply, rootCountingMeasure,
      sum_dirac_apply_eq_zero (S := {a | a ∉ Icc (-1 : ℝ) 0}) _ measurableSet_Icc.compl
        fun r hr hrc => hrc (hp.mem_of_mem_roots hr), smul_zero]
  · have he : empiricalRootLaw p = ⟨Measure.dirac 0, inferInstance⟩ := by
      unfold empiricalRootLaw
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [he]
    change ∀ᵐ x ∂Measure.dirac (0 : ℝ), x ∈ Icc (-1 : ℝ) 0
    exact (ae_dirac_iff measurableSet_Icc).2 ⟨by norm_num, le_rfl⟩

private theorem ae_mem_Icc_orderedBellLimitLaw :
    ∀ᵐ x ∂(orderedBellLimitLaw : Measure ℝ), x ∈ Icc (-1 : ℝ) 0 := by
  have hc : (orderedBellLimitLaw : Measure ℝ) (Ioo (-1 : ℝ) 0)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), orderedBellLimitLaw_Ioo,
      measure_univ, tsub_self]
  exact (ae_iff.2 hc : ∀ᵐ x ∂(orderedBellLimitLaw : Measure ℝ), x ∈ Ioo (-1 : ℝ) 0).mono
    fun x hx => Ioo_subset_Icc_self hx

/-- If the empirical root laws of `[-1, 0]`-rooted polynomials converge weakly to
`orderedBellLimitLaw`, they converge in `W₁`. -/
theorem tendsto_wasserstein_limitLaw_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {P : ι → ℝ[X]} (hP : ∀ i, IsRealRootedIn (Icc (-1 : ℝ) 0) (P i))
    (h : Tendsto (fun i => empiricalRootLaw (P i)) l (𝓝 orderedBellLimitLaw)) :
    Tendsto (fun i => TauCeti.wassersteinEDist 1 (empiricalRootLaw (P i) : Measure ℝ)
      orderedBellLimitLaw) l (𝓝 0) :=
  tendsto_wassersteinEDist_of_tendsto_of_ae_mem_Icc h
    (Eventually.of_forall fun i => ae_mem_Icc_empiricalRootLaw (hP i))
    ae_mem_Icc_orderedBellLimitLaw

/-- **`W₁` convergence of the ordered Bell root laws** (RealRooted issue #2367). The empirical
root laws of the ordered Bell polynomials converge to `orderedBellLimitLaw` in the Wasserstein
distance `W₁`. -/
theorem tendsto_wasserstein_orderedBell_limitLaw :
    Tendsto (fun N => TauCeti.wassersteinEDist 1
      (empiricalRootLaw (orderedBellPolynomial N) : Measure ℝ) orderedBellLimitLaw)
      atTop (𝓝 0) :=
  tendsto_wasserstein_limitLaw_of_tendsto (fun N => isRealRootedIn_orderedBellPolynomial N)
    orderedBellRootLimit

/-- Every triangular array of diamond products of `[-1, 0]`-rooted factors whose largest factor
degree is `o(N)` has empirical root laws converging to `orderedBellLimitLaw` in `W₁`. -/
theorem tendsto_wasserstein_diamondProductList_limitLaw {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {fs : ι → List ℝ[X]} {D : ι → ℕ}
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0)) :
    Tendsto (fun n => TauCeti.wassersteinEDist 1
      (empiricalRootLaw (diamondProductList (fs n)) : Measure ℝ) orderedBellLimitLaw)
      l (𝓝 0) :=
  tendsto_wasserstein_limitLaw_of_tendsto
    (fun n => isRealRootedIn_diamondProductList (hf n))
    (tendsto_empiricalRootLaw_diamondProductList_limit hf hD hN hsmall)

/-- The diamond powers of every fixed positive-degree `[-1, 0]`-rooted kernel have empirical
root laws converging to `orderedBellLimitLaw` in `W₁`. -/
theorem tendsto_wasserstein_derivProductPow_limitLaw {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : f.natDegree ≠ 0) :
    Tendsto (fun n => TauCeti.wassersteinEDist 1
      (empiricalRootLaw (derivProductPow (X * (X + 1)) (betaCoeff 1) f n) : Measure ℝ)
      orderedBellLimitLaw) atTop (𝓝 0) :=
  tendsto_wasserstein_limitLaw_of_tendsto
    (fun n => isRealRootedIn_derivProductPow_betaCoeff_one hf n)
    (tendsto_empiricalRootLaw_derivProductPow_limit hf hpos)

end RealRooted
