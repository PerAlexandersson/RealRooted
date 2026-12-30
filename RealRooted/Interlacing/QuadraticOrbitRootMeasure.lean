module

public import RealRooted.Interlacing.QuadraticDifferentialOrbit
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import RealRooted.Interlacing.QuadraticPFInterlacing

/-!
# Empirical root measures of a quadratic differential orbit

For the orbit `P 0 = 1`, `P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` of
`rhoGammaOperator`, RealRooted issue #2114 studies the empirical measures

`μ_n = (1 / n) ∑_{P_n(r) = 0} δ_{-r / n}`

of the scaled negative roots.  This file formalizes the first, finite layer of that issue
in the unconditional region `2 ≤ ρ`, `0 ≤ γ`, where every row is PF:

* `scaledNegRootMeasure p n` is the measure `(1 / n) ∑ δ_{-r / n}` over the real roots of `p`,
  with multiplicity; its integrals are finite averages over the roots;
* its moments are the signed Newton sums, `∫ y ^ k dμ_n = (-1) ^ k S_k / n ^ (k + 1)`;
* for the orbit, `μ_n` is a probability measure for `n ≥ 1`, it lives on
  `[0, γ + ρ (n - 1) / 2]`, its first two moments are explicit and converge to the limiting
  moments `m₁ = ρ / 2` and `m₂ = 2 (ρ ^ 2 - 1) / 3` of issue #2110;
* the family `μ_n` is tight (uniformly bounded first moment and Markov's inequality), so by
  Prokhorov's theorem every sequence of these root distributions has a weakly convergent
  subsequence, and every such weak limit lives on `[0, ∞)`.  The general facts used here,
  `measure_Ioi_le_integral_pow` (Markov's inequality for the `j`-th moment) and
  `isTightMeasureSet_range_of_integral_le` (bounded first moments on `[0, ∞)` give tightness),
  are stated for arbitrary finite measures.

The identification of the limit through all moments is in `QuadraticOrbitLimitMeasure`, its
support `[0, b(ρ)]` in `QuadraticOrbitEndpoint` and its density in
`QuadraticOrbitLimitDensity`.
-/

public section

open Polynomial MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace RealRooted

/-- The empirical measure `(1 / n) ∑_{p(r) = 0} δ_{-r / n}` of the scaled negative real roots
of `p`, each root counted with multiplicity.  For `n = 0` it is the zero measure. -/
def scaledNegRootMeasure (p : ℝ[X]) (n : ℕ) : Measure ℝ :=
  (n : ℝ≥0)⁻¹ • ((p.roots.map fun r : ℝ => -r / (n : ℝ)).map Measure.dirac).sum

private lemma integrable_and_integral_multiset_sum_dirac (s : Multiset ℝ) (f : ℝ → ℝ) :
    Integrable f (s.map Measure.dirac).sum ∧
      ∫ y, f y ∂(s.map Measure.dirac).sum = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨ha.add_measure ih.1, by rw [integral_add_measure ha ih.1, integral_dirac, ih.2]⟩

private lemma multiset_sum_dirac_apply (s : Multiset ℝ) (A : Set ℝ) :
    (s.map Measure.dirac).sum A = (s.map (A.indicator 1)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Measure.dirac_apply]

/-- Every real function is integrable for the empirical root measure. -/
theorem integrable_scaledNegRootMeasure (p : ℝ[X]) (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (scaledNegRootMeasure p n) :=
  (integrable_and_integral_multiset_sum_dirac _ f).1.smul_measure_nnreal

/-- Integrals against the empirical root measure are averages over the scaled roots. -/
theorem integral_scaledNegRootMeasure (p : ℝ[X]) (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(scaledNegRootMeasure p n) =
      (n : ℝ)⁻¹ * (p.roots.map fun r => f (-r / n)).sum := by
  rw [scaledNegRootMeasure, integral_smul_nnreal_measure,
    (integrable_and_integral_multiset_sum_dirac _ f).2, Multiset.map_map]
  simp [NNReal.smul_def]

/-- The empirical root measure of a set counts the scaled roots in it. -/
theorem scaledNegRootMeasure_apply (p : ℝ[X]) (n : ℕ) (A : Set ℝ) :
    scaledNegRootMeasure p n A =
      ((n : ℝ≥0)⁻¹ : ℝ≥0) * (p.roots.map fun r => A.indicator 1 (-r / n)).sum := by
  rw [scaledNegRootMeasure, FunLike.coe_smul, Pi.smul_apply, multiset_sum_dirac_apply,
    Multiset.map_map]
  rfl

/-- A split polynomial of degree `n ≠ 0` has a probability empirical root measure. -/
theorem isProbabilityMeasure_scaledNegRootMeasure {p : ℝ[X]} (hp : p.Splits) {n : ℕ}
    (hdeg : p.natDegree = n) (hn : n ≠ 0) :
    IsProbabilityMeasure (scaledNegRootMeasure p n) := by
  constructor
  rw [scaledNegRootMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, mul_one, ← hp.natDegree_eq_card_roots, hdeg]
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, inv_mul_cancel₀ (by exact_mod_cast hn),
    ENNReal.coe_one]

/-- The empirical root measure is a finite measure. -/
instance isFiniteMeasure_scaledNegRootMeasure (p : ℝ[X]) (n : ℕ) :
    IsFiniteMeasure (scaledNegRootMeasure p n) := by
  constructor
  rw [scaledNegRootMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Multiset.map_const', Multiset.sum_replicate,
    nsmul_eq_mul, mul_one]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top _)

/-- The `k`-th moment of the empirical root measure is the signed scaled Newton sum. -/
theorem integral_pow_scaledNegRootMeasure {p : ℝ[X]} (hp : p.Splits) (n k : ℕ) :
    ∫ y, y ^ k ∂(scaledNegRootMeasure p n) = (-1) ^ k * newtonSum p k / n ^ (k + 1) := by
  rw [integral_scaledNegRootMeasure, newtonSum_eq_roots_powerSum hp, Multiset.powerSum]
  have hmap : (p.roots.map fun r : ℝ => (-r / (n : ℝ)) ^ k) =
      p.roots.map fun r => (-1) ^ k / (n : ℝ) ^ k * r ^ k := by
    refine Multiset.map_congr rfl fun r _ => ?_
    rw [div_pow, neg_pow]
    ring
  rw [hmap, Multiset.sum_map_mul_left]
  ring

/-- If all roots are nonpositive, the empirical root measure gives no mass to `(-∞, 0)`. -/
theorem scaledNegRootMeasure_Iio_zero {p : ℝ[X]} (hp : ∀ r ∈ p.roots, r ≤ 0) (n : ℕ) :
    scaledNegRootMeasure p n (Set.Iio 0) = 0 := by
  rw [scaledNegRootMeasure_apply]
  have hmap : (p.roots.map fun r => (Set.Iio (0 : ℝ)).indicator 1 (-r / n)) =
      p.roots.map fun _ => (0 : ℝ≥0∞) := by
    refine Multiset.map_congr rfl fun r hr => Set.indicator_of_notMem ?_ _
    exact not_lt.2 (div_nonneg (neg_nonneg.2 (hp r hr)) n.cast_nonneg)
  simp [hmap]

/-- For a PF polynomial every scaled root `-r / n` lies in `[0, -S₁ / n]`. -/
theorem IsPFPolynomial.scaledNegRootMeasure_compl_Icc {p : ℝ[X]} (hp : IsPFPolynomial p)
    (n : ℕ) : scaledNegRootMeasure p n (Set.Icc 0 (-newtonSum p 1 / n))ᶜ = 0 := by
  have hS : newtonSum p 1 = p.roots.sum := by
    simp [newtonSum_eq_roots_powerSum hp.splits, Multiset.powerSum]
  rw [scaledNegRootMeasure_apply, hS]
  have hmap : (p.roots.map fun r : ℝ =>
      (Set.Icc 0 (-p.roots.sum / (n : ℝ)))ᶜ.indicator 1 (-r / (n : ℝ))) =
      p.roots.map fun _ => (0 : ℝ≥0∞) := by
    refine Multiset.map_congr rfl fun r hr => Set.indicator_of_notMem ?_ _
    rw [Set.notMem_compl_iff]
    have hnonneg : ∀ x ∈ p.roots.map Neg.neg, (0 : ℝ) ≤ x := by
      simp only [Multiset.mem_map]
      rintro x ⟨s, hs, rfl⟩
      exact neg_nonneg.2 (hp.roots_nonpos s hs)
    have hle := Multiset.single_le_sum hnonneg (-r) (Multiset.mem_map_of_mem _ hr)
    rw [Multiset.sum_map_neg'] at hle
    exact ⟨div_nonneg (neg_nonneg.2 (hp.roots_nonpos r hr)) n.cast_nonneg,
      div_le_div_of_nonneg_right hle n.cast_nonneg⟩
  simp [hmap]

/-- With nonpositive roots, the absolute first moment equals the first moment. -/
theorem integral_abs_scaledNegRootMeasure {p : ℝ[X]} (hp : ∀ r ∈ p.roots, r ≤ 0) (n : ℕ) :
    ∫ y, |y| ∂(scaledNegRootMeasure p n) = ∫ y, y ∂(scaledNegRootMeasure p n) := by
  rw [integral_scaledNegRootMeasure, integral_scaledNegRootMeasure]
  congr 2
  exact Multiset.map_congr rfl fun r hr =>
    abs_of_nonneg (div_nonneg (neg_nonneg.2 (hp r hr)) n.cast_nonneg)

/-- Markov's inequality for an empirical root measure with nonpositive roots. -/
theorem scaledNegRootMeasure_lt_abs_le {p : ℝ[X]} (hp : ∀ r ∈ p.roots, r ≤ 0) (n : ℕ)
    {R : ℝ} (hR : 0 < R) :
    scaledNegRootMeasure p n {y | R < ‖y‖} ≤
      ENNReal.ofReal ((∫ y, y ∂(scaledNegRootMeasure p n)) / R) := by
  set μ := scaledNegRootMeasure p n
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun y => |y|)
    (Eventually.of_forall fun y => abs_nonneg y) (integrable_scaledNegRootMeasure p n _) R
  rw [integral_abs_scaledNegRootMeasure hp] at hmarkov
  calc μ {y | R < ‖y‖} ≤ μ {y | R ≤ |y|} :=
        measure_mono fun y hy => le_of_lt (by simpa [Real.norm_eq_abs] using hy)
    _ = ENNReal.ofReal (μ.real {y | R ≤ |y|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((∫ y, y ∂μ) / R) :=
        ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hR]; linarith)

/-- Markov's inequality for the `j`-th moment of a finite measure without mass on `(-∞, 0)`. -/
theorem measure_Ioi_le_integral_pow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {j : ℕ} (hint : Integrable (fun y : ℝ => y ^ j) μ) {R : ℝ}
    (hR : 0 < R) : μ (Set.Ioi R) ≤ ENNReal.ofReal ((∫ y, y ^ j ∂μ) / R ^ j) := by
  have hnn : 0 ≤ᵐ[μ] fun y : ℝ => y ^ j :=
    ae_iff.2 (measure_mono_null (fun y hy => not_le.1 fun h => hy (pow_nonneg h j)) h0)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hint (R ^ j)
  have hRj : 0 < R ^ j := pow_pos hR j
  calc μ (Set.Ioi R) ≤ μ {y | R ^ j ≤ y ^ j} :=
        measure_mono fun y (hy : R < y) => pow_le_pow_left₀ hR.le hy.le j
    _ = ENNReal.ofReal (μ.real {y | R ^ j ≤ y ^ j}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((∫ y, y ^ j ∂μ) / R ^ j) :=
        ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hRj]; linarith)

/-- **Tightness from bounded first moments.**  A family of finite measures on `[0, ∞)` whose
first moments are bounded by `C` is tight. -/
theorem isTightMeasureSet_range_of_integral_le {ι : Type*} {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] (h0 : ∀ i, μ i (Set.Iio 0) = 0)
    (hint : ∀ i, Integrable (fun y : ℝ => y) (μ i)) {C : ℝ} (hC : ∀ i, ∫ y, y ∂(μ i) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (C / R)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [iSup_range]
  refine iSup_le fun i => ?_
  have hsub : {y : ℝ | R < ‖y‖} ⊆ Set.Iio 0 ∪ Set.Ioi R := fun y hy => by
    rcases lt_or_ge y 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [Set.mem_ofPred_eq, Real.norm_of_nonneg h] at hy)
  calc μ i {y | R < ‖y‖} ≤ μ i (Set.Ioi R) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [h0 i, zero_add]))
    _ ≤ ENNReal.ofReal ((∫ y, y ^ 1 ∂(μ i)) / R ^ 1) :=
        measure_Ioi_le_integral_pow (h0 i) (by simpa using hint i) hR
    _ ≤ ENNReal.ofReal (C / R) := by
        simp only [pow_one]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hC i) hR.le)

/-! ### The quadratic differential orbit -/

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- In the region `2 ≤ ρ`, `0 ≤ γ`, the empirical root measure of row `n ≥ 1` is a
probability measure. -/
theorem IsQuadraticDifferentialOrbit.isProbability_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) {n : ℕ}
    (hn : n ≠ 0) : IsProbabilityMeasure (scaledNegRootMeasure (P n) n) :=
  isProbabilityMeasure_scaledNegRootMeasure (hP.isPFPolynomial hρ hγ n).splits
    (hP.monic_and_natDegree_eq n).2 hn

/-- The empirical root measure of every orbit row lives on `[0, γ + ρ (n - 1) / 2]`. -/
theorem IsQuadraticDifferentialOrbit.rootMeasure_compl_Icc
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    scaledNegRootMeasure (P n) n (Set.Icc 0 (γ + ρ * (n - 1) / 2))ᶜ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [scaledNegRootMeasure]
  have h := (hP.isPFPolynomial hρ hγ n).scaledNegRootMeasure_compl_Icc n
  rwa [hP.neg_newtonSum_one_eq n, quadraticOrbitFirstMoment,
    show ((n : ℝ) * γ + ρ * n * (n - 1) / 2) / n = γ + ρ * (n - 1) / 2 by
      field_simp] at h

/-- The first moment of the empirical root measure is `S₁ / n ^ 2`. -/
theorem IsQuadraticDifferentialOrbit.integral_id_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ y, y ∂(scaledNegRootMeasure (P n) n) = quadraticOrbitFirstMoment ρ γ n / n ^ 2 := by
  have h := integral_pow_scaledNegRootMeasure (hP.isPFPolynomial hρ hγ n).splits n 1
  simp only [pow_one] at h
  rw [h, ← hP.neg_newtonSum_one_eq n]
  ring

/-- The second moment of the empirical root measure is `S₂ / n ^ 3`. -/
theorem IsQuadraticDifferentialOrbit.integral_sq_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ y, y ^ 2 ∂(scaledNegRootMeasure (P n) n) =
      quadraticOrbitSecondMoment ρ γ n / n ^ 3 := by
  rw [integral_pow_scaledNegRootMeasure (hP.isPFPolynomial hρ hγ n).splits n 2,
    hP.newtonSum_two_eq n]
  ring

/-- The scaled first moments converge to `m₁ = ρ / 2`, independently of `γ`. -/
theorem tendsto_quadraticOrbitFirstMoment_div (ρ γ : ℝ) :
    Tendsto (fun n : ℕ => quadraticOrbitFirstMoment ρ γ n / n ^ 2) atTop (𝓝 (ρ / 2)) := by
  have hg : Continuous fun t : ℝ => ρ / 2 + (γ - ρ / 2) * t := by fun_prop
  have h := (hg.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  simp only [mul_zero, add_zero] at h
  refine h.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Function.comp_apply, quadraticOrbitFirstMoment]
  field_simp
  ring

/-- The scaled second moments converge to `m₂ = 2 (ρ ^ 2 - 1) / 3`, independently of `γ`. -/
theorem tendsto_quadraticOrbitSecondMoment_div (ρ γ : ℝ) :
    Tendsto (fun n : ℕ => quadraticOrbitSecondMoment ρ γ n / n ^ 3) atTop
      (𝓝 (2 * (ρ ^ 2 - 1) / 3)) := by
  have hg : Continuous fun t : ℝ => (ρ ^ 2 - 1) * (1 - t) * (2 - t) / 3 +
      (4 * ρ * γ - ρ ^ 2 + 2) * (t - t ^ 2) / 2 + γ ^ 2 * t ^ 2 := by fun_prop
  have h := (hg.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  refine (h.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)).trans_eq (by norm_num [mul_comm])
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Function.comp_apply, quadraticOrbitSecondMoment]
  field_simp

/-- The first moments of the empirical root measures are uniformly bounded by `γ + ρ / 2`. -/
theorem IsQuadraticDifferentialOrbit.integral_id_rootMeasure_le
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ y, y ∂(scaledNegRootMeasure (P n) n) ≤ γ + ρ / 2 := by
  rw [hP.integral_id_rootMeasure hρ hγ, quadraticOrbitFirstMoment]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero]
    norm_num
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hγ (mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sub_nonneg.2 hn1)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) (by positivity : (0 : ℝ) ≤ n)]

/-- **Tightness.** In the region `2 ≤ ρ`, `0 ≤ γ`, the empirical root measures of the orbit
form a tight family. -/
theorem IsQuadraticDifferentialOrbit.isTightMeasureSet_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) :
    IsTightMeasureSet (Set.range fun n => scaledNegRootMeasure (P n) n) :=
  isTightMeasureSet_range_of_integral_le
    (fun n => scaledNegRootMeasure_Iio_zero (hP.isPFPolynomial hρ hγ n).roots_nonpos n)
    (fun _ => integrable_scaledNegRootMeasure _ _ _) (hP.integral_id_rootMeasure_le hρ hγ)

/-- **Prokhorov.** Any set of probability measures, each an empirical root measure of the
orbit, has compact closure in the topology of weak convergence. -/
theorem IsQuadraticDifferentialOrbit.isCompact_closure_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    {S : Set (ProbabilityMeasure ℝ)}
    (hS : ∀ μ ∈ S, ∃ n, (μ : Measure ℝ) = scaledNegRootMeasure (P n) n) :
    IsCompact (closure S) := by
  refine isCompact_closure_of_isTightMeasureSet
    ((hP.isTightMeasureSet_rootMeasure hρ hγ).subset ?_)
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨n, hn⟩ := hS μ hμ
  exact ⟨n, hn.symm⟩

/-- Every sequence of empirical root distributions of the orbit has a weakly convergent
subsequence. -/
theorem IsQuadraticDifferentialOrbit.tendsto_subseq_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) (m : ℕ → ℕ)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  have hK := hP.isCompact_closure_rootMeasure hρ hγ (S := Set.range ν) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨m k, hν k⟩)
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  exact ⟨μ, φ, hφ, hlim⟩

/-- Every weak limit of a sequence of empirical root distributions of the orbit gives no mass
to `(-∞, 0)`. -/
theorem IsQuadraticDifferentialOrbit.limit_Iio_zero_eq_zero
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) (m : ℕ → ℕ)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Iio 0) = 0 := by
  refine nonpos_iff_eq_zero.1 ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    isOpen_Iio).trans ?_)
  simp only [hν, scaledNegRootMeasure_Iio_zero (hP.isPFPolynomial hρ hγ _).roots_nonpos,
    liminf_const, le_refl]

end RealRooted
