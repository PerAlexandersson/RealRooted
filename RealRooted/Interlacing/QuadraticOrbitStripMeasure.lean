/-
Copyright (c) 2026 The RealRooted contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The RealRooted contributors
-/
module

public import RealRooted.Interlacing.QuadraticOrbitCriticalStrip
public import RealRooted.Interlacing.QuadraticOrbitLimitMeasure
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import all RealRooted.Interlacing.QuadraticOrbitCriticalStrip
import all RealRooted.Interlacing.QuadraticOrbitEndpoint
import all RealRooted.Interlacing.QuadraticOrbitLimitMeasure
import all RealRooted.Interlacing.QuadraticOrbitLimitMoments
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Nat.Choose.Central

/-!
# Conditional limiting root measures on the critical strip

RealRooted issue #2114, §5, considers the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` on the critical strip
`ρ_* = 2 sin (π / 4 + 1 / 2) ≤ ρ < 2`.  Real-rootedness of the rows is not known there, so the
statements about a limiting measure and its upper endpoint are **conditional on real-rooted rows
occurring at arbitrarily large indices**.  This file proves these conditional statements; it does
not prove the hypothesis.

* `IsQuadraticDifferentialOrbit.limitMoment_nonneg`: for `ρ, γ ≥ 0`, if real-rooted rows occur
  at arbitrarily large indices, then all limiting moments `m_k` are nonnegative.
* `IsQuadraticDifferentialOrbit.tendsto_rootMeasure_of_splits`: for `ρ, γ ≥ 0` and ranks
  `m k → ∞` with real-rooted rows `P (m k)`, the empirical root measures converge weakly to a
  probability measure with moments `m_j`, on `[0, 4 (2 ρ + 1)]`.
* `summable_quadraticOrbitLimitMoment_of_nonneg`,
  `not_summable_quadraticOrbitLimitMoment_of_nonneg`: on the strip, if all `m_k ≥ 0`, the moment
  series `∑ m_k t ^ k` has radius of convergence exactly `1 / b(ρ)`, where
  `b(ρ) = 4 v / (δ (1 + v²))` is `quadraticOrbitStripEndpoint ρ`.
* `measure_compl_Icc_quadraticOrbitStripEndpoint`,
  `measure_Ioi_pos_of_lt_quadraticOrbitStripEndpoint`: on the strip, every compactly supported
  probability measure on `[0, ∞)` with moments `m_k` lives on `[0, b(ρ)]` and charges `(y, ∞)`
  for every `y < b(ρ)`.  So `b(ρ)` is the top of its support.
* `IsQuadraticDifferentialOrbit.tendsto_rootMeasure_strip`: the conditional limit theorem on the
  strip.  Along real-rooted rows, the root measures converge weakly to a probability measure with
  moments `m_j` whose support has top `b(ρ)`.

Below `ρ_*` some `m_k` is negative (`exists_quadraticOrbitLimitMoment_neg`), so the hypothesis
fails there.  On the strip, whether a positive measure with the moments `m_k` exists is open,
and so is full support (no gaps) on `[0, b(ρ)]`.

## Proof

The limit theorem is the general moment limit theorem `exists_tendsto_of_tendsto_integral_pow`
of `QuadraticOrbitLimitMeasure`.  A real-rooted row has nonpositive roots, so its empirical root
measure lives on `[0, ∞)` and the limiting moments are nonnegative; the Catalan majorant
`m_k ≤ (2 ρ + 1) ^ k C_k` of `QuadraticOrbitPringsheim` then gives `m_k ≤ (4 (2 ρ + 1)) ^ k`.

The radius is §2 of the issue, through the `IsPrimitive` API of `QuadraticOrbitEndpoint`.  On the
strip `q > 0` everywhere, so `H = quadraticOrbitIntegral ρ` is an analytic primitive of `1 / q` on
all of `ℝ`.  The first positive critical point `a` of `φ = q H` has `φ(a) = 1 / b(ρ)`
(`QuadraticOrbitCriticalStrip`), and `φ' > 0` on `[0, a)`.  With nonnegative moments,
`IsPrimitive.radius` gives the radius `φ(a)`.  The support statements then follow from the
general support lemmas of `QuadraticOrbitEndpoint`.

The private API of `QuadraticOrbitPringsheim`, `QuadraticOrbitCriticalStrip`,
`QuadraticOrbitEndpoint`, `QuadraticOrbitLimitMeasure` and `QuadraticOrbitLimitMoments` is
imported with `import all`.
-/

public section

open PowerSeries Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### Real-rooted rows: nonnegative moments and the conditional limit theorem -/

section Orbit

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- A row with nonnegative coefficients has an empirical root measure on `[0, ∞)`. -/
private lemma IsQuadraticDifferentialOrbit.rootMeasure_Iio (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) : scaledNegRootMeasure (P n) n (Iio 0) = 0 :=
  scaledNegRootMeasure_Iio_zero (roots_nonpos_of_hasNonnegCoeffs (hP.hasNonnegCoeffs hρ hγ n)) n

/-- **Nonnegative limiting moments from real-rooted rows (issue #2114, §5).**  For `ρ, γ ≥ 0`,
if real-rooted rows `P n` occur at arbitrarily large indices `n`, then every limiting moment
`m_k = quadraticOrbitLimitMoment ρ k` is nonnegative. -/
theorem IsQuadraticDifferentialOrbit.limitMoment_nonneg (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hs : ∃ᶠ n in atTop, (P n).Splits) (k : ℕ) :
    0 ≤ quadraticOrbitLimitMoment ρ k := by
  by_contra hk
  push Not at hk
  obtain ⟨n, hn, hneg⟩ :=
    (hs.and_eventually ((hP.tendsto_signedNewtonSum_div k).eventually_lt_const hk)).exists
  rw [← integral_pow_scaledNegRootMeasure hn] at hneg
  have hae : ∀ᵐ y ∂(scaledNegRootMeasure (P n) n), 0 ≤ y :=
    ae_iff.2 (measure_mono_null (fun _ hy => not_le.1 hy) (hP.rootMeasure_Iio hρ hγ n))
  refine absurd (integral_nonneg_of_ae ?_) (not_le.2 hneg)
  filter_upwards [hae] with y hy using pow_nonneg hy k

/-- With nonnegative limiting moments, `m_k ≤ (4 (2 ρ + 1)) ^ k`. -/
private lemma limitMoment_le_of_nonneg (hρ : 0 ≤ ρ) (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (k : ℕ) : quadraticOrbitLimitMoment ρ k ≤ (4 * (2 * ρ + 1)) ^ k := by
  have hC : (catalan k : ℝ) ≤ 4 ^ k := by
    have : catalan k ≤ 4 ^ k := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)
    exact_mod_cast this
  refine (moment_le_catalan hρ hm k).trans ?_
  rw [mul_pow, mul_comm (4 ^ k)]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

/-- **Conditional weak convergence (issue #2114, §5).**  Let `ρ, γ ≥ 0` and let `ν k` be the
empirical root distributions of rows `m k → ∞` that are real-rooted.  Then `ν k` converges
weakly to a probability measure `μ` on `[0, 4 (2 ρ + 1)]` with the limiting moments `m_j`.  No
lower bound on `ρ` is assumed: real-rootedness of the rows `P (m k)` is the hypothesis. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure_of_splits
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hs : ∀ k, (P (m k)).Splits)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc 0 (4 * (2 * ρ + 1)))ᶜ = 0 ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j) ∧
      Tendsto ν atTop (𝓝 μ) := by
  have hnn := hP.limitMoment_nonneg hρ hγ (hm.frequently (Frequently.of_forall hs))
  refine exists_tendsto_of_tendsto_integral_pow (by positivity)
    (fun k => by rw [hν k]; exact hP.rootMeasure_Iio hρ hγ _)
    (fun k j => by rw [hν k]; exact integrable_scaledNegRootMeasure _ _ _) (fun j => ?_)
    (limitMoment_le_of_nonneg hρ hnn)
  refine ((hP.tendsto_signedNewtonSum_div j).comp hm).congr fun k => ?_
  rw [hν k, integral_pow_scaledNegRootMeasure (hs k)]
  rfl

end Orbit

/-! ### The radius of the moment series on the strip -/

section Radius

variable {ρ : ℝ}

/-- For `0 ≤ ρ < 2`, `H = quadraticOrbitIntegral ρ` is an analytic primitive of `1 / q` on all
of `ℝ`. -/
private lemma isPrimitive_strip (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (r : ℝ) :
    IsPrimitive ρ r (quadraticOrbitIntegral ρ) := by
  refine ⟨fun x _ => q_pos hρ0 hρ2 x, by simp [quadraticOrbitIntegral, neg_div, Real.arctan_neg],
    fun x _ => hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 x, fun x _ => ?_⟩
  have h1 : AnalyticAt ℝ (fun x => Real.arctan ((2 * x - ρ) / √(4 - ρ ^ 2))) x :=
    (analyticAt_arctan _).comp (by fun_prop)
  unfold quadraticOrbitIntegral
  fun_prop

/-- On the strip, with nonnegative limiting moments, the moment series has radius of
convergence `1 / b(ρ)`: `IsPrimitive.radius` at the first critical point `a` of `φ`. -/
private lemma radius_strip (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) :
    0 < quadraticOrbitStripEndpoint ρ ∧
      (∀ t, 0 ≤ t → t < (quadraticOrbitStripEndpoint ρ)⁻¹ →
        Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k) ∧
      ∀ t, (quadraticOrbitStripEndpoint ρ)⁻¹ < t →
        ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  have hρ0 : 0 ≤ ρ := (strip_facts hρ hρ2).1.le
  have ha0 := quadraticOrbitStripCriticalPoint_pos hρ hρ2
  set a := quadraticOrbitStripCriticalPoint ρ
  have hH := isPrimitive_strip hρ0 hρ2 (a + 1)
  have har : a < a + 1 := lt_add_one a
  have hd := fun x => (hasDerivAt_quadraticOrbitInverse hρ0 hρ2 x).deriv
  have hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * quadraticOrbitIntegral ρ x + 1 := fun x hx => by
    rw [← hd x]
    exact deriv_quadraticOrbitInverse_pos_of_lt_stripCritical hρ hρ2 hx.2
  have hcrit : (2 * a - ρ) * quadraticOrbitIntegral ρ a + 1 = 0 := by
    rw [← hd a]
    exact deriv_quadraticOrbitInverse_stripCritical hρ hρ2
  have hφ : phi ρ (quadraticOrbitIntegral ρ) a = (quadraticOrbitStripEndpoint ρ)⁻¹ :=
    quadraticOrbitInverse_stripCritical hρ hρ2
  have hτ := hH.phi_pos ha0 har hpos
  obtain ⟨h1, h2⟩ := hH.radius hm ha0 har hpos hcrit
  rw [hφ] at hτ h1 h2
  exact ⟨inv_pos.1 hτ, h1, h2⟩

/-- **Conditional radius, lower bound (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`, if all limiting
moments are nonnegative, then `∑ m_k t ^ k` converges for `0 ≤ t` with `t b(ρ) < 1`, where
`b(ρ) = quadraticOrbitStripEndpoint ρ`. -/
theorem summable_quadraticOrbitLimitMoment_of_nonneg {t : ℝ} (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (ht0 : 0 ≤ t)
    (ht : t * quadraticOrbitStripEndpoint ρ < 1) :
    Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  obtain ⟨hb, h1, -⟩ := radius_strip hρ hρ2 hm
  exact h1 t ht0 (by rwa [← one_div, lt_div_iff₀ hb])

/-- **Conditional radius, upper bound (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`, if all limiting
moments are nonnegative, then `∑ m_k t ^ k` diverges for `t b(ρ) > 1`.  So the radius of
convergence is exactly `1 / b(ρ)`. -/
theorem not_summable_quadraticOrbitLimitMoment_of_nonneg {t : ℝ}
    (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2) (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (ht : 1 < t * quadraticOrbitStripEndpoint ρ) :
    ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  obtain ⟨hb, -, h2⟩ := radius_strip hρ hρ2 hm
  exact h2 t (by rwa [← one_div, div_lt_iff₀ hb])

end Radius

/-! ### The top of the support on the strip -/

section Support

variable {ρ B : ℝ} {μ : Measure ℝ}

private lemma limitMoment_nonneg_of_measure (hsupp : μ (Icc 0 B)ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) (k : ℕ) :
    0 ≤ quadraticOrbitLimitMoment ρ k := by
  rw [← hmom k]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mem_ae_iff.2 hsupp] with x hx using pow_nonneg hx.1 k

private lemma measure_Iio_of_compl_Icc (hsupp : μ (Icc 0 B)ᶜ = 0) : μ (Iio 0) = 0 :=
  measure_mono_null (show Iio (0 : ℝ) ⊆ (Icc 0 B)ᶜ from fun _ hx h => not_le.2 hx h.1) hsupp

/-- **The conditional upper support bound (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`, every
probability measure `μ` on some `[0, B]` with the limiting moments `m_k` lives on `[0, b(ρ)]`,
`b(ρ) = quadraticOrbitStripEndpoint ρ`.  Whether such a `μ` exists is open. -/
theorem measure_compl_Icc_quadraticOrbitStripEndpoint (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 B)ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) :
    μ (Icc 0 (quadraticOrbitStripEndpoint ρ))ᶜ = 0 := by
  obtain ⟨hb, hsum, -⟩ := radius_strip hρ hρ2 (limitMoment_nonneg_of_measure hsupp hmom)
  have hIio := measure_Iio_of_compl_Icc hsupp
  refine measure_compl_Icc_of_Ioi hIio fun R hR => ?_
  have hR0 := hb.trans hR
  refine measure_Ioi_of_summable (fun j => ?_)
    (hsum _ (inv_nonneg.2 hR0.le) ((inv_lt_inv₀ hR0 hb).2 hR))
  rw [← hmom j]
  exact measure_Ioi_le_integral_pow hIio (integrable_of_compl_Icc hsupp (continuous_pow j)) hR0

/-- **The conditional endpoint is in the support (issue #2114, §5).**  For `ρ_* ≤ ρ < 2`, every
probability measure `μ` on some `[0, B]` with the limiting moments `m_k` charges `(y, ∞)` for
every `y < b(ρ)`.  Otherwise `m_j ≤ y₀ ^ j` with `y₀ < b(ρ)`, and the moment series would
converge beyond `1 / b(ρ)`. -/
theorem measure_Ioi_pos_of_lt_quadraticOrbitStripEndpoint (hρ : quadraticOrbitRhoStar ≤ ρ)
    (hρ2 : ρ < 2) [IsProbabilityMeasure μ] (hsupp : μ (Icc 0 B)ᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂μ = quadraticOrbitLimitMoment ρ k) {y : ℝ}
    (hy : y < quadraticOrbitStripEndpoint ρ) : 0 < μ (Ioi y) := by
  have hm := limitMoment_nonneg_of_measure hsupp hmom
  exact measure_Ioi_pos_of_not_summable (radius_strip hρ hρ2 hm).1
    (measure_Iio_of_compl_Icc hsupp) hmom
    (fun _ ht => not_summable_quadraticOrbitLimitMoment_of_nonneg hρ hρ2 hm ht) hy

end Support

/-! ### The conditional limit theorem on the strip -/

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- **Conditional limiting measure on the critical strip (issue #2114, §5).**  Let
`ρ_* ≤ ρ < 2`, `γ ≥ 0`, and let `ν k` be the empirical root distributions of rows `m k → ∞`
that are real-rooted (the hypothesis of the issue).  Then `ν k` converges weakly to a
probability measure `μ` with the limiting moments `m_j`.  It lives on `[0, b(ρ)]`, with
`b(ρ) = 4 v / (δ (1 + v²))` = `quadraticOrbitStripEndpoint ρ`, and charges `(y, ∞)` for every
`y < b(ρ)`.  So `b(ρ)` is the top of the support. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure_strip
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : quadraticOrbitRhoStar ≤ ρ) (hρ2 : ρ < 2)
    (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hs : ∀ k, (P (m k)).Splits)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc 0 (quadraticOrbitStripEndpoint ρ))ᶜ = 0 ∧
      (∀ y < quadraticOrbitStripEndpoint ρ, 0 < (μ : Measure ℝ) (Ioi y)) ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j) ∧
      Tendsto ν atTop (𝓝 μ) := by
  have hρ0 : 0 ≤ ρ := (strip_facts hρ hρ2).1.le
  obtain ⟨μ, hsupp, hmom, hlim⟩ := hP.tendsto_rootMeasure_of_splits hρ0 hγ ν hm hs hν
  exact ⟨μ, measure_compl_Icc_quadraticOrbitStripEndpoint hρ hρ2 hsupp hmom,
    fun _ hy => measure_Ioi_pos_of_lt_quadraticOrbitStripEndpoint hρ hρ2 hsupp hmom hy, hmom,
    hlim⟩

end RealRooted
