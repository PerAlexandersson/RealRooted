module

public import RealRooted.Interlacing.QuadraticOrbitLimitMoments
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import RealRooted.Interlacing.QuadraticOrbitRootMeasure

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Central
import RealRooted.Interlacing.QuadraticPFInterlacing

/-!
# Weak convergence of the empirical root measures of a quadratic differential orbit

For the orbit `P 0 = 1`, `P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` of `rhoGammaOperator`
with `2 ≤ ρ`, `0 ≤ γ`, RealRooted issue #2114 states that the empirical measures
`μ_n = (1 / n) ∑_{P_n(r) = 0} δ_{-r / n}` (`scaledNegRootMeasure (P n) n`) converge weakly to a
probability measure `μ_ρ` that does not depend on `γ`.  This file proves that statement, with the
compact support `[0, 4 ρ]` in place of the sharp support `[0, b(ρ)]` of the issue.

* `IsQuadraticDifferentialOrbit.tendsto_moment_rootMeasure`: the moments of `μ_n` converge to
  the limiting moments `m_k = quadraticOrbitLimitMoment ρ k` of issue #2110.
* `quadraticOrbitLimitMoment_le_catalan`, `quadraticOrbitLimitMoment_le`: for `2 ≤ ρ`,
  `0 ≤ m_k ≤ ρ ^ k C_k ≤ (4 ρ) ^ k`.  The proof writes the triangular identity of #2110 in the
  moment variables, `(k + 3) m_(k + 2) = (k + 2) K_(k + 1) + ∑_(i + j = k) (i + 2) m_(i + 1) K_j`
  with `K_j = ρ m_j - ∑_(a + b = j - 1) m_a m_b`, and uses `m_k ≥ 0` (all rows are PF) to get
  the Catalan-type recursion `m_(k + 1) ≤ ρ ∑_(i + j = k) m_i m_j`.  This replaces the analytic
  bound `|m_k| ≤ C B ^ k` of §1 of the issue.
* `IsQuadraticDifferentialOrbit.limit_compl_Icc`: every weak limit of root measures along ranks
  tending to infinity lives on `[0, 4 ρ]` (portmanteau and Markov's inequality with all moments).
* `IsQuadraticDifferentialOrbit.integral_pow_limit`: every such weak limit has moments `m_j`
  (uniform integrability from the bounds on the higher moments).
* `eq_of_integral_pow_eq_of_compl_Icc`: finite measures on a compact interval are determined by
  their moments (Weierstrass approximation).
* `exists_tendsto_of_tendsto_integral_pow`: the general moment limit theorem.  Probability
  measures on `[0, ∞)` whose moments converge to `M_j ≤ B ^ j` converge weakly to the unique
  probability measure on `[0, B]` with moments `M_j`.  The statements about the orbit below are
  its specializations, with `B = 4 ρ`; it is also used on the critical strip in
  `QuadraticOrbitStripMeasure`.
* `IsQuadraticDifferentialOrbit.tendsto_rootMeasure`: the main theorem.  Along any ranks tending
  to infinity, the root distributions converge weakly to a probability measure on `[0, 4 ρ]` with
  moments `m_j`; `IsQuadraticDifferentialOrbit.limit_eq`: the limit does not depend on `γ`.

The sharp endpoint `b(ρ)` is in `QuadraticOrbitEndpoint`, and the conditional statements on the
critical strip are in `QuadraticOrbitStripMeasure`.
-/

public section

open Polynomial MeasureTheory Filter Topology
open scoped PowerSeries BoundedContinuousFunction

noncomputable section

namespace RealRooted

/-- The orbit exists for all parameters; it is used to transfer facts to the limiting moments. -/
private lemma exists_quadraticDifferentialOrbit (ρ γ : ℝ) :
    ∃ P : ℕ → ℝ[X], IsQuadraticDifferentialOrbit P ρ γ :=
  ⟨fun n => (rhoGammaOperator ρ γ)^[n] 1, rfl, fun _ => Function.iterate_succ_apply' _ _ _⟩

/-- `m_k = (-1) ^ k μ_k`, recovered from the public polynomial-growth statements. -/
private lemma quadraticOrbitLimitMoment_eq (ρ : ℝ) (k : ℕ) :
    quadraticOrbitLimitMoment ρ k = (-1) ^ k * quadraticOrbitLimitNewtonSum ρ k := by
  obtain ⟨P, hP⟩ := exists_quadraticDifferentialOrbit ρ 0
  obtain ⟨Q, -, hQc, hQ⟩ := hP.exists_newtonSum_eq_eval k
  obtain ⟨R, -, hRc, hR⟩ := hP.exists_signedNewtonSum_eq_eval k
  have h : R = C ((-1) ^ k) * Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, ← hR n, ← hQ n]
  rw [← hRc, ← hQc, h, coeff_C_mul]

/-- The zeroth limiting moment is `m₀ = 1`. -/
theorem quadraticOrbitLimitMoment_zero (ρ : ℝ) : quadraticOrbitLimitMoment ρ 0 = 1 := by
  rw [quadraticOrbitLimitMoment_eq, quadraticOrbitLimitNewtonSum_zero, pow_zero, one_mul]

private lemma rescale_neg_one_derivative (f : ℝ⟦X⟧) :
    PowerSeries.rescale (-1 : ℝ) (d⁄dX f) = -d⁄dX (PowerSeries.rescale (-1 : ℝ) f) := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, map_neg, pow_succ]
  ring

private lemma rescale_C (a r : ℝ) : PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

/-- The coefficients `(i + 2) m_(i + 1)` of `(N + t N' - 1) / t`. -/
private lemma limitMoment_shift (ρ : ℝ) :
    PowerSeries.mk (quadraticOrbitLimitMoment ρ) +
        PowerSeries.X * d⁄dX (PowerSeries.mk (quadraticOrbitLimitMoment ρ)) - 1 =
      PowerSeries.X *
        PowerSeries.mk fun i => ((i : ℝ) + 2) * quadraticOrbitLimitMoment ρ (i + 1) := by
  ext n
  rcases n with _ | n
  · simp [quadraticOrbitLimitMoment_zero]
  · simp only [map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, PowerSeries.coeff_one]
    push_cast
    simp
    ring

/-- The series identity in the moment variables `N = ∑ m_k t ^ k`. -/
private lemma limitMoment_series_identity (ρ : ℝ) :
    PowerSeries.X * ((PowerSeries.mk fun i => ((i : ℝ) + 2) * quadraticOrbitLimitMoment ρ (i + 1)) *
        (1 - PowerSeries.X * (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
          PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2)) -
      ((PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
          PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2) +
        PowerSeries.X * d⁄dX (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
          PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2))) = 0 := by
  have h := congrArg (PowerSeries.rescale (-1 : ℝ)) (quadraticOrbitLimitNewtonSum_series_identity ρ)
  have hN : PowerSeries.rescale (-1 : ℝ) (PowerSeries.mk (quadraticOrbitLimitNewtonSum ρ)) =
      PowerSeries.mk (quadraticOrbitLimitMoment ρ) := by
    rw [PowerSeries.rescale_mk]
    congr 1
    funext k
    rw [quadraticOrbitLimitMoment_eq]
  have hB := limitMoment_shift ρ
  simp only [map_mul, map_add, map_sub, map_neg, map_one, rescale_neg_one_derivative,
    rescale_C, PowerSeries.rescale_neg_one_X, hN, sq, Derivation.leibniz, map_zero,
    PowerSeries.derivative_one, PowerSeries.derivative_X, PowerSeries.derivative_C,
    smul_eq_mul] at h ⊢
  linear_combination h - (1 - PowerSeries.X * (PowerSeries.C ρ *
    PowerSeries.mk (quadraticOrbitLimitMoment ρ) - PowerSeries.X *
      (PowerSeries.mk (quadraticOrbitLimitMoment ρ) *
        PowerSeries.mk (quadraticOrbitLimitMoment ρ)))) * hB

private lemma coeff_succ_of_X_mul_eq_zero (B K : ℝ⟦X⟧)
    (h : PowerSeries.X * (B * (1 - PowerSeries.X * K) - (K + PowerSeries.X * d⁄dX K)) = 0)
    (k : ℕ) :
    PowerSeries.coeff (k + 1) B =
      ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 K +
        ((k : ℝ) + 2) * PowerSeries.coeff (k + 1) K := by
  have h' := congrArg (PowerSeries.coeff (k + 2)) h
  have e : B * (1 - PowerSeries.X * K) - (K + PowerSeries.X * d⁄dX K) =
      B - PowerSeries.X * (B * K) - K - PowerSeries.X * d⁄dX K := by ring
  rw [PowerSeries.coeff_succ_X_mul, e, map_zero] at h'
  simp only [map_sub, PowerSeries.coeff_succ_X_mul] at h'
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h'
  linear_combination h'

/-- **Moment recursion.**  For `k ≥ 0`,
`(k + 3) m_(k + 2) = (k + 2) K_(k + 1) + ∑_(i + j = k) (i + 2) m_(i + 1) K_j`, where
`K_j = ρ m_j - ∑_(a + b = j - 1) m_a m_b` are the coefficients of `ρ N - t N²`. -/
private lemma limitMoment_recursion (ρ : ℝ) (k : ℕ) :
    ((k : ℝ) + 3) * quadraticOrbitLimitMoment ρ (k + 2) =
      ∑ p ∈ Finset.antidiagonal k, ((p.1 : ℝ) + 2) * quadraticOrbitLimitMoment ρ (p.1 + 1) *
          PowerSeries.coeff p.2 (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
            PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2) +
        ((k : ℝ) + 2) * PowerSeries.coeff (k + 1)
          (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
            PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2) := by
  have h := coeff_succ_of_X_mul_eq_zero _ _ (limitMoment_series_identity ρ) k
  simp only [PowerSeries.coeff_mk] at h
  push_cast at h
  rw [show (k : ℝ) + 1 + 2 = k + 3 by ring] at h
  exact h

private lemma coeff_kernel_le (ρ : ℝ) (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.C ρ * PowerSeries.mk (quadraticOrbitLimitMoment ρ) -
        PowerSeries.X * PowerSeries.mk (quadraticOrbitLimitMoment ρ) ^ 2) ≤
      ρ * quadraticOrbitLimitMoment ρ j := by
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_le_self_iff]
  rcases j with _ | j
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun p _ => by
      simpa only [PowerSeries.coeff_mk] using mul_nonneg (hm p.1) (hm p.2)

/-- With nonnegative limiting moments, `m_(k + 1) ≤ ρ ∑_(i + j = k) m_i m_j`. -/
private lemma limitMoment_succ_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (k : ℕ) :
    quadraticOrbitLimitMoment ρ (k + 1) ≤
      ρ * ∑ p ∈ Finset.antidiagonal k,
        quadraticOrbitLimitMoment ρ p.1 * quadraticOrbitLimitMoment ρ p.2 := by
  rcases k with _ | k
  · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, quadraticOrbitLimitMoment_zero,
      zero_add, quadraticOrbitLimitMoment_one]
    linarith
  have hrec := limitMoment_recursion ρ k
  have hK := coeff_kernel_le ρ hm (k + 1)
  have hm0 := quadraticOrbitLimitMoment_zero ρ
  set m := quadraticOrbitLimitMoment ρ
  have hS : 0 ≤ ∑ p ∈ Finset.antidiagonal (k + 1), m p.1 * m p.2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hm p.1) (hm p.2)
  have hsum : ∑ p ∈ Finset.antidiagonal k, ((p.1 : ℝ) + 2) * m (p.1 + 1) *
        PowerSeries.coeff p.2 (PowerSeries.C ρ * PowerSeries.mk m -
          PowerSeries.X * PowerSeries.mk m ^ 2) ≤
      ∑ p ∈ Finset.antidiagonal k, ((k : ℝ) + 2) * (ρ * (m (p.1 + 1) * m p.2)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hi : (p.1 : ℝ) ≤ k := by
      have := Finset.mem_antidiagonal.1 hp
      exact_mod_cast (show p.1 ≤ k by lia)
    have h1 := hm (p.1 + 1)
    have h2 := mul_nonneg hρ (hm p.2)
    calc ((p.1 : ℝ) + 2) * m (p.1 + 1) * PowerSeries.coeff p.2 (PowerSeries.C ρ *
          PowerSeries.mk m - PowerSeries.X * PowerSeries.mk m ^ 2)
        ≤ ((p.1 : ℝ) + 2) * m (p.1 + 1) * (ρ * m p.2) :=
          mul_le_mul_of_nonneg_left (coeff_kernel_le ρ hm p.2) (by positivity)
      _ ≤ ((k : ℝ) + 2) * m (p.1 + 1) * (ρ * m p.2) := by gcongr
      _ = ((k : ℝ) + 2) * (ρ * (m (p.1 + 1) * m p.2)) := by ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [Finset.Nat.sum_antidiagonal_succ] at hS ⊢
  rw [hm0, one_mul] at hS ⊢
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

/-! ### Moments of the empirical root measures and growth of the limiting moments -/

variable {P : ℕ → ℝ[X]} {ρ γ : ℝ}

/-- **Moments converge.**  In the region `2 ≤ ρ`, `0 ≤ γ`, the `k`-th moment of the empirical
root measure of row `n` converges to the limiting moment `m_k`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_moment_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (k : ℕ) :
    Tendsto (fun n : ℕ => ∫ y, y ^ k ∂(scaledNegRootMeasure (P n) n)) atTop
      (𝓝 (quadraticOrbitLimitMoment ρ k)) :=
  (hP.tendsto_signedNewtonSum_div k).congr fun n =>
    (integral_pow_scaledNegRootMeasure (hP.isPFPolynomial hρ hγ n).splits n k).symm

private lemma IsQuadraticDifferentialOrbit.ae_nonneg_rootMeasure
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (n : ℕ) :
    ∀ᵐ y ∂(scaledNegRootMeasure (P n) n), 0 ≤ y :=
  ae_iff.2 (measure_mono_null (fun _ hy => not_le.1 hy)
    (scaledNegRootMeasure_Iio_zero (hP.isPFPolynomial hρ hγ n).roots_nonpos n))

/-- For `2 ≤ ρ` all limiting moments are nonnegative. -/
theorem quadraticOrbitLimitMoment_nonneg (hρ : 2 ≤ ρ) (k : ℕ) :
    0 ≤ quadraticOrbitLimitMoment ρ k := by
  obtain ⟨P, hP⟩ := exists_quadraticDifferentialOrbit ρ 0
  refine ge_of_tendsto' (hP.tendsto_moment_rootMeasure hρ le_rfl k) fun n =>
    integral_nonneg_of_ae ?_
  filter_upwards [hP.ae_nonneg_rootMeasure hρ le_rfl n] with y hy using pow_nonneg hy k

/-- **Catalan bound.**  For `2 ≤ ρ`, `m_k ≤ ρ ^ k C_k`, where `C_k` is the `k`-th Catalan
number. -/
theorem quadraticOrbitLimitMoment_le_catalan (hρ : 2 ≤ ρ) (k : ℕ) :
    quadraticOrbitLimitMoment ρ k ≤ ρ ^ k * catalan k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [quadraticOrbitLimitMoment_zero]
    have hm := quadraticOrbitLimitMoment_nonneg hρ
    refine (limitMoment_succ_le (by linarith) hm k).trans ?_
    rw [catalan_succ', Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpk := Finset.mem_antidiagonal.1 hp
    have h1 := ih p.1 (by lia)
    have h2 := ih p.2 (by lia)
    calc ρ * (quadraticOrbitLimitMoment ρ p.1 * quadraticOrbitLimitMoment ρ p.2)
        ≤ ρ * ((ρ ^ p.1 * catalan p.1) * (ρ ^ p.2 * catalan p.2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hm _) (by positivity)) (by linarith)
      _ = ρ ^ (k + 1) * ((catalan p.1 * catalan p.2 : ℕ) : ℝ) := by
          rw [← hpk]
          push_cast
          ring

/-- **Moment growth.**  For `2 ≤ ρ`, `0 ≤ m_k ≤ (4 ρ) ^ k`. -/
theorem quadraticOrbitLimitMoment_le (hρ : 2 ≤ ρ) (k : ℕ) :
    quadraticOrbitLimitMoment ρ k ≤ (4 * ρ) ^ k := by
  have hC : (catalan k : ℝ) ≤ 4 ^ k := by
    have : catalan k ≤ 4 ^ k := by
      rw [catalan_eq_centralBinom_div]
      exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)
    exact_mod_cast this
  refine (quadraticOrbitLimitMoment_le_catalan hρ k).trans ?_
  rw [mul_pow, mul_comm (4 ^ k)]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

/-! ### Uniqueness by moments on a compact interval -/

private lemma integral_eq_setIntegral_of_compl {μ : Measure ℝ} {s : Set ℝ} (hμ : μ sᶜ = 0)
    (g : ℝ → ℝ) : ∫ x, g x ∂μ = ∫ x in s, g x ∂μ := by
  rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)]

private lemma integrable_of_compl_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : μ (Set.Icc a b)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  have h := hg.integrableOn_Icc (μ := μ) (a := a) (b := b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)] at h

/-- **Uniqueness by moments on a compact interval.**  Two finite measures on `ℝ` that live on
`[a, b]` and have the same moments are equal (Weierstrass approximation). -/
theorem eq_of_integral_pow_eq_of_compl_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0)
    (h : ∀ j : ℕ, ∫ y, y ^ j ∂μ = ∫ y, y ^ j ∂ν) : μ = ν := by
  have key : ∀ (p : ℝ[X]) (κ : Measure ℝ) [IsFiniteMeasure κ], κ (Set.Icc a b)ᶜ = 0 →
      ∫ y, p.eval y ∂κ = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ∫ y, y ^ i ∂κ := by
    intro p κ _ hκ
    simp_rw [eval_eq_sum_range]
    rw [integral_finsetSum _ fun i _ => integrable_of_compl_Icc hκ (by fun_prop)]
    simp_rw [integral_const_mul]
  have hpoly : ∀ p : ℝ[X], ∫ y, p.eval y ∂μ = ∫ y, p.eval y ∂ν := fun p => by
    rw [key p μ hμ, key p ν hν]
    simp_rw [h]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  refine eq_of_forall_dist_le fun ε hε => ?_
  set c := μ.real (Set.Icc a b) + ν.real (Set.Icc a b) + 1
  have hμr : 0 ≤ μ.real (Set.Icc a b) := measureReal_nonneg
  have hνr : 0 ≤ ν.real (Set.Icc a b) := measureReal_nonneg
  have hc : 0 < c := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b g g.continuous.continuousOn
    (ε / c) (div_pos hε hc)
  have hbound : ∀ (κ : Measure ℝ) [IsFiniteMeasure κ], κ (Set.Icc a b)ᶜ = 0 →
      |∫ y, g y ∂κ - ∫ y, p.eval y ∂κ| ≤ ε / c * κ.real (Set.Icc a b) := by
    intro κ _ hκ
    rw [← integral_sub (g.integrable κ) (integrable_of_compl_Icc hκ p.continuous),
      integral_eq_setIntegral_of_compl hκ, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp x hx).le
  have h1 := hbound μ hμ
  have h2 := hbound ν hν
  rw [abs_sub_comm] at h2
  rw [Real.dist_eq]
  calc |∫ y, g y ∂μ - ∫ y, g y ∂ν|
      ≤ |∫ y, g y ∂μ - ∫ y, p.eval y ∂μ| + |∫ y, p.eval y ∂ν - ∫ y, g y ∂ν| :=
        (abs_sub_le _ (∫ y, p.eval y ∂μ) _).trans_eq (by rw [hpoly p])
    _ ≤ ε / c * μ.real (Set.Icc a b) + ε / c * ν.real (Set.Icc a b) := add_le_add h1 h2
    _ ≤ ε := by
        rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ hc]
        nlinarith


/-! ### A moment limit theorem for probability measures on `[0, ∞)` -/

/-- A measure without mass on `(-∞, 0)` and on every `(R, ∞)` with `R > B` lives on `[0, B]`. -/
private lemma measure_compl_Icc_of_Ioi {μ : Measure ℝ} {B : ℝ} (h0 : μ (Set.Iio 0) = 0)
    (hB : ∀ R, B < R → μ (Set.Ioi R) = 0) : μ (Set.Icc 0 B)ᶜ = 0 := by
  have hsub : (Set.Icc 0 B)ᶜ ⊆ Set.Iio 0 ∪ ⋃ n : ℕ, Set.Ioi (B + 1 / ((n : ℝ) + 1)) := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact Or.inr (Set.mem_iUnion.2 ⟨n, show B + 1 / ((n : ℝ) + 1) < y by linarith⟩)
  refine measure_mono_null hsub (measure_union_null h0 (measure_iUnion_null fun n => ?_))
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  exact hB _ (by linarith)

/-- Markov bounds `μ (R, ∞) ≤ M_j / R ^ j ≤ f_j` with `f_j → 0` give `μ (R, ∞) = 0`. -/
private lemma measure_Ioi_of_le_tendsto {μ : Measure ℝ} {M f : ℕ → ℝ} {R : ℝ}
    (hle : ∀ j, μ (Set.Ioi R) ≤ ENNReal.ofReal (M j / R ^ j)) (hMf : ∀ j, M j / R ^ j ≤ f j)
    (hf : Tendsto f atTop (𝓝 0)) : μ (Set.Ioi R) = 0 := by
  have hlim : Tendsto (fun j => ENNReal.ofReal (f j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hf
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim fun j =>
    (hle j).trans (ENNReal.ofReal_le_ofReal (hMf j)))

section MomentLimit

variable {ν : ℕ → ProbabilityMeasure ℝ} {M : ℕ → ℝ} {B : ℝ} {μ : ProbabilityMeasure ℝ}

/-- A weak limit of measures without mass on `(-∞, 0)` has no mass there. -/
private lemma limit_Iio_of_moments (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hlim : Tendsto ν atTop (𝓝 μ)) : (μ : Measure ℝ) (Set.Iio 0) = 0 := by
  refine nonpos_iff_eq_zero.1 ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    isOpen_Iio).trans ?_)
  simp only [h0, liminf_const, le_refl]

/-- Markov's inequality for a weak limit: `μ (R, ∞) ≤ M_j / R ^ j`. -/
private lemma limit_Ioi_le_of_moments (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hint : ∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ))
    (hmom : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂(ν k : Measure ℝ)) atTop (𝓝 (M j)))
    (hlim : Tendsto ν atTop (𝓝 μ)) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (μ : Measure ℝ) (Set.Ioi R) ≤ ENNReal.ofReal (M j / R ^ j) :=
  calc (μ : Measure ℝ) (Set.Ioi R) ≤ liminf (fun k => (ν k : Measure ℝ) (Set.Ioi R)) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_Ioi
    _ ≤ liminf (fun k => ENNReal.ofReal ((∫ y, y ^ j ∂(ν k : Measure ℝ)) / R ^ j)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k =>
          measure_Ioi_le_integral_pow (h0 k) (hint k j) hR)
    _ = ENNReal.ofReal (M j / R ^ j) := (ENNReal.tendsto_ofReal ((hmom j).div_const _)).liminf_eq

/-- A weak limit lives on `[0, B]` when `M_j ≤ B ^ j`. -/
private lemma limit_compl_Icc_of_moments (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hint : ∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ))
    (hmom : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂(ν k : Measure ℝ)) atTop (𝓝 (M j)))
    (hB : 0 < B) (hM : ∀ j, M j ≤ B ^ j) (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Icc 0 B)ᶜ = 0 :=
  measure_compl_Icc_of_Ioi (limit_Iio_of_moments h0 hlim) fun R hR => by
    have hR0 := hB.trans hR
    refine measure_Ioi_of_le_tendsto (limit_Ioi_le_of_moments h0 hint hmom hlim hR0)
      (fun j => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR0).2 hR))
    rw [div_pow]
    exact div_le_div_of_nonneg_right (hM j) (by positivity)

/-- The clamped power `(max 0 (min y B)) ^ j`, a bounded continuous truncation of `y ^ j`. -/
private def clampPow (B : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => max 0 (min y B) ^ j,
      (continuous_const.max (continuous_id.min continuous_const)).pow j⟩
    (max 0 B ^ j) fun x y => by
      have hb : ∀ z : ℝ, 0 ≤ max 0 (min z B) ^ j ∧ max 0 (min z B) ^ j ≤ max 0 B ^ j := fun z =>
        ⟨pow_nonneg (le_max_left _ _) j,
          pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (min_le_right _ _)) j⟩
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [hb x, hb y]

private lemma clampPow_apply (B : ℝ) (j : ℕ) (y : ℝ) : clampPow B j y = max 0 (min y B) ^ j :=
  rfl

/-- On `[0, ∞)`, the clamped power is below `y ^ j`, with error at most `y ^ (j + l) / B ^ l`. -/
private lemma clampPow_bounds {B : ℝ} (hB : 0 < B) (j l : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    clampPow B j y ≤ y ^ j ∧ y ^ j - clampPow B j y ≤ y ^ (j + l) / B ^ l := by
  rw [clampPow_apply]
  rcases le_total y B with h | h
  · rw [min_eq_left h, max_eq_right hy, sub_self]
    exact ⟨le_rfl, by positivity⟩
  · rw [min_eq_right h, max_eq_right hB.le]
    have hBj : 0 ≤ B ^ j := pow_nonneg hB.le j
    have hyl : 1 ≤ y ^ l / B ^ l := by
      rw [le_div_iff₀ (pow_pos hB l), one_mul]
      exact pow_le_pow_left₀ hB.le h l
    refine ⟨pow_le_pow_left₀ hB.le h j, ?_⟩
    rw [pow_add, mul_div_assoc]
    nlinarith [pow_nonneg hy j]

/-- A weak limit has the moments `M_j` (uniform integrability from the higher moments). -/
private lemma integral_pow_limit_of_moments (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hint : ∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ))
    (hmom : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂(ν k : Measure ℝ)) atTop (𝓝 (M j)))
    (hB : 0 < B) (hM : ∀ j, M j ≤ B ^ j) (hlim : Tendsto ν atTop (𝓝 μ)) (j : ℕ) :
    ∫ y, y ^ j ∂(μ : Measure ℝ) = M j := by
  have hB2 : 0 < 2 * B := by linarith
  set f := clampPow (2 * B) j
  have hf : ∫ y, y ^ j ∂(μ : Measure ℝ) = ∫ y, f y ∂(μ : Measure ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 (limit_compl_Icc_of_moments h0 hint hmom hB hM hlim)] with y hy
    rw [clampPow_apply, min_eq_left (by linarith [hy.2]), max_eq_right hy.1]
  have T1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f
  -- For every `l`, `0 ≤ M_j - ∫ f dμ ≤ M_(j + l) / (2 B) ^ l`.
  have hbounds : ∀ l : ℕ, 0 ≤ M j - ∫ y, f y ∂(μ : Measure ℝ) ∧
      M j - ∫ y, f y ∂(μ : Measure ℝ) ≤ M (j + l) / (2 * B) ^ l := by
    intro l
    have hk : ∀ k, 0 ≤ ∫ y, y ^ j ∂(ν k : Measure ℝ) - ∫ y, f y ∂(ν k : Measure ℝ) ∧
        ∫ y, y ^ j ∂(ν k : Measure ℝ) - ∫ y, f y ∂(ν k : Measure ℝ) ≤
          (∫ y, y ^ (j + l) ∂(ν k : Measure ℝ)) / (2 * B) ^ l := by
      intro k
      rw [← integral_sub (hint k j) (f.integrable _), ← integral_div]
      have hae : ∀ᵐ y ∂(ν k : Measure ℝ), 0 ≤ y :=
        ae_iff.2 (measure_mono_null (fun _ hy => not_le.1 hy) (h0 k))
      refine ⟨integral_nonneg_of_ae ?_, integral_mono_ae ((hint k j).sub (f.integrable _))
        ((hint k (j + l)).div_const _) ?_⟩
      · filter_upwards [hae] with y hy
        exact sub_nonneg.2 (clampPow_bounds hB2 j l hy).1
      · filter_upwards [hae] with y hy
        exact (clampPow_bounds hB2 j l hy).2
    exact ⟨ge_of_tendsto' ((hmom j).sub T1) fun k => (hk k).1,
      le_of_tendsto_of_tendsto' ((hmom j).sub T1) ((hmom (j + l)).div_const _) fun k => (hk k).2⟩
  -- The upper bound is at most `B ^ j / 2 ^ l`, which tends to zero.
  have hlim0 : Tendsto (fun l : ℕ => B ^ j * (1 / 2) ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (B ^ j)
  have hle : M j - ∫ y, f y ∂(μ : Measure ℝ) ≤ 0 := by
    refine ge_of_tendsto' hlim0 fun l => (hbounds l).2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc M (j + l) ≤ B ^ j * B ^ l := by
          rw [← pow_add]
          exact hM (j + l)
      _ = B ^ j * (1 / 2) ^ l * (2 * B) ^ l := by
          rw [mul_assoc, ← mul_pow, ← mul_assoc (1 / 2 : ℝ), one_div_mul_cancel two_ne_zero,
            one_mul]
  linarith [(hbounds 0).1]

/-- Bounded first moments give a weakly convergent subsequence (tightness and Prokhorov). -/
private lemma exists_subseq_of_moments (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hint : ∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ)) {c : ℝ}
    (hmom : Tendsto (fun k => ∫ y, y ^ 1 ∂(ν k : Measure ℝ)) atTop (𝓝 c)) :
    ∃ μ : ProbabilityMeasure ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨C, hC⟩ := hmom.isBoundedUnder_le.bddAbove_range
  have htight := isTightMeasureSet_range_of_integral_le h0 (fun k => by simpa using hint k 1)
    fun k => by simpa using hC (Set.mem_range_self k)
  have hK : IsCompact (closure (Set.range ν)) := by
    refine isCompact_closure_of_isTightMeasureSet (htight.subset ?_)
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩
  obtain ⟨μ, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  exact ⟨μ, φ, hφ, hlim⟩

/-- **A moment limit theorem on `[0, ∞)`.**  Let `ν k` be probability measures on `ℝ` without
mass on `(-∞, 0)`, with integrable powers, whose moments converge: `∫ y ^ j dν_k → M_j` for every
`j`, where `M_j ≤ B ^ j` with `B > 0`.  Then `ν k` converges weakly to a probability measure `μ`
on `[0, B]` with moments `M_j`; such a `μ` is unique (`eq_of_integral_pow_eq_of_compl_Icc`). -/
theorem exists_tendsto_of_tendsto_integral_pow (hB : 0 < B)
    (h0 : ∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0)
    (hint : ∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ))
    (hmom : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂(ν k : Measure ℝ)) atTop (𝓝 (M j)))
    (hM : ∀ j, M j ≤ B ^ j) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 B)ᶜ = 0 ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = M j) ∧ Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_subseq_of_moments h0 hint (hmom 1)
  have hmomφ : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂((ν ∘ φ) k : Measure ℝ)) atTop (𝓝 (M j)) :=
    fun j => (hmom j).comp hφ.tendsto_atTop
  refine ⟨μ, limit_compl_Icc_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomφ hB hM hlim,
    integral_pow_limit_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomφ hB hM hlim,
    tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨μ', ψ, hψ, hlim'⟩ := exists_subseq_of_moments (ν := ν ∘ ns) (fun _ => h0 _)
    (fun _ j => hint _ j) ((hmom 1).comp hns)
  have hmomψ : ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂((ν ∘ ns ∘ ψ) k : Measure ℝ)) atTop
      (𝓝 (M j)) := fun j => (hmom j).comp (hns.comp hψ.tendsto_atTop)
  have heq : μ' = μ := by
    refine ProbabilityMeasure.toMeasure_injective (eq_of_integral_pow_eq_of_compl_Icc
      (limit_compl_Icc_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomψ hB hM hlim')
      (limit_compl_Icc_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomφ hB hM hlim)
      fun j => ?_)
    rw [integral_pow_limit_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomψ hB hM hlim',
      integral_pow_limit_of_moments (fun _ => h0 _) (fun _ j => hint _ j) hmomφ hB hM hlim]
  rw [← heq]
  exact ⟨ψ, hlim'⟩

end MomentLimit

/-! ### Weak limits of the empirical root measures -/

/-- The empirical root measures along ranks `m k → ∞` satisfy the hypotheses of
`exists_tendsto_of_tendsto_integral_pow` with `M_j = m_j`. -/
private lemma IsQuadraticDifferentialOrbit.moment_hyps (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    (∀ k, (ν k : Measure ℝ) (Set.Iio 0) = 0) ∧
      (∀ k j, Integrable (fun y : ℝ => y ^ j) (ν k : Measure ℝ)) ∧
      ∀ j, Tendsto (fun k => ∫ y, y ^ j ∂(ν k : Measure ℝ)) atTop
        (𝓝 (quadraticOrbitLimitMoment ρ j)) := by
  simp only [hν]
  exact ⟨fun k => scaledNegRootMeasure_Iio_zero (hP.isPFPolynomial hρ hγ _).roots_nonpos _,
    fun _ _ => integrable_scaledNegRootMeasure _ _ _,
    fun j => (hP.tendsto_moment_rootMeasure hρ hγ j).comp hm⟩

/-- Every weak limit `μ` of empirical root measures along ranks tending to infinity satisfies
the Markov-type bound `μ (R, ∞) ≤ m_j / R ^ j` for every `j`. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioi_le (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    (μ : Measure ℝ) (Set.Ioi R) ≤ ENNReal.ofReal (quadraticOrbitLimitMoment ρ j / R ^ j) :=
  let ⟨h0, hint, hmom⟩ := hP.moment_hyps hρ hγ ν hm hν
  limit_Ioi_le_of_moments h0 hint hmom hlim hR j

/-- Every weak limit of empirical root measures gives no mass to `(R, ∞)` for `R > 4 ρ`. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioi_eq_zero (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {R : ℝ} (hR : 4 * ρ < R) :
    (μ : Measure ℝ) (Set.Ioi R) = 0 := by
  have hR0 : 0 < R := by linarith
  refine measure_Ioi_of_le_tendsto (hP.limit_Ioi_le hρ hγ ν hm hν hlim hR0) (fun j => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR0).2 hR))
  rw [div_pow]
  exact div_le_div_of_nonneg_right (quadraticOrbitLimitMoment_le hρ j) (by positivity)

/-- **Compact support of the limit.**  Every weak limit of empirical root measures along ranks
tending to infinity lives on `[0, 4 ρ]`. -/
theorem IsQuadraticDifferentialOrbit.limit_compl_Icc (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Icc 0 (4 * ρ))ᶜ = 0 :=
  let ⟨h0, hint, hmom⟩ := hP.moment_hyps hρ hγ ν hm hν
  limit_compl_Icc_of_moments h0 hint hmom (by linarith) (quadraticOrbitLimitMoment_le hρ) hlim

/-- **Moments of the limit.**  Every weak limit `μ` of empirical root measures along ranks
tending to infinity has the limiting moments: `∫ y ^ j dμ = m_j` for every `j`. -/
theorem IsQuadraticDifferentialOrbit.integral_pow_limit (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) (j : ℕ) :
    ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j :=
  let ⟨h0, hint, hmom⟩ := hP.moment_hyps hρ hγ ν hm hν
  integral_pow_limit_of_moments h0 hint hmom (by linarith) (quadraticOrbitLimitMoment_le hρ)
    hlim j

/-- **Weak convergence of the empirical root measures (issue #2114).**  Let `2 ≤ ρ`, `0 ≤ γ`,
and let `ν k` be the empirical root distributions of rows `m k` with `m k → ∞` (for example
`m k = k + 1`, the full sequence).  Then `ν k` converges weakly to a probability measure `μ` on
`[0, 4 ρ]` whose moments are the limiting moments `m_j`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Icc 0 (4 * ρ))ᶜ = 0 ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j) ∧
      Tendsto ν atTop (𝓝 μ) :=
  let ⟨h0, hint, hmom⟩ := hP.moment_hyps hρ hγ ν hm hν
  exists_tendsto_of_tendsto_integral_pow (by linarith) h0 hint hmom
    (quadraticOrbitLimitMoment_le hρ)

/-- **The limit does not depend on `γ`.**  Weak limits of empirical root measures of two orbits
with the same `ρ ≥ 2` (and possibly different `γ, γ' ≥ 0`) coincide. -/
theorem IsQuadraticDifferentialOrbit.limit_eq {P' : ℕ → ℝ[X]} {γ' : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hP' : IsQuadraticDifferentialOrbit P' ρ γ')
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (hγ' : 0 ≤ γ') {ν ν' : ℕ → ProbabilityMeasure ℝ} {m m' : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (hm' : Tendsto m' atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    (hν' : ∀ k, (ν' k : Measure ℝ) = scaledNegRootMeasure (P' (m' k)) (m' k))
    {μ μ' : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ))
    (hlim' : Tendsto ν' atTop (𝓝 μ')) : μ = μ' :=
  ProbabilityMeasure.toMeasure_injective (eq_of_integral_pow_eq_of_compl_Icc
    (hP.limit_compl_Icc hρ hγ ν hm hν hlim) (hP'.limit_compl_Icc hρ hγ' ν' hm' hν' hlim')
    fun j => by
      rw [hP.integral_pow_limit hρ hγ ν hm hν hlim, hP'.integral_pow_limit hρ hγ' ν' hm' hν' hlim'])

end RealRooted
