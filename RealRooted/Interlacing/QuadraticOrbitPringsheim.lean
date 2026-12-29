module

public import RealRooted.Interlacing.QuadraticOrbitLimitMoments
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Monotone

/-!
# The Pringsheim obstruction for quadratic differential orbits

RealRooted issue #2110 studies the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` of `rhoGammaOperator`.  The limiting root moments
`m_k = lim S_k(n) / n ^ (k + 1)` (`quadraticOrbitLimitMoment`, §B of the issue) do not depend on
`γ`, and a negative `m_k` forces nonreal zeros in all large rows
(`IsQuadraticDifferentialOrbit.nonreal_root_of_limitMoment_neg`).  This file completes §C and §D:

* `pringsheim_inverse_obstruction` (§C): a power series `U` with nonnegative coefficients,
  `coeff 1 U = 1` and a positive radius cannot satisfy `φ (U t) = t` on its disc of convergence
  if `φ` is analytic with nonzero derivative on `(0, ∞)` and `φ x ≥ 2 x` for large `x`;
* `quadraticOrbitIntegral`, `quadraticOrbitInverse`: `H(x) = ∫₀ˣ dv / q(v)` in closed form and
  `φ = q H`, `q(v) = 1 - ρ v + v²`; `hasDerivAt_quadraticOrbitIntegral` gives `H' = 1 / q`;
* `deriv_quadraticOrbitInverse_pos` (§D): `φ' > 0` on `[0, ∞)` for
  `0 ≤ ρ < ρ_* = 2 sin (π / 4 + 1 / 2)` (`quadraticOrbitRhoStar`);
* `exists_quadraticOrbitLimitMoment_neg`: some `m_k < 0` for `0 ≤ ρ < ρ_*`;
* `IsQuadraticDifferentialOrbit.nonreal_root_of_lt_rhoStar`: for `0 ≤ ρ < ρ_*` and `γ ≥ 0`,
  every sufficiently large row has a nonreal zero.  Since `√(8 / 5) < ρ_*`, this range contains
  the elementary range `5 ρ² < 8` of
  `IsQuadraticDifferentialOrbit.exists_forall_exists_nonreal_root` (the comparison is not
  restated in Lean).

The proof follows the issue, with three changes of route.
1. The inverse series `u(t) = t + ∑ m_k t ^ (k + 1)` satisfies `u' (q(u) + t q'(u)) = q(u)`; we
   derive this from `quadraticOrbitLimitNewtonSum_series_identity` by `t ↦ -t`.  Instead of
   inverting `φ` as a formal series, we evaluate the differential equation on the disc of
   convergence and integrate it: `t / q(u t) = H(u t)`, that is `φ (u t) = t`.
2. Under the contradiction hypothesis `m_k ≥ 0`, the radius is positive by the Catalan majorant
   `m_k ≤ (2 ρ + 1) ^ k C_k`, read off from the same identity.  This replaces the analytic
   inverse function theorem at `0`.
3. Pringsheim's theorem is used in a real form, proved here: if a series with nonnegative
   coefficients agrees left of `r` with a function analytic at `r`, it converges beyond `r`.
   At the finite radius `r`, the local inverse of `φ` at `lim_{t → r⁻} u t` (analytic since
   `φ' ≠ 0`) continues `u`.  An infinite radius contradicts `u t ≥ t` and `φ x ≥ 2 x`.

The strip `ρ_* ≤ ρ < 2` remains open, as in the issue.
-/

public section

open PowerSeries Filter Topology Set
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### Real power series on an open disc -/

/-- The power series `f` converges absolutely on the open disc of radius `s`. -/
private def OnDisc (s : ℝ) (f : ℝ⟦X⟧) : Prop :=
  ∀ r, 0 ≤ r → r < s → Summable fun n => |coeff n f| * r ^ n

/-- The sum `∑ aₙ tⁿ` of a real power series. -/
private def ev (f : ℝ⟦X⟧) (t : ℝ) : ℝ := ∑' n, coeff n f * t ^ n

private lemma OnDisc.summable_norm {s : ℝ} {f : ℝ⟦X⟧} (hf : OnDisc s f) {t : ℝ}
    (ht : |t| < s) : Summable fun n => ‖coeff n f * t ^ n‖ :=
  (hf |t| (abs_nonneg t) ht).congr fun n => by rw [Real.norm_eq_abs, abs_mul, abs_pow]

private lemma OnDisc.add {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) :
    OnDisc s (f + g) := fun r hr hrs =>
  ((hf r hr hrs).add (hg r hr hrs)).of_nonneg_of_le (fun n => by positivity) fun n => by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr n)

private lemma OnDisc.neg {s : ℝ} {f : ℝ⟦X⟧} (hf : OnDisc s f) : OnDisc s (-f) :=
  fun r hr hrs => (hf r hr hrs).congr fun n => by rw [map_neg, abs_neg]

private lemma OnDisc.sub {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) :
    OnDisc s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private lemma OnDisc.mul {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) :
    OnDisc s (f * g) := fun r hr hrs => by
  have hn : ∀ {h : ℝ⟦X⟧}, OnDisc s h →
      Summable fun n => ‖|coeff n h| * r ^ n‖ := fun {h} hh =>
    (hh r hr hrs).congr fun n => by rw [Real.norm_of_nonneg (by positivity)]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (hn hf) (hn hg)).of_nonneg_of_le
    (fun n => by positivity) fun n => ?_
  rw [coeff_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr n)).trans
    (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add, abs_mul]
  ring

private lemma onDisc_C (s a : ℝ) : OnDisc s (C a) := fun _ _ _ =>
  summable_of_ne_finset_zero (s := {0}) fun n hn => by
    rw [Finset.mem_singleton] at hn
    simp [coeff_C, hn]

private lemma onDisc_X (s : ℝ) : OnDisc s X := fun _ _ _ =>
  summable_of_ne_finset_zero (s := {1}) fun n hn => by
    rw [Finset.mem_singleton] at hn
    simp [coeff_X, hn]

private lemma OnDisc.derivative {s : ℝ} {f : ℝ⟦X⟧} (hf : OnDisc s f) :
    OnDisc s (d⁄dX f) := fun r hr hrs => by
  obtain ⟨r', hr', hr's⟩ := exists_between hrs
  have hr'0 : 0 < r' := hr.trans_lt hr'
  have hq : r / r' < 1 := (div_lt_one hr'0).2 hr'
  have hsum := hf r' hr'0.le hr's
  set C0 := ∑' n, |coeff n f| * r' ^ n
  have hgeo : Summable fun n : ℕ => ((n : ℝ) + 1) * (r / r') ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r / r')
      (by rwa [Real.norm_of_nonneg (by positivity)])
    have h0 := summable_geometric_of_lt_one (by positivity) hq
    simpa [add_mul] using h1.add h0
  refine (hgeo.mul_left (C0 / r')).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hb := hsum.le_tsum (n + 1) fun j _ => by positivity
  rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  calc |coeff (n + 1) f| * (n + 1) * r ^ n
      = (|coeff (n + 1) f| * r' ^ (n + 1)) * ((n + 1) * r ^ n / r' ^ (n + 1)) := by
        field_simp
    _ ≤ C0 * ((n + 1) * r ^ n / r' ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ = C0 / r' * ((n + 1) * (r / r') ^ n) := by
        rw [div_pow, pow_succ]
        field_simp

private lemma ev_add {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) {t : ℝ}
    (ht : |t| < s) : ev (f + g) t = ev f t + ev g t := by
  simp only [ev, map_add, add_mul]
  exact (hf.summable_norm ht).of_norm.tsum_add (hg.summable_norm ht).of_norm

private lemma ev_neg (f : ℝ⟦X⟧) (t : ℝ) : ev (-f) t = -ev f t := by
  simp [ev, tsum_neg]

private lemma ev_sub {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) {t : ℝ}
    (ht : |t| < s) : ev (f - g) t = ev f t - ev g t := by
  rw [sub_eq_add_neg, ev_add hf hg.neg ht, ev_neg, sub_eq_add_neg]

private lemma ev_mul {s : ℝ} {f g : ℝ⟦X⟧} (hf : OnDisc s f) (hg : OnDisc s g) {t : ℝ}
    (ht : |t| < s) : ev (f * g) t = ev f t * ev g t := by
  rw [ev, ev, ev, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf.summable_norm ht)
    (hg.summable_norm ht)]
  refine tsum_congr fun n => ?_
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  rw [← hkl, pow_add]
  ring

private lemma ev_C (a t : ℝ) : ev (C a) t = a := by
  rw [ev, tsum_eq_single 0 fun n hn => by simp [coeff_C, hn]]
  simp

private lemma ev_X (t : ℝ) : ev X t = t := by
  rw [ev, tsum_eq_single 1 fun n hn => by simp [coeff_X, hn]]
  simp

private lemma ev_zero_right (f : ℝ⟦X⟧) : ev f 0 = coeff 0 f := by
  rw [ev, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

/-- Termwise differentiation of a real power series inside its disc of convergence. -/
private lemma OnDisc.hasDerivAt_ev {s : ℝ} {f : ℝ⟦X⟧} (hf : OnDisc s f) {t : ℝ}
    (ht : |t| < s) : HasDerivAt (ev f) (ev (d⁄dX f) t) t := by
  obtain ⟨r, htr, hrs⟩ := exists_between ht
  have hu : Summable fun n : ℕ => |coeff n f| * n * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    refine (hf.derivative r ((abs_nonneg t).trans htr.le) hrs).congr fun n => ?_
    rw [coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
      Nat.add_sub_cancel]
    push_cast
    ring
  have hval : HasSum (fun n => coeff n f * (n * t ^ (n - 1))) (ev (d⁄dX f) t) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, mul_zero,
      sub_zero]
    convert (hf.derivative.summable_norm ht).of_norm.hasSum using 1
    · funext n
      rw [coeff_derivative, Nat.add_sub_cancel]
      push_cast
      ring
    · rfl
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n y => coeff n f * y ^ n)
    (g' := fun n y => coeff n f * (n * y ^ (n - 1))) hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected (fun n y _ => (hasDerivAt_pow n y).const_mul _)
    (fun n y hy => ?_) (y₀ := t) (by simpa using htr) (hf.summable_norm ht).of_norm
    (by simpa using htr)
  · rw [← hval.tsum_eq]
    exact key
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) hy.le _) (Nat.cast_nonneg n)) (abs_nonneg _)

/-! ### Pringsheim's theorem -/

private lemma choose_mul_le_add_pow {t0 h : ℝ} (ht0 : 0 ≤ t0) (hh : 0 ≤ h) (n k : ℕ) :
    n.choose k * t0 ^ (n - k) * h ^ k ≤ (t0 + h) ^ n := by
  rcases le_or_gt k n with hkn | hkn
  · rw [add_comm, add_pow]
    refine le_trans (le_of_eq (by ring)) (Finset.single_le_sum
      (f := fun i => h ^ i * t0 ^ (n - i) * n.choose i) (fun i _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hkn)))
  · rw [Nat.choose_eq_zero_of_lt hkn, Nat.cast_zero, zero_mul, zero_mul]
    positivity

/-- The binomial expansion of one term `b n (t₀ + h) ^ n`. -/
private lemma hasSum_binomial (b : ℕ → ℝ) (t0 h : ℝ) (n : ℕ) :
    HasSum (fun k => b n * (n.choose k * t0 ^ (n - k)) * h ^ k) (b n * (t0 + h) ^ n) := by
  have key : ∑ k ∈ Finset.range (n + 1), b n * (n.choose k * t0 ^ (n - k)) * h ^ k =
      b n * (t0 + h) ^ n := by
    rw [add_comm t0, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← key]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by lia : n < k)]
  simp

private lemma summable_fiber {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {t0 h : ℝ} (ht0 : 0 ≤ t0)
    (hh : 0 < h) (hs : Summable fun n => b n * (t0 + h) ^ n) (k : ℕ) :
    Summable fun n => b n * (n.choose k * t0 ^ (n - k)) := by
  refine (summable_mul_right_iff (pow_ne_zero k hh.ne')).1 (hs.of_nonneg_of_le
    (fun n => by have := hb n; positivity) fun n => ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (choose_mul_le_add_pow ht0 hh.le n k) (hb n)

/-- Re-expansion of a power series with nonnegative coefficients at an interior point `t₀`. -/
private lemma hasSum_taylor {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {t0 h : ℝ} (ht0 : 0 ≤ t0)
    (hs : Summable fun n => b n * (t0 + |h|) ^ n) :
    HasSum (fun k => (∑' n, b n * (n.choose k * t0 ^ (n - k))) * h ^ k)
      (∑' n, b n * (t0 + h) ^ n) := by
  set F : ℕ × ℕ → ℝ := fun p => b p.1 * (p.1.choose p.2 * t0 ^ (p.1 - p.2)) * h ^ p.2
  have habs : Summable fun p => ‖F p‖ := by
    have hF : (fun p => ‖F p‖) =
        fun p : ℕ × ℕ => b p.1 * (p.1.choose p.2 * t0 ^ (p.1 - p.2)) * |h| ^ p.2 := by
      funext p
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hb _),
        abs_of_nonneg ht0, Nat.abs_cast]
    rw [hF]
    refine (summable_prod_of_nonneg fun p => ?_).2
      ⟨fun n => (hasSum_binomial b t0 |h| n).summable, ?_⟩
    · have := hb p.1
      positivity
    · simpa only [(hasSum_binomial b t0 |h| _).tsum_eq] using hs
  have htot := habs.of_norm.hasSum
  have h1 := htot.prod_fiberwise fun n => hasSum_binomial b t0 h n
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot
  have h2 := hswap.prod_fiberwise fun k => (hswap.summable.prod_factor k).hasSum
  rw [h1.tsum_eq]
  convert h2 using 2 with k
  simp only [F, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [tsum_mul_right]

private lemma summable_of_taylor {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {t0 h : ℝ} (ht0 : 0 ≤ t0)
    (hh : 0 ≤ h) (hfib : ∀ k, Summable fun n => b n * (n.choose k * t0 ^ (n - k)))
    (hs : Summable fun k => (∑' n, b n * (n.choose k * t0 ^ (n - k))) * h ^ k) :
    Summable fun n => b n * (t0 + h) ^ n := by
  set G : ℕ × ℕ → ℝ := fun p => b p.2 * (p.2.choose p.1 * t0 ^ (p.2 - p.1)) * h ^ p.1
  have hG : Summable G := by
    refine (summable_prod_of_nonneg fun p => ?_).2
      ⟨fun k => ((hfib k).mul_right (h ^ k)).congr fun n => rfl, ?_⟩
    · have := hb p.2
      simp only [G, Pi.zero_apply]
      positivity
    · simpa only [G, tsum_mul_right] using hs
  exact hG.prod_symm.prod.congr fun n => (hasSum_binomial b t0 h n).tsum_eq

/-- **Pringsheim's theorem, real form.**  If a power series with nonnegative coefficients agrees
on a left neighbourhood `(r - ε, r)` of `r > 0` with a function analytic at `r`, then it
converges at some point beyond `r`. -/
private lemma pringsheim {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) {g : ℝ → ℝ} {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) (hg : AnalyticAt ℝ g r)
    (hsum : ∀ t ∈ Ioo (r - ε) r, HasSum (fun n => b n * t ^ n) (g t)) :
    ∃ s, r < s ∧ Summable fun n => b n * s ^ n := by
  obtain ⟨p, ρ0, hp⟩ := hg
  obtain ⟨r0, hr0, hr0ρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
  set δ := min (min ε r) ((r0 : ℝ) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hε hr) (by positivity)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hδr0 : δ ≤ r0 / 2 := min_le_right _ _
  set t0 := r - δ / 2 with ht0def
  have ht0 : 0 ≤ t0 := by linarith
  set d : ℕ → ℝ := fun k => ∑' n, b n * (n.choose k * t0 ^ (n - k)) with hd_def
  have hS : ∀ t, r - δ < t → t < r → HasSum (fun n => b n * t ^ n) (g t) :=
    fun t h1 h2 => hsum t ⟨by linarith, h2⟩
  have hloc : ∀ h : ℝ, |h| ≤ δ / 4 → HasSum (fun k => d k * h ^ k) (g (t0 + h)) := by
    intro h hh
    have h1 := abs_nonneg h
    have h2 := neg_abs_le h
    have h3 := le_abs_self h
    rw [← (hS (t0 + h) (by linarith) (by linarith)).tsum_eq]
    exact hasSum_taylor hb ht0 (hS (t0 + |h|) (by linarith) (by linarith)).summable
  set ν : NNReal := ⟨δ / 4, by positivity⟩
  have hdser : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℝ d) t0 ν := by
    refine ⟨FormalMultilinearSeries.le_radius_of_summable_norm _ ?_,
      ENNReal.coe_pos.2 (NNReal.coe_pos.1 (show (0 : ℝ) < δ / 4 by positivity)),
      fun {y} hy => ?_⟩
    · simp only [FormalMultilinearSeries.ofScalars_norm]
      refine (hloc (δ / 4) (by rw [abs_of_pos (by positivity)])).summable.congr fun k => ?_
      rw [Real.norm_of_nonneg (tsum_nonneg fun n => by have := hb n; positivity)]
      rfl
    · rw [Metric.eball_coe, mem_ball_zero_iff, Real.norm_eq_abs] at hy
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      exact hloc y hy.le
  have hy : (‖-(δ / 2)‖₊ : ENNReal) < ρ0 := by
    have : ‖-(δ / 2)‖₊ ≤ r0 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    exact (ENNReal.coe_le_coe.2 this).trans_lt hr0ρ
  have hq := hp.changeOrigin hy
  rw [show r + -(δ / 2) = t0 by ring] at hq
  have heq := hq.hasFPowerSeriesAt.eq_formalMultilinearSeries hdser.hasFPowerSeriesAt
  have hδmem : δ ∈ Metric.eball (0 : ℝ) (ρ0 - ‖-(δ / 2)‖₊) := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_tsub_iff_right.2 ?_
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_add]
    refine (ENNReal.coe_le_coe.2 ?_).trans_lt hr0ρ
    rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, coe_nnNorm, norm_neg,
      Real.norm_of_nonneg hδ0.le, Real.norm_of_nonneg (by positivity)]
    linarith
  have hsumδ := hq.hasSum hδmem
  rw [heq] at hsumδ
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hsumδ
  refine ⟨t0 + δ, by linarith, summable_of_taylor hb ht0 hδ0.le
    (summable_fiber hb ht0 (h := δ / 4) (by positivity)
      (hS _ (by linarith) (by linarith)).summable) hsumδ.summable⟩

/-! ### The analytic obstruction -/

/-- **The Pringsheim obstruction of RealRooted issue #2110, §C.**  Let `U` be a real power series
with nonnegative coefficients, `coeff 1 U = 1`, and a positive radius of convergence.  Suppose that
`φ (U t) = t` whenever `U` converges at some point beyond `t ≥ 0`.  Then `φ` cannot be analytic
with nonzero derivative at every positive point while growing at least like `2 x`.  In the issue,
`U` is the inverse series `u(t) = t + ∑ m_k t ^ (k + 1)` and `φ (u) = q(u) ∫₀ᵘ 1 / q`. -/
theorem pringsheim_inverse_obstruction {U : ℝ⟦X⟧} {φ : ℝ → ℝ} (hU : ∀ n, 0 ≤ coeff n U)
    (hU1 : coeff 1 U = 1) (hpos : ∃ s, 0 < s ∧ Summable fun n => coeff n U * s ^ n)
    (hφ : ∀ x, 0 < x → AnalyticAt ℝ φ x ∧ deriv φ x ≠ 0)
    (hgrowth : ∃ M, ∀ x, M ≤ x → 2 * x ≤ φ x)
    (hinv : ∀ t s, 0 ≤ t → t < s → (Summable fun n => coeff n U * s ^ n) →
      φ (∑' n, coeff n U * t ^ n) = t) : False := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ t, u t = ∑' n, coeff n U * t ^ n := ⟨_, fun _ => rfl⟩
  simp only [← hu] at hinv
  set S := {s : ℝ | 0 ≤ s ∧ Summable fun n => coeff n U * s ^ n} with hSdef
  have hdown : ∀ {s s' : ℝ}, 0 ≤ s' → s' ≤ s → s ∈ S → s' ∈ S := fun h0 hle hs =>
    ⟨h0, hs.2.of_nonneg_of_le (fun n => mul_nonneg (hU n) (pow_nonneg h0 n))
      fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle n) (hU n)⟩
  have hge : ∀ {t : ℝ}, t ∈ S → t ≤ u t := fun {t} ht => by
    have := ht.2.le_tsum 1 fun j _ => mul_nonneg (hU j) (pow_nonneg ht.1 j)
    rw [hu]
    simpa [hU1] using this
  obtain ⟨M, hM⟩ := hgrowth
  obtain ⟨s0, hs0, hs0S⟩ := hpos
  by_cases hbdd : BddAbove S
  swap
  · obtain ⟨s, hsS, hs⟩ := not_bddAbove_iff.1 hbdd (max M 1)
    have h1M : 1 ≤ max M 1 := le_max_right _ _
    have htS : max M 1 ∈ S := hdown (by linarith) hs.le hsS
    have h1 := hinv _ _ (by linarith) hs hsS.2
    have h2 := hM (u (max M 1)) ((le_max_left _ _).trans (hge htS))
    linarith [hge htS]
  set r := sSup S with hrdef
  have hSne : S.Nonempty := ⟨s0, hs0.le, hs0S⟩
  have hr : 0 < r := hs0.trans_le (le_csSup hbdd ⟨hs0.le, hs0S⟩)
  have hId : ∀ {t : ℝ}, 0 ≤ t → t < r → φ (u t) = t ∧ t ∈ S := fun {t} h0 htr => by
    obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hSne htr
    exact ⟨hinv t s h0 hts hsS.2, hdown h0 hts.le hsS⟩
  have hmono : MonotoneOn u (Ioo 0 r) := fun t ht t' ht' htt' => by
    rw [hu, hu]
    exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht.1.le htt' n) (hU n)) (hId ht.1.le ht.2).2.2 (hId ht'.1.le ht'.2).2.2
  have hbound : ∀ t ∈ Ioo 0 r, u t ≤ max M r := fun t ht => by
    by_contra hcon
    push Not at hcon
    have h1 := (hId ht.1.le ht.2).1
    have h2 := hM (u t) ((le_max_left _ _).trans hcon.le)
    have h3 := le_max_right M r
    linarith [ht.2]
  have hbdd' : BddAbove (u '' Ioo 0 r) := ⟨max M r, by
    rintro _ ⟨t, ht, rfl⟩
    exact hbound t ht⟩
  have hlim := hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hr) hbdd'
  set L := sSup (u '' Ioo 0 r) with hLdef
  have hLpos : 0 < L := by
    have hmem : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
    have h1 : u (r / 2) ≤ L := le_csSup hbdd' ⟨r / 2, hmem, rfl⟩
    have h2 := hge (hId hmem.1.le hmem.2).2
    linarith
  obtain ⟨hφa, hφd⟩ := hφ L hLpos
  have hev : ∀ᶠ t in 𝓝[<] r, t ∈ Ioo 0 r := Ioo_mem_nhdsLT hr
  have hφL : φ L = r := by
    have h1 : Tendsto (fun t => φ (u t)) (𝓝[<] r) (𝓝 (φ L)) :=
      hφa.continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun t => φ (u t)) (𝓝[<] r) (𝓝 r) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [hev] with t ht using (hId ht.1.le ht.2).1.symm
    exact tendsto_nhds_unique h1 h2
  set g := HasStrictDerivAt.localInverse φ (deriv φ L) L hφa.hasStrictDerivAt hφd
  have hga : AnalyticAt ℝ g r := hφL ▸ hφa.analyticAt_localInverse hφd
  have hgu : ∀ᶠ t in 𝓝[<] r, g t = u t := by
    filter_upwards [hlim.eventually (hφa.hasStrictDerivAt.eventually_left_inverse hφd), hev]
      with t h1 ht
    rwa [(hId ht.1.le ht.2).1] at h1
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hgu
  have hl' : max l 0 < r := max_lt hl hr
  obtain ⟨s, hrs, hsum⟩ := pringsheim hU hr (sub_pos.2 hl') hga fun t ht => by
    have h1 : max l 0 < t := by linarith [ht.1]
    have ht0 : 0 < t := (le_max_right _ _).trans_lt h1
    have hgt : g t = u t := hlsub ⟨(le_max_left _ _).trans_lt h1, ht.2⟩
    have := (hId ht0.le ht.2).2.2.hasSum
    rwa [← hu, ← hgt] at this
  exact absurd (le_csSup hbdd ⟨by linarith, hsum⟩) (not_le.2 hrs)


/-! ### The inverse series of the limiting moments -/

private lemma rescale_X_mul_derivative (a : ℝ) (f : ℝ⟦X⟧) :
    rescale a (X * d⁄dX f) = X * d⁄dX (rescale a f) := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_rescale, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_rescale, pow_succ]
    ring

private lemma rescale_C' (a r : ℝ) : rescale a (C r) = C r := by
  ext n
  rcases n with _ | n <;> simp [coeff_rescale, coeff_C]

private lemma coeff_X_mul_derivative (f : ℝ⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- `m_k = (-1) ^ k μ_k`, read off from the polynomial growth along the orbit of `1`. -/
private lemma quadraticOrbitLimitMoment_eq (ρ : ℝ) (k : ℕ) :
    quadraticOrbitLimitMoment ρ k = (-1) ^ k * quadraticOrbitLimitNewtonSum ρ k := by
  have hP : IsQuadraticDifferentialOrbit (fun n => (rhoGammaOperator ρ 0)^[n] 1) ρ 0 :=
    ⟨rfl, fun n => Function.iterate_succ_apply' _ _ _⟩
  obtain ⟨Q₁, -, hc₁, hf₁⟩ := hP.exists_newtonSum_eq_eval k
  obtain ⟨Q₂, -, hc₂, hf₂⟩ := hP.exists_signedNewtonSum_eq_eval k
  have hQ : Q₂ = Polynomial.C ((-1) ^ k) * Q₁ := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → ℝ)) Nat.cast_injective
        fun n => ?_)
    rw [mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, ← hf₁, ← hf₂]
  rw [← hc₁, ← hc₂, hQ, Polynomial.coeff_C_mul]

/-- The generating series `A = ∑ m_k t ^ k` of the limiting moments. -/
private def momentSeries (ρ : ℝ) : ℝ⟦X⟧ := mk (quadraticOrbitLimitMoment ρ)

/-- The triangular identity for `A(t) = M(-t)`: `(A + t A' - 1) G = -t G'`, where
`G = 1 - ρ t A + t² A²`. -/
private lemma momentSeries_identity (ρ : ℝ) :
    (momentSeries ρ + X * d⁄dX (momentSeries ρ) - 1) *
        (1 - C ρ * X * momentSeries ρ + X ^ 2 * momentSeries ρ ^ 2) =
      -(X * d⁄dX (1 - C ρ * X * momentSeries ρ + X ^ 2 * momentSeries ρ ^ 2)) := by
  have hM : rescale (-1 : ℝ) (mk (quadraticOrbitLimitNewtonSum ρ)) = momentSeries ρ := by
    ext n
    simp [coeff_rescale, momentSeries, quadraticOrbitLimitMoment_eq]
  have hG : rescale (-1 : ℝ) (1 + C ρ * X * mk (quadraticOrbitLimitNewtonSum ρ) +
      X ^ 2 * mk (quadraticOrbitLimitNewtonSum ρ) ^ 2) =
      1 - C ρ * X * momentSeries ρ + X ^ 2 * momentSeries ρ ^ 2 := by
    simp only [map_add, map_mul, map_pow, map_one, rescale_X, rescale_C', hM, map_neg]
    ring
  have h := congrArg (rescale (-1 : ℝ)) (quadraticOrbitLimitNewtonSum_series_identity ρ)
  rw [map_mul, map_neg, rescale_X_mul_derivative, map_sub, map_add, rescale_X_mul_derivative,
    map_one, hG, hM] at h
  exact h

private lemma derivative_moment_G (ρ : ℝ) :
    d⁄dX (1 - C ρ * X * momentSeries ρ + X ^ 2 * momentSeries ρ ^ 2) =
      -(C ρ * (momentSeries ρ + X * d⁄dX (momentSeries ρ))) +
        (2 * X * momentSeries ρ ^ 2 + 2 * X ^ 2 * momentSeries ρ * d⁄dX (momentSeries ρ)) := by
  simp only [map_add, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
    Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- The inverse series `u = t A(t) = ∑ m_k t ^ (k + 1)` of issue #2110, §C. -/
private def inverseSeries (ρ : ℝ) : ℝ⟦X⟧ := X * momentSeries ρ

/-- The differential equation `u' (q(u) + t q'(u)) = q(u)`, `q(u) = 1 - ρ u + u²`, of §C. -/
private lemma inverseSeries_ode (ρ : ℝ) :
    d⁄dX (inverseSeries ρ) * (1 - C ρ * inverseSeries ρ + inverseSeries ρ * inverseSeries ρ +
      X * (inverseSeries ρ + inverseSeries ρ - C ρ)) =
      1 - C ρ * inverseSeries ρ + inverseSeries ρ * inverseSeries ρ := by
  have h := momentSeries_identity ρ
  have hU : d⁄dX (inverseSeries ρ) = momentSeries ρ + X * d⁄dX (momentSeries ρ) := by
    rw [inverseSeries, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul]
    ring
  rw [derivative_moment_G] at h
  rw [hU, inverseSeries]
  linear_combination h

/-! ### A Catalan majorant under nonnegativity -/

private lemma coeff_mul_nonneg {f g : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n f)
    (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) : 0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hf _) (hg _)

private lemma coeff_X_mul_nonneg {f : ℝ⟦X⟧} (hf : ∀ n, 0 ≤ coeff n f) (n : ℕ) :
    0 ≤ coeff n (X * f) := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul]
    exact hf n

/-- If all limiting moments are nonnegative, then `m_(n+1) ≤ ρ (m_n + [tⁿ] A²)`. -/
private lemma moment_succ_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (n : ℕ) : quadraticOrbitLimitMoment ρ (n + 1) ≤
      ρ * (quadraticOrbitLimitMoment ρ n + coeff n (momentSeries ρ ^ 2)) := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = momentSeries ρ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = A + X * d⁄dX A := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = X * A ^ 2 + X * (X * (A * d⁄dX A)) + X * (X * (A * d⁄dX A)) +
    X * (A ^ 2 * D) := ⟨_, rfl⟩
  rw [← hAdef]
  have hAk : ∀ k, coeff k A = quadraticOrbitLimitMoment ρ k := fun k => by
    simp [hAdef, momentSeries]
  have hA : ∀ k, 0 ≤ coeff k A := fun k => (hAk k).symm ▸ hm k
  have hA' : ∀ k, 0 ≤ coeff k (d⁄dX A) := fun k => by
    rw [coeff_derivative]
    have := hA (k + 1)
    positivity
  have hDk : ∀ k, coeff k D = (k + 1) * coeff k A := fun k => by
    rw [hDdef, map_add, coeff_X_mul_derivative]
    ring
  have hD : ∀ k, 0 ≤ coeff k D := fun k => by
    rw [hDk]
    have := hA k
    positivity
  have hA2 : ∀ k, 0 ≤ coeff k (A ^ 2) := by
    rw [sq]
    exact coeff_mul_nonneg hA hA
  have hN : 0 ≤ coeff n N := by
    simp only [hNdef, map_add]
    have := coeff_X_mul_nonneg hA2 n
    have := coeff_X_mul_nonneg (coeff_X_mul_nonneg (coeff_mul_nonneg hA hA')) n
    have := coeff_X_mul_nonneg (coeff_mul_nonneg hA2 hD) n
    positivity
  have hid : D - 1 = X * (C ρ * (X * d⁄dX A) + C ρ * (A * D) - N) := by
    have h := momentSeries_identity ρ
    rw [derivative_moment_G, ← hAdef] at h
    rw [hNdef, hDdef]
    linear_combination h
  have hc := congrArg (coeff (n + 1)) hid
  rw [coeff_succ_X_mul] at hc
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_mul_derivative, hDk, coeff_one,
    Nat.succ_ne_zero, ite_false, sub_zero] at hc
  have hAD : coeff n (A * D) ≤ (n + 1) * coeff n (A ^ 2) := by
    rw [sq, coeff_mul, coeff_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [hDk]
    have hle : (kl.2 : ℝ) + 1 ≤ n + 1 := by exact_mod_cast (by lia : kl.2 + 1 ≤ n + 1)
    have h1 := hA kl.1
    have h2 := hA kl.2
    nlinarith [mul_nonneg h1 h2]
  rw [hAk, hAk] at hc
  have hmn := hm n
  have hA2n := hA2 n
  have key : ((n : ℝ) + 2) * quadraticOrbitLimitMoment ρ (n + 1) ≤
      ((n : ℝ) + 2) * (ρ * (quadraticOrbitLimitMoment ρ n + coeff n (A ^ 2))) := by
    push_cast at hc
    nlinarith [mul_le_mul_of_nonneg_left hAD hρ, mul_nonneg hρ hmn, mul_nonneg hρ hA2n]
  exact le_of_mul_le_mul_left key (by positivity)

private lemma catalan_le_succ (n : ℕ) : (catalan n : ℝ) ≤ catalan (n + 1) := by
  rw [catalan_succ']
  push_cast
  have := Finset.single_le_sum (f := fun ij : ℕ × ℕ => (catalan ij.1 : ℝ) * catalan ij.2)
    (fun _ _ => by positivity)
    (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add n) :
      ((0, n) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n)
  simpa [catalan_zero] using this

/-- If all limiting moments are nonnegative, then `m_n ≤ (2 ρ + 1) ^ n C_n`. -/
private lemma moment_le_catalan {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (n : ℕ) :
    quadraticOrbitLimitMoment ρ n ≤ (2 * ρ + 1) ^ n * catalan n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [quadraticOrbitLimitMoment_eq, quadraticOrbitLimitNewtonSum_zero]
  set K := 2 * ρ + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hsq : coeff n (momentSeries ρ ^ 2) ≤ K ^ n * catalan (n + 1) := by
    rw [sq, coeff_mul, catalan_succ']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    have h1 := ih kl.1 (by lia)
    have h2 := ih kl.2 (by lia)
    simp only [momentSeries, coeff_mk]
    calc quadraticOrbitLimitMoment ρ kl.1 * quadraticOrbitLimitMoment ρ kl.2
        ≤ (K ^ kl.1 * catalan kl.1) * (K ^ kl.2 * catalan kl.2) :=
          mul_le_mul h1 h2 (hm _) (by positivity)
      _ = K ^ n * (catalan kl.1 * catalan kl.2) := by
          rw [← hkl, pow_add]
          ring
  have hn : quadraticOrbitLimitMoment ρ n ≤ K ^ n * catalan (n + 1) :=
    (ih n (by lia)).trans (mul_le_mul_of_nonneg_left (catalan_le_succ n) (pow_nonneg hK0 n))
  have hKC : 0 ≤ K ^ n * (catalan (n + 1) : ℝ) := by positivity
  calc quadraticOrbitLimitMoment ρ (n + 1)
      ≤ ρ * (quadraticOrbitLimitMoment ρ n + coeff n (momentSeries ρ ^ 2)) :=
        moment_succ_le hρ hm n
    _ ≤ ρ * (K ^ n * catalan (n + 1) + K ^ n * catalan (n + 1)) := by gcongr
    _ ≤ K ^ (n + 1) * catalan (n + 1) := by
        rw [pow_succ]
        nlinarith

/-- If all limiting moments are nonnegative, the inverse series has a positive radius. -/
private lemma inverseSeries_summable {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) :
    ∃ s, 0 < s ∧ Summable fun n => coeff n (inverseSeries ρ) * s ^ n := by
  set K := 2 * ρ + 1 with hK
  have hK1 : 1 ≤ K := by linarith
  refine ⟨1 / (8 * K), by positivity, ?_⟩
  rw [← summable_nat_add_iff 1]
  refine (summable_geometric_two.mul_left (1 / (8 * K))).of_nonneg_of_le (fun n => ?_)
    fun n => ?_
  · rw [inverseSeries, coeff_succ_X_mul, momentSeries, coeff_mk]
    have := hm n
    positivity
  · rw [inverseSeries, coeff_succ_X_mul, momentSeries, coeff_mk]
    have h1 := moment_le_catalan hρ hm n
    have h2 : (catalan n : ℝ) ≤ 4 ^ n := by
      have : catalan n ≤ 4 ^ n := by
        rw [catalan_eq_centralBinom_div]
        exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow n)
      exact_mod_cast this
    calc quadraticOrbitLimitMoment ρ n * (1 / (8 * K)) ^ (n + 1)
        ≤ (K ^ n * 4 ^ n) * (1 / (8 * K)) ^ (n + 1) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = 1 / (8 * K) * (1 / 2) ^ n := by
          simp only [pow_succ, div_pow, one_pow, mul_pow]
          field_simp
          rw [← mul_pow]
          norm_num

/-! ### The compositional inverse `φ` and the parameter range -/

/-- The critical parameter `ρ_* = 2 sin (π / 4 + 1 / 2) = 1.9190...` of RealRooted issue #2110. -/
def quadraticOrbitRhoStar : ℝ := 2 * Real.sin (π / 4 + 1 / 2)

/-- For `0 ≤ ρ < 2`, the closed form `H(x) = (2 / δ) (arctan ((2 x - ρ) / δ) + arctan (ρ / δ))`,
`δ = √(4 - ρ²)`, of `∫₀ˣ dv / (1 - ρ v + v²)` (see `hasDerivAt_quadraticOrbitIntegral`). -/
def quadraticOrbitIntegral (ρ x : ℝ) : ℝ :=
  2 / √(4 - ρ ^ 2) *
    (Real.arctan ((2 * x - ρ) / √(4 - ρ ^ 2)) + Real.arctan (ρ / √(4 - ρ ^ 2)))

/-- The function `φ(x) = q(x) H(x)` with `q(x) = 1 - ρ x + x²` of RealRooted issue #2110, §C:
the compositional inverse of the inverse series `t + ∑ m_k t ^ (k + 1)`. -/
def quadraticOrbitInverse (ρ x : ℝ) : ℝ := (1 - ρ * x + x ^ 2) * quadraticOrbitIntegral ρ x

/-- `ρ_* ≤ 2`. -/
lemma quadraticOrbitRhoStar_le_two : quadraticOrbitRhoStar ≤ 2 := by
  have := Real.sin_le_one (π / 4 + 1 / 2)
  rw [quadraticOrbitRhoStar]
  linarith

private lemma q_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) : 0 < 1 - ρ * x + x ^ 2 := by
  nlinarith [sq_nonneg (x - ρ / 2)]

private lemma sqrt_four_sub_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) : 0 < √(4 - ρ ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith)

/-- `H' = 1 / q`, so `H(x) = ∫₀ˣ dv / (1 - ρ v + v²)`. -/
theorem hasDerivAt_quadraticOrbitIntegral {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    HasDerivAt (quadraticOrbitIntegral ρ) (1 / (1 - ρ * x + x ^ 2)) x := by
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hδsq : √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1 : HasDerivAt (fun x => (2 * x - ρ) / √(4 - ρ ^ 2)) (2 / √(4 - ρ ^ 2)) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).sub_const ρ).div_const (√(4 - ρ ^ 2))
  refine ((h1.arctan.add_const (Real.arctan (ρ / √(4 - ρ ^ 2)))).const_mul
    (2 / √(4 - ρ ^ 2))).congr_deriv ?_
  have hq := q_pos hρ0 hρ2 x
  field_simp
  rw [hδsq]
  ring

private lemma hasDerivAt_quadraticOrbitInverse {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) (x : ℝ) :
    HasDerivAt (quadraticOrbitInverse ρ) ((2 * x - ρ) * quadraticOrbitIntegral ρ x + 1) x := by
  have hq : HasDerivAt (fun x => 1 - ρ * x + x ^ 2) (-ρ + 2 * x) x :=
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul ρ)).add
      (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  refine (hq.mul (hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 x)).congr_deriv ?_
  field_simp [(q_pos hρ0 hρ2 x).ne']
  ring

private lemma analyticAt_arctan (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  have hy : Real.arctan x ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hcos : Real.cos (Real.arctan x) ≠ 0 := (Real.cos_pos_of_mem_Ioo hy).ne'
  have htan : AnalyticAt ℝ Real.tan (Real.arctan x) := by
    rw [show Real.tan = fun z => Real.sin z / Real.cos z from funext Real.tan_eq_sin_div_cos]
    exact Real.analyticAt_sin.div Real.analyticAt_cos hcos
  have hd : deriv Real.tan (Real.arctan x) ≠ 0 := by
    rw [Real.deriv_tan]
    exact one_div_ne_zero (pow_ne_zero 2 hcos)
  have key := (analyticAt_comp_iff_of_deriv_ne_zero (g := Real.arctan) htan hd).1
    (analyticAt_id.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz =>
      (Real.arctan_tan hz.1 hz.2).symm))
  rwa [Real.tan_arctan] at key

private lemma analyticAt_quadraticOrbitInverse (ρ x : ℝ) :
    AnalyticAt ℝ (quadraticOrbitInverse ρ) x := by
  have h1 : AnalyticAt ℝ (fun x => Real.arctan ((2 * x - ρ) / √(4 - ρ ^ 2))) x :=
    (analyticAt_arctan _).comp (by fun_prop)
  unfold quadraticOrbitInverse quadraticOrbitIntegral
  fun_prop

/-- `arctan v + 1 / (2 v) ≥ π / 4 + 1 / 2` for `v > 0`, with equality at `v = 1`. -/
private lemma arctan_add_inv_ge {v : ℝ} (hv : 0 < v) :
    π / 4 + 1 / 2 ≤ Real.arctan v + (2 * v)⁻¹ := by
  have hF : ∀ y, 0 < y → HasDerivAt (fun y => Real.arctan y + (2 * y)⁻¹)
      (1 / (1 + y ^ 2) - 2 / (2 * y) ^ 2) y := fun y hy => by
    refine ((Real.hasDerivAt_arctan y).add (((hasDerivAt_id' y).const_mul 2).inv
      (by positivity : (2 : ℝ) * y ≠ 0))).congr_deriv ?_
    ring
  have h1 : π / 4 + 1 / 2 = Real.arctan 1 + (2 * 1)⁻¹ := by
    rw [Real.arctan_one]
    norm_num
  rw [h1]
  rcases le_total 1 v with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun y hy => (hF y (by linarith [mem_Ici.1 hy])).continuousAt.continuousWithinAt)
      (fun y hy => (hF y ?_).hasDerivWithinAt) (fun y hy => ?_) (mem_Ici.2 le_rfl)
      (mem_Ici.2 h) h
    · rw [interior_Ici] at hy
      linarith [mem_Ioi.1 hy]
    · rw [interior_Ici] at hy
      have hy1 : 1 < y := hy
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
      (fun y hy => (hF y hy.1).continuousAt.continuousWithinAt)
      (fun y hy => (hF y ?_).hasDerivWithinAt) (fun y hy => ?_) ⟨hv, h⟩ ⟨one_pos, le_rfl⟩ h
    · rw [interior_Ioc] at hy
      exact hy.1
    · rw [interior_Ioc] at hy
      rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by nlinarith [hy.1])]
      nlinarith [hy.1, hy.2]

/-- `arctan (ρ / √(4 - ρ²)) = arcsin (ρ / 2) < π / 4 + 1 / 2` for `0 ≤ ρ < ρ_*`. -/
private lemma arctan_div_sqrt_lt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < quadraticOrbitRhoStar) :
    Real.arctan (ρ / √(4 - ρ ^ 2)) < π / 4 + 1 / 2 := by
  have hρ2 : ρ < 2 := hρ.trans_le quadraticOrbitRhoStar_le_two
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hδsq : √(4 - ρ ^ 2) ^ 2 = 4 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have harg : ρ / √(4 - ρ ^ 2) / √(1 + (ρ / √(4 - ρ ^ 2)) ^ 2) = ρ / 2 := by
    have : 1 + (ρ / √(4 - ρ ^ 2)) ^ 2 = (2 / √(4 - ρ ^ 2)) ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
  have hpi := Real.pi_gt_three
  rw [Real.arctan_eq_arcsin, harg, Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩]
  rw [quadraticOrbitRhoStar] at hρ
  linarith

/-- **Positivity of `φ'` (RealRooted issue #2110, §D).**  For `0 ≤ ρ < ρ_*` and `x ≥ 0`,
`φ'(x) = 1 + (2 x - ρ) H(x) > 0`.  Below `ρ / 2`, with `v = (ρ - 2 x) / δ`, this reads
`2 v (θ - arctan v) < 1`, `θ = arcsin (ρ / 2)`, which follows from
`arctan v + 1 / (2 v) ≥ π / 4 + 1 / 2`. -/
theorem deriv_quadraticOrbitInverse_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < quadraticOrbitRhoStar)
    {x : ℝ} (hx : 0 ≤ x) : 0 < deriv (quadraticOrbitInverse ρ) x := by
  have hρ2 : ρ < 2 := hρ.trans_le quadraticOrbitRhoStar_le_two
  rw [(hasDerivAt_quadraticOrbitInverse hρ0 hρ2 x).deriv, quadraticOrbitIntegral]
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hθ := arctan_div_sqrt_lt hρ0 hρ
  set δ := √(4 - ρ ^ 2) with hδdef
  rcases le_or_gt ρ (2 * x) with h | h
  · have h1 : 0 ≤ Real.arctan ((2 * x - ρ) / δ) + Real.arctan (ρ / δ) := by
      rw [← neg_le_iff_add_nonneg', ← Real.arctan_neg, ← neg_div]
      exact Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
    have : 0 ≤ (2 * x - ρ) * (2 / δ * (Real.arctan ((2 * x - ρ) / δ) + Real.arctan (ρ / δ))) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) h1)
    linarith
  · set v := (ρ - 2 * x) / δ with hvdef
    have hv : 0 < v := div_pos (by linarith) hδ
    have harg : (2 * x - ρ) / δ = -v := by
      rw [hvdef, ← neg_div]
      ring_nf
    have h2 : 2 * x - ρ = -(v * δ) := by
      rw [hvdef]
      field_simp
      ring
    rw [harg, Real.arctan_neg, h2]
    have hge := arctan_add_inv_ge hv
    have key : 2 * v * (Real.arctan (ρ / δ) - Real.arctan v) < 1 := by
      calc 2 * v * (Real.arctan (ρ / δ) - Real.arctan v) < 2 * v * (2 * v)⁻¹ :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 1 := by field_simp
    have : -(v * δ) * (2 / δ * (-Real.arctan v + Real.arctan (ρ / δ))) =
        -(2 * v * (Real.arctan (ρ / δ) - Real.arctan v)) := by
      field_simp
      ring
    rw [this]
    linarith

private lemma quadraticOrbitInverse_growth {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2) :
    ∃ M, ∀ x, M ≤ x → 2 * x ≤ quadraticOrbitInverse ρ x := by
  have hδ := sqrt_four_sub_pos hρ0 hρ2
  have hmono : Monotone (quadraticOrbitIntegral ρ) := fun a b hab => by
    unfold quadraticOrbitIntegral
    have : Real.arctan ((2 * a - ρ) / √(4 - ρ ^ 2)) ≤ Real.arctan ((2 * b - ρ) / √(4 - ρ ^ 2)) :=
      Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
    have : 0 ≤ 2 / √(4 - ρ ^ 2) := by positivity
    nlinarith
  have hc : 0 < quadraticOrbitIntegral ρ 1 := by
    unfold quadraticOrbitIntegral
    have h1 : Real.arctan (-(ρ / √(4 - ρ ^ 2))) < Real.arctan ((2 * 1 - ρ) / √(4 - ρ ^ 2)) :=
      Real.arctan_strictMono (by rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hδ)
    rw [Real.arctan_neg] at h1
    have h2 : 0 < Real.arctan ((2 * 1 - ρ) / √(4 - ρ ^ 2)) + Real.arctan (ρ / √(4 - ρ ^ 2)) := by
      linarith
    positivity
  set c := quadraticOrbitIntegral ρ 1 with hcdef
  refine ⟨max 1 (ρ + 2 / c), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : ρ + 2 / c ≤ x := (le_max_right _ _).trans hx
  have hH : c ≤ quadraticOrbitIntegral ρ x := hmono hx1
  have hq := q_pos hρ0 hρ2 x
  have h3 : 2 ≤ (x - ρ) * c := by
    have := (div_le_iff₀ hc).1 (show 2 / c ≤ x - ρ by linarith)
    linarith
  unfold quadraticOrbitInverse
  nlinarith [mul_le_mul_of_nonneg_left hH hq.le, mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x)]

/-! ### The inverse series inverts `φ` on its disc of convergence -/

private lemma ev_one (t : ℝ) : ev 1 t = 1 := by
  simpa using ev_C 1 t

private lemma onDisc_one (s : ℝ) : OnDisc s 1 := by
  simpa using onDisc_C s 1

/-- The differential equation of the inverse series, evaluated inside its disc. -/
private lemma ev_inverseSeries_ode {ρ s : ℝ} (hU : OnDisc s (inverseSeries ρ)) {y : ℝ}
    (hy : |y| < s) :
    ev (d⁄dX (inverseSeries ρ)) y * (1 - ρ * ev (inverseSeries ρ) y +
      ev (inverseSeries ρ) y * ev (inverseSeries ρ) y +
        y * (ev (inverseSeries ρ) y + ev (inverseSeries ρ) y - ρ)) =
      1 - ρ * ev (inverseSeries ρ) y + ev (inverseSeries ρ) y * ev (inverseSeries ρ) y := by
  set U := inverseSeries ρ
  have h := congrArg (fun f => ev f y) (inverseSeries_ode ρ)
  have hCU := (onDisc_C s ρ).mul hU
  have hUU := hU.mul hU
  have hq := ((onDisc_one s).sub hCU).add hUU
  have hl := (onDisc_X s).mul ((hU.add hU).sub (onDisc_C s ρ))
  have eq : ev (1 - C ρ * U + U * U) y = 1 - ρ * ev U y + ev U y * ev U y := by
    rw [ev_add ((onDisc_one s).sub hCU) hUU hy, ev_sub (onDisc_one s) hCU hy, ev_one,
      ev_mul (onDisc_C s ρ) hU hy, ev_C, ev_mul hU hU hy]
  have el : ev (X * (U + U - C ρ)) y = y * (ev U y + ev U y - ρ) := by
    rw [ev_mul (onDisc_X s) ((hU.add hU).sub (onDisc_C s ρ)) hy, ev_X,
      ev_sub (hU.add hU) (onDisc_C s ρ) hy, ev_add hU hU hy, ev_C]
  rw [ev_mul hU.derivative (hq.add hl) hy, ev_add hq hl hy, eq, el] at h
  linear_combination h

/-- **`φ ∘ u = id` on the disc of convergence.**  The differential equation integrates to
`t / q(u t) = H(u t)`. -/
private lemma quadraticOrbitInverse_ev {ρ s t : ℝ} (hρ0 : 0 ≤ ρ) (hρ2 : ρ < 2)
    (hU : OnDisc s (inverseSeries ρ)) (ht0 : 0 ≤ t) (hts : t < s) :
    quadraticOrbitInverse ρ (ev (inverseSeries ρ) t) = t := by
  set U := inverseSeries ρ with hUdef
  have hΦ : ∀ y ∈ Metric.ball (0 : ℝ) s, HasDerivAt
      (fun y => y / (1 - ρ * ev U y + ev U y ^ 2) - quadraticOrbitIntegral ρ (ev U y)) 0 y := by
    intro y hy
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
    have hu := hU.hasDerivAt_ev hy
    have hqpos := q_pos hρ0 hρ2 (ev U y)
    have hqd : HasDerivAt (fun y => 1 - ρ * ev U y + ev U y ^ 2)
        (-(ρ * ev (d⁄dX U) y) + 2 * ev U y * ev (d⁄dX U) y) y := by
      convert ((hasDerivAt_const y 1).sub (hu.const_mul ρ)).add (hu.pow 2) using 1
      push_cast
      ring
    have h1 := (hasDerivAt_id y).div hqd hqpos.ne'
    have h2 := (hasDerivAt_quadraticOrbitIntegral hρ0 hρ2 (ev U y)).comp y hu
    refine (h1.sub h2).congr_deriv ?_
    have hode := ev_inverseSeries_ode hU hy
    rw [← hUdef] at hode
    simp only [id]
    field_simp
    linear_combination (-1) * hode
  have hball : ∀ {y : ℝ}, 0 ≤ y → y < s → y ∈ Metric.ball (0 : ℝ) s := fun h0 h1 => by
    rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg h0]
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) s).isPreconnected
    (fun y hy => (hΦ y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hΦ y hy).deriv) (hball ht0 hts) (hball le_rfl (ht0.trans_lt hts))
  have hU0 : ev U 0 = 0 := by
    rw [ev_zero_right, hUdef, inverseSeries, coeff_zero_X_mul]
  have hH0 : quadraticOrbitIntegral ρ 0 = 0 := by
    simp [quadraticOrbitIntegral, neg_div, Real.arctan_neg]
  simp only [hU0, hH0, zero_div, sub_zero] at hconst
  have hqpos := q_pos hρ0 hρ2 (ev U t)
  rw [quadraticOrbitInverse, ← sub_eq_zero.1 hconst]
  field_simp

/-! ### Main results -/

/-- **A negative limiting moment below `ρ_*` (RealRooted issue #2110, §C–§D).**  For
`0 ≤ ρ < ρ_* = 2 sin (π / 4 + 1 / 2)`, some limiting moment `m_k` is negative. -/
theorem exists_quadraticOrbitLimitMoment_neg {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < quadraticOrbitRhoStar) : ∃ k, quadraticOrbitLimitMoment ρ k < 0 := by
  by_contra hcon
  push Not at hcon
  have hρ2 : ρ < 2 := hρ.trans_le quadraticOrbitRhoStar_le_two
  have hcoeff : ∀ n, 0 ≤ coeff n (inverseSeries ρ) := fun n => by
    rcases n with _ | n
    · simp [inverseSeries]
    · simpa [inverseSeries, coeff_succ_X_mul, momentSeries] using hcon n
  refine pringsheim_inverse_obstruction (φ := quadraticOrbitInverse ρ) hcoeff ?_
    (inverseSeries_summable hρ0 hcon)
    (fun x hx => ⟨analyticAt_quadraticOrbitInverse ρ x,
      (deriv_quadraticOrbitInverse_pos hρ0 hρ hx.le).ne'⟩)
    (quadraticOrbitInverse_growth hρ0 hρ2) fun t s ht hts hs => ?_
  · simp [inverseSeries, coeff_succ_X_mul, momentSeries, quadraticOrbitLimitMoment_eq,
      quadraticOrbitLimitNewtonSum_zero]
  · refine quadraticOrbitInverse_ev hρ0 hρ2 (fun r hr hrs => ?_) ht hts
    refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rw [abs_of_nonneg (hcoeff n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs.le n) (hcoeff n)

/-- **Eventual nonreal zeros below `ρ_*` (RealRooted issue #2110).**  For
`0 ≤ ρ < 2 sin (π / 4 + 1 / 2)` and `γ ≥ 0`, every sufficiently large row of the orbit
`P_(n+1) = x P_n'' + ρ x P_n' + (x + γ) P_n` has a nonreal zero. -/
theorem IsQuadraticDifferentialOrbit.nonreal_root_of_lt_rhoStar {P : ℕ → ℝ[X]} {ρ γ : ℝ}
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ)
    (hlt : ρ < quadraticOrbitRhoStar) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ z : ℂ, ((P n).map Complex.ofRealHom).eval z = 0 ∧ z.im ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_quadraticOrbitLimitMoment_neg hρ hlt
  exact hP.nonreal_root_of_limitMoment_neg hρ hγ hk

end RealRooted
