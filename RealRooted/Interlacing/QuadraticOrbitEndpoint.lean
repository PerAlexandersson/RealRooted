module

public import RealRooted.Interlacing.QuadraticOrbitLimitMeasure
import all RealRooted.Interlacing.QuadraticOrbitPringsheim
import all RealRooted.Interlacing.QuadraticOrbitLimitMeasure
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# The sharp upper endpoint of the limiting root measure of a quadratic differential orbit

For `2 ≤ ρ` and `0 ≤ γ`, the empirical root measures of the orbit `P 0 = 1`,
`P (n + 1) = X P_n'' + ρ X P_n' + (X + γ) P_n` converge weakly to a probability measure `μ_ρ`
with moments `m_k = quadraticOrbitLimitMoment ρ k`
(`IsQuadraticDifferentialOrbit.tendsto_rootMeasure`).  RealRooted issue #2114, §2, locates the
upper end of its support.  For `ρ > 2` put `κ = √(ρ² - 4)` and let `w > 1` solve
`arccoth w - 1 / (2 w) = arcosh (ρ / 2)`; then `b(ρ) = 4 w / (κ (w² - 1))`, and `b(2) = 4`.

* `quadraticOrbitEdgeParam`, `quadraticOrbitEdgeParam_spec`, `quadraticOrbitEdgeParam_unique`:
  the parameter `w(ρ)`, written with `arccoth w = log ((w + 1) / (w - 1)) / 2`;
* `quadraticOrbitEndpoint`, `quadraticOrbitEndpoint_two`, `quadraticOrbitEndpoint_of_two_lt`:
  the endpoint `b(ρ)`;
* `summable_quadraticOrbitLimitMoment`, `not_summable_quadraticOrbitLimitMoment`: the moment
  series `∑ m_k t ^ k` has radius of convergence exactly `1 / b(ρ)`, that is
  `limsup m_k ^ (1 / k) = b(ρ)`; `tendsto_quadraticOrbitLimitMoment_rpow`: in fact
  `m_k ^ (1 / k) → b(ρ)`;
* `IsQuadraticDifferentialOrbit.limit_compl_Icc_endpoint`: the limit measure lives on
  `[0, b(ρ)]`; `IsQuadraticDifferentialOrbit.limit_Ioi_pos`: it charges `(y, ∞)` for every
  `y < b(ρ)`, so `b(ρ)` is the largest point of its support;
* `IsQuadraticDifferentialOrbit.tendsto_rootMeasure_endpoint`: the limit theorem with the sharp
  support bound.

The proof follows §2 of the issue.  The inverse series `u(t) = ∑ m_k t ^ (k + 1)` satisfies
`φ (u t) = t` with `φ = q H`, `q(u) = 1 - ρ u + u²`, `H = ∫₀ᵘ 1 / q`, as long as `u` stays below
the smaller root of `q`.  Let `a = (ρ - κ w) / 2` be the first positive critical point of `φ`,
with critical value `τ = φ a = κ (w² - 1) / (4 w) = 1 / b(ρ)`.  A radius `R < τ` is impossible by
Pringsheim's theorem (the local inverse of `φ` continues `u` beyond `R`), and a radius `R > τ` is
impossible because the differential equation `u' (q(u) + t q'(u)) = q(u)` fails at `t = τ`, where
`u τ = a` and `q(a) + τ q'(a) = q(a) φ'(a) = 0`.  The positivity `φ' > 0` on `[0, a)` is the
monotonicity of `arccoth v - 1 / (2 v)`.

The disc-of-convergence API, the real form of Pringsheim's theorem and the inverse series are
the private ones of `QuadraticOrbitPringsheim` (#2110), imported with `import all`; so are the
private measure lemmas of `QuadraticOrbitLimitMeasure`.

The asymptotics of `b(ρ)` are in `QuadraticOrbitEndpointAsymptotics`, and full support at
`ρ = 2` (the Marchenko–Pastur law) in `QuadraticOrbitMarchenkoPastur`, and full support for
`ρ > 2` (§3) in `QuadraticOrbitFullSupport`. The edge behaviour (§4: no atoms, edge mass
bounds, Cauchy transform asymptotics) is in `QuadraticOrbitEdges` and the real-variable part
of the critical strip (§5) in `QuadraticOrbitCriticalStrip` and `QuadraticOrbitStripMonotone`;
the density and its edge asymptotics are in `QuadraticOrbitDensity` and
`QuadraticOrbitAbsolutelyContinuous`. The conditional measure-level statements on the strip are
in `QuadraticOrbitStripMeasure`, which reuses the `IsPrimitive` radius argument (stated here for
any `ρ` with nonnegative limiting moments) and the support lemmas `measure_Ioi_of_summable` and
`measure_Ioi_pos_of_not_summable`.
-/

public section

open PowerSeries Filter Topology Set MeasureTheory
open scoped Real Polynomial

noncomputable section

namespace RealRooted

/-! ### Nonnegative coefficients and a positive radius -/

private lemma coeff_inverseSeries_nonneg_of {ρ : ℝ} (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (n : ℕ) : 0 ≤ coeff n (inverseSeries ρ) := by
  rcases n with _ | n
  · simp [inverseSeries]
  · rw [inverseSeries, coeff_succ_X_mul, momentSeries, coeff_mk]
    exact hm n

private lemma coeff_inverseSeries_nonneg {ρ : ℝ} (hρ : 2 ≤ ρ) (n : ℕ) :
    0 ≤ coeff n (inverseSeries ρ) :=
  coeff_inverseSeries_nonneg_of (quadraticOrbitLimitMoment_nonneg hρ) n

/-- Summability of the inverse series is summability of the moment series. -/
private lemma summable_inverseSeries_iff (ρ t : ℝ) :
    (Summable fun n => coeff n (inverseSeries ρ) * t ^ n) ↔
      Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  rw [← summable_nat_add_iff 1]
  simp only [inverseSeries, coeff_succ_X_mul, momentSeries, coeff_mk, pow_succ, ← mul_assoc]
  rcases eq_or_ne t 0 with rfl | ht
  · refine iff_of_true (by simp) (summable_of_ne_finset_zero (s := {0}) fun k hk => ?_)
    rw [Finset.mem_singleton] at hk
    simp [hk]
  · exact summable_mul_right_iff ht

/-- Nonnegative limiting moments give a positive radius (`m₁ = ρ / 2` gives `ρ ≥ 0`). -/
private lemma summable_inverseSeries_pos {ρ : ℝ} (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) :
    ∃ s, 0 < s ∧ Summable fun n => coeff n (inverseSeries ρ) * s ^ n := by
  exact inverseSeries_summable (by linarith [hm 1, quadraticOrbitLimitMoment_one ρ]) hm

private lemma OnDisc.summable_of_nonneg {U : ℝ⟦X⟧} (hU : ∀ n, 0 ≤ coeff n U) {s : ℝ}
    (hd : OnDisc s U) {t : ℝ} (h0 : 0 ≤ t) (hts : t < s) :
    Summable fun n => coeff n U * t ^ n :=
  (hd t h0 hts).congr fun n => by rw [abs_of_nonneg (hU n)]

private lemma ev_mono {U : ℝ⟦X⟧} (hU : ∀ n, 0 ≤ coeff n U) {y t : ℝ} (hy : 0 ≤ y)
    (hyt : y ≤ t) (ht : Summable fun n => coeff n U * t ^ n) : ev U y ≤ ev U t := by
  have hle : ∀ n, coeff n U * y ^ n ≤ coeff n U * t ^ n := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyt n) (hU n)
  exact Summable.tsum_le_tsum hle
    (ht.of_nonneg_of_le (fun n => mul_nonneg (hU n) (pow_nonneg hy n)) hle) ht

private lemma ev_nonneg {U : ℝ⟦X⟧} (hU : ∀ n, 0 ≤ coeff n U) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ev U t :=
  tsum_nonneg fun n => mul_nonneg (hU n) (pow_nonneg ht n)

private lemma ev_inverseSeries_zero (ρ : ℝ) : ev (inverseSeries ρ) 0 = 0 := by
  rw [ev_zero_right, inverseSeries, coeff_zero_X_mul]

/-! ### Inverting `φ = q H` up to its first critical point -/

/-- `φ(x) = q(x) H(x)` with `q(x) = 1 - ρ x + x²`. -/
private def phi (ρ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := (1 - ρ * x + x ^ 2) * H x

/-- `H` is an analytic primitive of `1 / q`, vanishing at `0`, on `(-∞, r)`, where `q > 0`. -/
private structure IsPrimitive (ρ r : ℝ) (H : ℝ → ℝ) : Prop where
  q_pos : ∀ x < r, 0 < 1 - ρ * x + x ^ 2
  eq_zero : H 0 = 0
  hasDerivAt : ∀ x < r, HasDerivAt H (1 / (1 - ρ * x + x ^ 2)) x
  analyticAt : ∀ x < r, AnalyticAt ℝ H x

variable {ρ r a : ℝ} {H : ℝ → ℝ}

private lemma IsPrimitive.hasDerivAt_phi (hH : IsPrimitive ρ r H) {x : ℝ} (hx : x < r) :
    HasDerivAt (phi ρ H) ((2 * x - ρ) * H x + 1) x := by
  have hq : HasDerivAt (fun x => 1 - ρ * x + x ^ 2) (-ρ + 2 * x) x :=
    (((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul ρ)).add
      (hasDerivAt_pow 2 x)).congr_deriv (by push_cast; ring)
  refine (hq.mul (hH.hasDerivAt x hx)).congr_deriv ?_
  field_simp [(hH.q_pos x hx).ne']
  ring

private lemma IsPrimitive.analyticAt_phi (hH : IsPrimitive ρ r H) {x : ℝ} (hx : x < r) :
    AnalyticAt ℝ (phi ρ H) x := by
  have := hH.analyticAt x hx
  unfold phi
  fun_prop

/-- **`φ ∘ u = id` along `[0, t]`.**  If the inverse series converges beyond `t ≥ 0` and
`u(t) < r`, the differential equation integrates to `t / q(u t) = H(u t)`. -/
private lemma IsPrimitive.phi_ev_of {s t : ℝ} (hH : IsPrimitive ρ r H)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (hU : OnDisc s (inverseSeries ρ)) (ht0 : 0 ≤ t) (hts : t < s)
    (hut : ev (inverseSeries ρ) t < r) : phi ρ H (ev (inverseSeries ρ) t) = t := by
  set U := inverseSeries ρ with hUdef
  have hcoef : ∀ n, 0 ≤ coeff n U := coeff_inverseSeries_nonneg_of hm
  have hle : ∀ y ∈ Icc 0 t, ev U y < r := fun y hy =>
    (ev_mono hcoef hy.1 hy.2 (hU.summable_of_nonneg hcoef ht0 hts)).trans_lt hut
  have hΦ : ∀ y ∈ Icc 0 t, HasDerivAt
      (fun y => y / (1 - ρ * ev U y + ev U y ^ 2) - H (ev U y)) 0 y := by
    intro y hy
    have hy' : |y| < s := by
      rw [abs_of_nonneg hy.1]
      exact hy.2.trans_lt hts
    have hu := hU.hasDerivAt_ev hy'
    have hqpos := hH.q_pos _ (hle y hy)
    have hqd : HasDerivAt (fun y => 1 - ρ * ev U y + ev U y ^ 2)
        (-(ρ * ev (d⁄dX U) y) + 2 * ev U y * ev (d⁄dX U) y) y := by
      convert ((hasDerivAt_const y 1).sub (hu.const_mul ρ)).add (hu.pow 2) using 1
      push_cast
      ring
    have h1 := (hasDerivAt_id y).div hqd hqpos.ne'
    have h2 := (hH.hasDerivAt _ (hle y hy)).comp y hu
    refine (h1.sub h2).congr_deriv ?_
    have hode := ev_inverseSeries_ode hU hy'
    rw [← hUdef] at hode
    simp only [id]
    field_simp
    linear_combination (-1) * hode
  have hconst := constant_of_has_deriv_right_zero
    (fun y hy => (hΦ y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hΦ y (Ico_subset_Icc_self hy)).hasDerivWithinAt) t (right_mem_Icc.2 ht0)
  have hU0 : ev U 0 = 0 := ev_inverseSeries_zero ρ
  simp only [hU0, hH.eq_zero, zero_div, sub_zero] at hconst
  have hqpos := hH.q_pos _ hut
  rw [phi, ← sub_eq_zero.1 hconst]
  field_simp

private lemma IsPrimitive.phi_ev {s t : ℝ} (hH : IsPrimitive ρ r H) (hρ : 2 ≤ ρ)
    (hU : OnDisc s (inverseSeries ρ)) (ht0 : 0 ≤ t) (hts : t < s)
    (hut : ev (inverseSeries ρ) t < r) : phi ρ H (ev (inverseSeries ρ) t) = t :=
  hH.phi_ev_of (quadraticOrbitLimitMoment_nonneg hρ) hU ht0 hts hut

/-- Below the critical value, `u` stays below the critical point (intermediate values). -/
private lemma IsPrimitive.ev_lt_of {s t : ℝ} (hH : IsPrimitive ρ r H)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (hU : OnDisc s (inverseSeries ρ)) (ha0 : 0 < a) (har : a < r) (ht0 : 0 ≤ t) (hts : t < s)
    (ht : t < phi ρ H a) : ev (inverseSeries ρ) t < a := by
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn (ev (inverseSeries ρ)) (Icc 0 t) := fun y hy =>
    (hU.hasDerivAt_ev (by rw [abs_of_nonneg hy.1]; exact hy.2.trans_lt hts)).continuousAt
      |>.continuousWithinAt
  have hmem : a ∈ Icc (ev (inverseSeries ρ) 0) (ev (inverseSeries ρ) t) :=
    ⟨by rw [ev_inverseSeries_zero]; exact ha0.le, hcon⟩
  obtain ⟨y, hy, hya⟩ := intermediate_value_Icc ht0 hcont hmem
  have h := hH.phi_ev_of hm hU hy.1 (hy.2.trans_lt hts) (by rw [hya]; exact har)
  rw [hya] at h
  linarith [hy.2]

private lemma IsPrimitive.ev_lt {s t : ℝ} (hH : IsPrimitive ρ r H) (hρ : 2 ≤ ρ)
    (hU : OnDisc s (inverseSeries ρ)) (ha0 : 0 < a) (har : a < r) (ht0 : 0 ≤ t) (hts : t < s)
    (ht : t < phi ρ H a) : ev (inverseSeries ρ) t < a :=
  hH.ev_lt_of (quadraticOrbitLimitMoment_nonneg hρ) hU ha0 har ht0 hts ht

private lemma IsPrimitive.strictMonoOn_phi (hH : IsPrimitive ρ r H) (har : a < r)
    (hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * H x + 1) : StrictMonoOn (phi ρ H) (Icc 0 a) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 a)
    (fun x hx => (hH.hasDerivAt_phi (hx.2.trans_lt har)).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Icc] at hx
      rw [(hH.hasDerivAt_phi (hx.2.trans har)).deriv]
      exact hpos x ⟨hx.1.le, hx.2⟩

private lemma IsPrimitive.phi_pos (hH : IsPrimitive ρ r H) (ha0 : 0 < a) (har : a < r)
    (hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * H x + 1) : 0 < phi ρ H a := by
  have h := hH.strictMonoOn_phi har hpos ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0
  rwa [show phi ρ H 0 = 0 by simp [phi, hH.eq_zero]] at h

/-- **The radius is at least the critical value (§2).**  If the radius `R` were smaller, `u`
would increase to a limit `L < a` with `φ L = R` and `φ' L ≠ 0`; the analytic local inverse of
`φ` at `L` continues `u` beyond `R`, contradicting Pringsheim's theorem. -/
private lemma IsPrimitive.summable {t : ℝ} (hH : IsPrimitive ρ r H)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (ha0 : 0 < a) (har : a < r)
    (hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * H x + 1) (ht0 : 0 ≤ t)
    (ht : t < phi ρ H a) : Summable fun n => coeff n (inverseSeries ρ) * t ^ n := by
  set U := inverseSeries ρ with hUdef
  have hcoef : ∀ n, 0 ≤ coeff n U := coeff_inverseSeries_nonneg_of hm
  set S := {s : ℝ | 0 ≤ s ∧ Summable fun n => coeff n U * s ^ n} with hSdef
  have hdown : ∀ {s s' : ℝ}, 0 ≤ s' → s' ≤ s → s ∈ S → s' ∈ S := fun h0 hle hs =>
    ⟨h0, hs.2.of_nonneg_of_le (fun n => mul_nonneg (hcoef n) (pow_nonneg h0 n))
      fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle n) (hcoef n)⟩
  by_contra hcon
  have hSt : ∀ s ∈ S, s ≤ t := fun s hs => by
    by_contra h
    exact hcon (hdown ht0 (not_le.1 h).le hs).2
  obtain ⟨s0, hs0, hs0S⟩ := summable_inverseSeries_pos hm
  have hSne : S.Nonempty := ⟨s0, hs0.le, hs0S⟩
  have hbdd : BddAbove S := ⟨t, hSt⟩
  set R := sSup S with hRdef
  have hR : 0 < R := hs0.trans_le (le_csSup hbdd ⟨hs0.le, hs0S⟩)
  have hRt : R ≤ t := csSup_le hSne hSt
  have hdisc : OnDisc R U := fun y hy hyR => by
    obtain ⟨s, hsS, hys⟩ := exists_lt_of_lt_csSup hSne hyR
    exact (hdown hy hys.le hsS).2.congr fun n => by rw [abs_of_nonneg (hcoef n)]
  have hlt : ∀ y, 0 ≤ y → y < R → ev U y < a := fun y h0 hyR =>
    hH.ev_lt_of hm hdisc ha0 har h0 hyR (by linarith)
  have hId : ∀ y, 0 ≤ y → y < R → phi ρ H (ev U y) = y := fun y h0 hyR =>
    hH.phi_ev_of hm hdisc h0 hyR ((hlt y h0 hyR).trans har)
  have hmono : MonotoneOn (ev U) (Ioo 0 R) := fun y hy y' hy' hyy' =>
    ev_mono hcoef hy.1.le hyy' (hdisc.summable_of_nonneg hcoef hy'.1.le hy'.2)
  have hne : (ev U '' Ioo 0 R).Nonempty := (nonempty_Ioo.2 hR).image _
  have hub : ∀ v ∈ ev U '' Ioo 0 R, v ≤ a := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hlt y hy.1.le hy.2).le
  have hbdd' : BddAbove (ev U '' Ioo 0 R) := ⟨a, hub⟩
  have hlim := hmono.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hR) hbdd'
  set L := sSup (ev U '' Ioo 0 R) with hLdef
  have hmem : R / 2 ∈ Ioo 0 R := ⟨by linarith, by linarith⟩
  have hL0 : 0 ≤ L := (ev_nonneg hcoef (by linarith : (0 : ℝ) ≤ R / 2)).trans
    (le_csSup hbdd' ⟨R / 2, hmem, rfl⟩)
  have hLa : L ≤ a := csSup_le hne hub
  have hLr : L < r := hLa.trans_lt har
  have hev : ∀ᶠ y in 𝓝[<] R, y ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
  have hφL : phi ρ H L = R := by
    have h1 : Tendsto (fun y => phi ρ H (ev U y)) (𝓝[<] R) (𝓝 (phi ρ H L)) :=
      (hH.hasDerivAt_phi hLr).continuousAt.tendsto.comp hlim
    have h2 : Tendsto (fun y => phi ρ H (ev U y)) (𝓝[<] R) (𝓝 R) := by
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [hev] with y hy using (hId y hy.1.le hy.2).symm
    exact tendsto_nhds_unique h1 h2
  have hLa' : L < a := lt_of_le_of_ne hLa fun h => by
    rw [h] at hφL
    linarith
  have hφa : AnalyticAt ℝ (phi ρ H) L := hH.analyticAt_phi hLr
  have hφd : deriv (phi ρ H) L ≠ 0 := by
    rw [(hH.hasDerivAt_phi hLr).deriv]
    exact (hpos L ⟨hL0, hLa'⟩).ne'
  set g := HasStrictDerivAt.localInverse (phi ρ H) (deriv (phi ρ H) L) L
    hφa.hasStrictDerivAt hφd
  have hga : AnalyticAt ℝ g R := hφL ▸ hφa.analyticAt_localInverse hφd
  have hgu : ∀ᶠ y in 𝓝[<] R, g y = ev U y := by
    filter_upwards [hlim.eventually (hφa.hasStrictDerivAt.eventually_left_inverse hφd), hev]
      with y h1 hy
    rwa [hId y hy.1.le hy.2] at h1
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hgu
  have hl' : max l 0 < R := max_lt hl hR
  obtain ⟨s, hRs, hsum⟩ := pringsheim hcoef hR (sub_pos.2 hl') hga fun y hy => by
    have h1 : max l 0 < y := by linarith [hy.1]
    have hy0 : 0 < y := (le_max_right _ _).trans_lt h1
    rw [hlsub ⟨(le_max_left _ _).trans_lt h1, hy.2⟩]
    exact (hdisc.summable_of_nonneg hcoef hy0.le hy.2).hasSum
  exact absurd (le_csSup hbdd ⟨by linarith, hsum⟩) (not_le.2 hRs)

/-- **The radius is at most the critical value (§2).**  Otherwise `u τ = a` at `τ = φ a`, and
the differential equation `u' (q(u) + t q'(u)) = q(u)` gives `q(a) = u'(τ) q(a) φ'(a) = 0`. -/
private lemma IsPrimitive.not_summable {s : ℝ} (hH : IsPrimitive ρ r H)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k)
    (ha0 : 0 < a) (har : a < r) (hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * H x + 1)
    (hcrit : (2 * a - ρ) * H a + 1 = 0) (hs : phi ρ H a < s) :
    ¬ Summable fun n => coeff n (inverseSeries ρ) * s ^ n := by
  intro hsum
  set U := inverseSeries ρ with hUdef
  have hcoef : ∀ n, 0 ≤ coeff n U := coeff_inverseSeries_nonneg_of hm
  have hdisc : OnDisc s U := fun y hy hys =>
    hsum.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [abs_of_nonneg (hcoef n)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hys.le n) (hcoef n)
  have hmono := hH.strictMonoOn_phi har hpos
  have hτ0 := hH.phi_pos ha0 har hpos
  have hτs : |phi ρ H a| < s := by rwa [abs_of_pos hτ0]
  have hcont : ContinuousAt (ev U) (phi ρ H a) := (hdisc.hasDerivAt_ev hτs).continuousAt
  have hle : ev U (phi ρ H a) ≤ a := by
    refine le_of_tendsto (x := 𝓝[<] (phi ρ H a)) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with y hy using
      (hH.ev_lt_of hm hdisc ha0 har hy.1.le (hy.2.trans hs) hy.2).le
  have hid := hH.phi_ev_of hm hdisc hτ0.le hs (hle.trans_lt har)
  have hua : ev U (phi ρ H a) = a :=
    hmono.injOn ⟨ev_nonneg hcoef hτ0.le, hle⟩ ⟨ha0.le, le_rfl⟩ hid
  have hode := ev_inverseSeries_ode hdisc hτs
  obtain ⟨D, hD⟩ : ∃ D, D = ev (d⁄dX (inverseSeries ρ)) (phi ρ H a) := ⟨_, rfl⟩
  rw [← hUdef, hua, ← hD, phi] at hode
  have hq := hH.q_pos a har
  exact hq.ne' (by linear_combination (-1 : ℝ) * hode + (D * (1 - ρ * a + a ^ 2)) * hcrit)

/-- The radius of the moment series is the critical value `φ a`. -/
private lemma IsPrimitive.radius (hH : IsPrimitive ρ r H)
    (hm : ∀ k, 0 ≤ quadraticOrbitLimitMoment ρ k) (ha0 : 0 < a) (har : a < r)
    (hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * H x + 1) (hcrit : (2 * a - ρ) * H a + 1 = 0) :
    (∀ t, 0 ≤ t → t < phi ρ H a → Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k) ∧
      ∀ t, phi ρ H a < t → ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k :=
  ⟨fun _ ht0 ht => (summable_inverseSeries_iff ρ _).1 (hH.summable hm ha0 har hpos ht0 ht),
    fun _ ht h => hH.not_summable hm ha0 har hpos hcrit ht ((summable_inverseSeries_iff ρ _).2 h)⟩

/-! ### The case `ρ = 2` -/

private lemma isPrimitive_two : IsPrimitive 2 1 fun x => x / (1 - x) := by
  refine ⟨fun x hx => ?_, by simp, fun x hx => ?_, fun x hx => ?_⟩
  · nlinarith [sq_pos_of_pos (sub_pos.2 hx)]
  · have h : 1 - x ≠ 0 := by linarith
    refine ((hasDerivAt_id x).div ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) h).congr_deriv
      ?_
    simp only [Pi.sub_apply, id]
    rw [show (1 : ℝ) - 2 * x + x ^ 2 = (1 - x) ^ 2 by ring]
    field_simp
    ring
  · have h : 1 - x ≠ 0 := by linarith
    exact analyticAt_id.div (analyticAt_const.sub analyticAt_id) h

private lemma radius_two :
    (∀ t, 0 ≤ t → t < 4⁻¹ → Summable fun k => quadraticOrbitLimitMoment 2 k * t ^ k) ∧
      ∀ t, 4⁻¹ < t → ¬ Summable fun k => quadraticOrbitLimitMoment 2 k * t ^ k := by
  have hpos : ∀ x ∈ Ico (0 : ℝ) (1 / 2), 0 < (2 * x - 2) * (x / (1 - x)) + 1 := by
    intro x hx
    have h : 1 - x ≠ 0 := by linarith [hx.2]
    rw [show (2 * x - 2) * (x / (1 - x)) = -2 * x by field_simp; ring]
    linarith [hx.2]
  have h := isPrimitive_two.radius (quadraticOrbitLimitMoment_nonneg le_rfl)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hpos
    (by norm_num)
  have hφ : phi 2 (fun x => x / (1 - x)) (1 / 2) = 4⁻¹ := by norm_num [phi]
  rwa [hφ] at h

/-! ### The case `ρ > 2`: the parameter `w` -/

/-- `L(v) = log (v + 1) - log (v - 1) = 2 arccoth v` for `v > 1`. -/
private def logRatio (v : ℝ) : ℝ := Real.log (v + 1) - Real.log (v - 1)

/-- `F(v) = arccoth v - 1 / (2 v)`. -/
private def edgeF (v : ℝ) : ℝ := logRatio v / 2 - (2 * v)⁻¹

private lemma logRatio_eq {v : ℝ} (hv : 1 < v) :
    logRatio v = Real.log ((v + 1) / (v - 1)) := by
  rw [logRatio, Real.log_div (by linarith) (by linarith)]

private lemma hasDerivAt_edgeF {v : ℝ} (hv : 1 < v) :
    HasDerivAt edgeF (-(v ^ 2 + 1) / (2 * v ^ 2 * (v ^ 2 - 1))) v := by
  have h1 : v + 1 ≠ 0 := by linarith
  have h2 : v - 1 ≠ 0 := by linarith
  have h3 : 2 * v ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id v).add_const 1).log h1).sub (((hasDerivAt_id v).sub_const 1).log
    h2)).div_const 2 |>.sub (((hasDerivAt_id v).const_mul 2).inv h3)
  refine hd.congr_deriv ?_
  have h4 : v ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [id]
  field_simp
  ring

private lemma strictAntiOn_edgeF : StrictAntiOn edgeF (Ioi 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun v hv => (hasDerivAt_edgeF hv).continuousAt.continuousWithinAt) fun v hv => by
      rw [interior_Ioi] at hv
      have hv1 : (1 : ℝ) < v := hv
      rw [(hasDerivAt_edgeF hv1).deriv]
      have : 0 < 2 * v ^ 2 * (v ^ 2 - 1) := by
        have : 1 < v ^ 2 := by nlinarith
        positivity
      exact div_neg_of_neg_of_pos (by nlinarith) this

private lemma sqrt_facts {ρ : ℝ} (hρ : 2 < ρ) :
    0 < √(ρ ^ 2 - 4) ∧ √(ρ ^ 2 - 4) ^ 2 = ρ ^ 2 - 4 ∧ √(ρ ^ 2 - 4) < ρ := by
  have h4 : 0 < ρ ^ 2 - 4 := by nlinarith
  refine ⟨Real.sqrt_pos.2 h4, Real.sq_sqrt h4.le, ?_⟩
  rw [Real.sqrt_lt' (by linarith)]
  linarith

/-- `L(ρ / κ) = 2 arcosh (ρ / 2)`. -/
private lemma logRatio_rho_div {ρ : ℝ} (hρ : 2 < ρ) :
    logRatio (ρ / √(ρ ^ 2 - 4)) = 2 * Real.arcosh (ρ / 2) := by
  obtain ⟨hκ, hκsq, hκρ⟩ := sqrt_facts hρ
  set κ := √(ρ ^ 2 - 4)
  have hs : √((ρ / 2) ^ 2 - 1) = κ / 2 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by linear_combination hκsq / 4)
  rw [logRatio_eq ((one_lt_div hκ).2 hκρ), Real.arcosh, hs, two_mul,
    ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  have hne : ρ - κ ≠ 0 := by linarith
  field_simp
  linear_combination hκsq

private lemma edgeF_rho_div_lt {ρ : ℝ} (hρ : 2 < ρ) :
    edgeF (ρ / √(ρ ^ 2 - 4)) < Real.arcosh (ρ / 2) := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  rw [edgeF, logRatio_rho_div hρ]
  have : 0 < (2 * (ρ / √(ρ ^ 2 - 4)))⁻¹ := by positivity
  linarith

/-- A solution `w > 1` of `F w = arcosh (ρ / 2)`, by intermediate values. -/
private lemma exists_edgeF_eq {ρ : ℝ} (hρ : 2 < ρ) :
    ∃ w, 1 < w ∧ edgeF w = Real.arcosh (ρ / 2) := by
  obtain ⟨hκ, -, hκρ⟩ := sqrt_facts hρ
  have hv0 : 1 < ρ / √(ρ ^ 2 - 4) := (one_lt_div hκ).2 hκρ
  have hF0 := edgeF_rho_div_lt hρ
  have hη : 0 ≤ Real.arcosh (ρ / 2) := Real.arcosh_nonneg (by linarith)
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (2 * Real.arcosh (ρ / 2) + 2) := ⟨_, rfl⟩
  have hE : 1 < E := by
    rw [hEdef]
    exact Real.one_lt_exp_iff.2 (by linarith)
  obtain ⟨v, hvdef⟩ : ∃ v, v = (E + 1) / (E - 1) := ⟨_, rfl⟩
  have hE1 : E - 1 ≠ 0 := by linarith
  have hv1 : v + 1 = 2 * E / (E - 1) := by
    rw [hvdef]
    field_simp
    ring
  have hv2 : v - 1 = 2 / (E - 1) := by
    rw [hvdef]
    field_simp
    ring
  have hv : 1 < v := by
    have : 0 < v - 1 := by
      rw [hv2]
      exact div_pos two_pos (by linarith)
    linarith
  have hFv : Real.arcosh (ρ / 2) < edgeF v := by
    have hL : logRatio v = 2 * Real.arcosh (ρ / 2) + 2 := by
      rw [logRatio_eq hv, hv1, hv2, show 2 * E / (E - 1) / (2 / (E - 1)) = E by field_simp,
        hEdef, Real.log_exp]
    rw [edgeF, hL]
    have : (2 * v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hvlt : v < ρ / √(ρ ^ 2 - 4) := by
    by_contra h
    push Not at h
    have := strictAntiOn_edgeF.antitoneOn hv0 hv h
    linarith
  have hcont : ContinuousOn edgeF (Icc v (ρ / √(ρ ^ 2 - 4))) := fun u hu =>
    (hasDerivAt_edgeF (hv.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨w, hw, hwη⟩ := intermediate_value_Icc' hvlt.le hcont ⟨hF0.le, hFv.le⟩
  exact ⟨w, hv.trans_le hw.1, hwη⟩

open scoped Classical in
/-- The parameter `w(ρ)` of RealRooted issue #2114, §2: for `ρ > 2`, the unique `w > 1` with
`arccoth w - 1 / (2 w) = arcosh (ρ / 2)`, where `arccoth w = log ((w + 1) / (w - 1)) / 2`
(`quadraticOrbitEdgeParam_spec`, `quadraticOrbitEdgeParam_unique`).  The value is only
meaningful for `ρ > 2`. -/
def quadraticOrbitEdgeParam (ρ : ℝ) : ℝ :=
  if h : ∃ w, 1 < w ∧ Real.log ((w + 1) / (w - 1)) / 2 - (2 * w)⁻¹ = Real.arcosh (ρ / 2)
  then h.choose else 1

/-- The upper endpoint `b(ρ)` of the limiting root measure (RealRooted issue #2114, §2):
`b(ρ) = 4 w / (κ (w² - 1))` with `κ = √(ρ² - 4)` and `w = quadraticOrbitEdgeParam ρ` for
`ρ > 2`, and `b(ρ) = 4` for `ρ ≤ 2` (meaningful at `ρ = 2`). -/
def quadraticOrbitEndpoint (ρ : ℝ) : ℝ :=
  if ρ ≤ 2 then 4 else
    4 * quadraticOrbitEdgeParam ρ / (√(ρ ^ 2 - 4) * (quadraticOrbitEdgeParam ρ ^ 2 - 1))

/-- For `ρ > 2`, `b(ρ) = 4 w / (κ (w² - 1))` with `κ = √(ρ² - 4)` and `w = w(ρ)`. -/
theorem quadraticOrbitEndpoint_of_two_lt {ρ : ℝ} (hρ : 2 < ρ) :
    quadraticOrbitEndpoint ρ =
      4 * quadraticOrbitEdgeParam ρ / (√(ρ ^ 2 - 4) * (quadraticOrbitEdgeParam ρ ^ 2 - 1)) :=
  ite_eq_right (not_le.2 hρ)

/-- `w(ρ) > 1` solves `arccoth w - 1 / (2 w) = arcosh (ρ / 2)` for `ρ > 2`. -/
theorem quadraticOrbitEdgeParam_spec {ρ : ℝ} (hρ : 2 < ρ) :
    1 < quadraticOrbitEdgeParam ρ ∧
      Real.log ((quadraticOrbitEdgeParam ρ + 1) / (quadraticOrbitEdgeParam ρ - 1)) / 2 -
        (2 * quadraticOrbitEdgeParam ρ)⁻¹ = Real.arcosh (ρ / 2) := by
  have h : ∃ w, 1 < w ∧ Real.log ((w + 1) / (w - 1)) / 2 - (2 * w)⁻¹ = Real.arcosh (ρ / 2) := by
    obtain ⟨w, hw, hF⟩ := exists_edgeF_eq hρ
    exact ⟨w, hw, by rw [← logRatio_eq hw]; exact hF⟩
  rw [quadraticOrbitEdgeParam, dite_eq_left h]
  exact h.choose_spec

/-- The solution `w > 1` of `arccoth w - 1 / (2 w) = arcosh (ρ / 2)` is unique. -/
theorem quadraticOrbitEdgeParam_unique {ρ w : ℝ} (hρ : 2 < ρ) (hw : 1 < w)
    (heq : Real.log ((w + 1) / (w - 1)) / 2 - (2 * w)⁻¹ = Real.arcosh (ρ / 2)) :
    w = quadraticOrbitEdgeParam ρ := by
  obtain ⟨h1, h2⟩ := quadraticOrbitEdgeParam_spec hρ
  refine strictAntiOn_edgeF.injOn hw h1 ?_
  rw [edgeF, edgeF, logRatio_eq hw, logRatio_eq h1, heq, h2]

private lemma edgeF_edgeParam {ρ : ℝ} (hρ : 2 < ρ) :
    edgeF (quadraticOrbitEdgeParam ρ) = Real.arcosh (ρ / 2) := by
  obtain ⟨h1, h2⟩ := quadraticOrbitEdgeParam_spec hρ
  rw [edgeF, logRatio_eq h1, h2]

private lemma edgeParam_lt {ρ : ℝ} (hρ : 2 < ρ) :
    quadraticOrbitEdgeParam ρ < ρ / √(ρ ^ 2 - 4) := by
  obtain ⟨hκ, -, hκρ⟩ := sqrt_facts hρ
  by_contra h
  push Not at h
  have := strictAntiOn_edgeF.antitoneOn ((one_lt_div hκ).2 hκρ)
    (quadraticOrbitEdgeParam_spec hρ).1 h
  rw [edgeF_edgeParam hρ] at this
  linarith [edgeF_rho_div_lt hρ]

/-! ### The case `ρ > 2`: the primitive and the critical point -/

/-- `H(x) = (L(v(x)) - L(v(0))) / κ` with `v(x) = (ρ - 2 x) / κ`, a primitive of `1 / q`. -/
private def edgeH (ρ x : ℝ) : ℝ :=
  (logRatio ((ρ - 2 * x) / √(ρ ^ 2 - 4)) - logRatio (ρ / √(ρ ^ 2 - 4))) / √(ρ ^ 2 - 4)

/-- `q(x) = κ² (v(x)² - 1) / 4`. -/
private lemma q_eq {ρ : ℝ} (hρ : 2 < ρ) (x : ℝ) :
    1 - ρ * x + x ^ 2 = √(ρ ^ 2 - 4) ^ 2 * (((ρ - 2 * x) / √(ρ ^ 2 - 4)) ^ 2 - 1) / 4 := by
  obtain ⟨hκ, hκsq, -⟩ := sqrt_facts hρ
  rw [div_pow]
  field_simp
  linear_combination hκsq

private lemma isPrimitive_edgeH {ρ : ℝ} (hρ : 2 < ρ) :
    IsPrimitive ρ ((ρ - √(ρ ^ 2 - 4)) / 2) (edgeH ρ) := by
  obtain ⟨hκ, hκsq, hκρ⟩ := sqrt_facts hρ
  have hv : ∀ x, x < (ρ - √(ρ ^ 2 - 4)) / 2 → 1 < (ρ - 2 * x) / √(ρ ^ 2 - 4) := fun x hx => by
    rw [one_lt_div hκ]
    linarith
  refine ⟨fun x hx => ?_, by simp [edgeH], fun x hx => ?_, fun x hx => ?_⟩
  · rw [q_eq hρ]
    have h1 := hv x hx
    have : 0 < ((ρ - 2 * x) / √(ρ ^ 2 - 4)) ^ 2 - 1 := by nlinarith
    positivity
  · have h1 := hv x hx
    have hd : HasDerivAt (fun x => (ρ - 2 * x) / √(ρ ^ 2 - 4)) (-2 / √(ρ ^ 2 - 4)) x := by
      simpa using ((hasDerivAt_const x ρ).sub ((hasDerivAt_id x).const_mul 2)).div_const
        (√(ρ ^ 2 - 4))
    have ha := (hd.add_const 1).log (by linarith)
    have hb := (hd.sub_const 1).log (by linarith)
    refine (((ha.sub hb).sub_const (logRatio (ρ / √(ρ ^ 2 - 4)))).div_const
      (√(ρ ^ 2 - 4))).congr_deriv ?_
    rw [q_eq hρ]
    generalize (ρ - 2 * x) / √(ρ ^ 2 - 4) = v at h1 ⊢
    have h2 : v + 1 ≠ 0 := by linarith
    have h3 : v - 1 ≠ 0 := by linarith
    have h4 : v ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  · have h1 := hv x hx
    have h2 : 0 < (ρ - 2 * x) / √(ρ ^ 2 - 4) + 1 := by linarith
    have h3 : 0 < (ρ - 2 * x) / √(ρ ^ 2 - 4) - 1 := by linarith
    unfold edgeH logRatio
    fun_prop (disch := assumption)

/-- `(2 x - ρ) H(x) + 1 = 1 - v (L(v) - 2 arcosh (ρ / 2))` with `v = (ρ - 2 x) / κ`. -/
private lemma edgeH_deriv_eq {ρ : ℝ} (hρ : 2 < ρ) (x : ℝ) :
    (2 * x - ρ) * edgeH ρ x + 1 = 1 - (ρ - 2 * x) / √(ρ ^ 2 - 4) *
      (logRatio ((ρ - 2 * x) / √(ρ ^ 2 - 4)) - 2 * Real.arcosh (ρ / 2)) := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  rw [edgeH, logRatio_rho_div hρ]
  field_simp
  ring

/-- **The first positive critical point of `φ = q H` on `[0, r₋)`.**  With `κ = √(ρ² - 4)`,
`w = quadraticOrbitEdgeParam ρ` and `a = (ρ - κ w) / 2`: `φ' > 0` on `[0, a)`, `φ'(a) = 0`,
`φ' < 0` on `(a, r₋)`, `φ a = 1 / b(ρ)` and `H(a) = 1 / (κ w)`.  The sign of
`φ'(x) = (2 x - ρ) H(x) + 1 = 2 v (F w - F v)`, `v = (ρ - 2 x) / κ`, comes from `F` decreasing. -/
private lemma critical_data {ρ : ℝ} (hρ : 2 < ρ) :
    ∃ a, a = (ρ - √(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ) / 2 ∧ 0 < a ∧
      a < (ρ - √(ρ ^ 2 - 4)) / 2 ∧
      (∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * edgeH ρ x + 1) ∧
      (2 * a - ρ) * edgeH ρ a + 1 = 0 ∧
      (∀ x ∈ Ioo a ((ρ - √(ρ ^ 2 - 4)) / 2), (2 * x - ρ) * edgeH ρ x + 1 < 0) ∧
      phi ρ (edgeH ρ) a = (quadraticOrbitEndpoint ρ)⁻¹ ∧
      edgeH ρ a = (√(ρ ^ 2 - 4) * quadraticOrbitEdgeParam ρ)⁻¹ := by
  obtain ⟨hκ, -, -⟩ := sqrt_facts hρ
  obtain ⟨hw1, -⟩ := quadraticOrbitEdgeParam_spec hρ
  have hwρ := edgeParam_lt hρ
  have hFw := edgeF_edgeParam hρ
  set κ := √(ρ ^ 2 - 4) with hκdef
  set w := quadraticOrbitEdgeParam ρ with hwdef
  have key : ∀ x < (ρ - κ) / 2, 1 < (ρ - 2 * x) / κ ∧ (2 * x - ρ) * edgeH ρ x + 1 =
      2 * ((ρ - 2 * x) / κ) * (edgeF w - edgeF ((ρ - 2 * x) / κ)) := by
    intro x hx
    have hv : 1 < (ρ - 2 * x) / κ := by
      rw [one_lt_div hκ]
      linarith
    refine ⟨hv, ?_⟩
    rw [edgeH_deriv_eq hρ x, ← hκdef, hFw, edgeF]
    generalize (ρ - 2 * x) / κ = v at hv ⊢
    linear_combination -(mul_inv_cancel₀ (mul_ne_zero two_ne_zero (by linarith : (0 : ℝ) < v).ne'))
  set a := (ρ - κ * w) / 2 with hadef
  have hva : (ρ - 2 * a) / κ = w := by
    rw [hadef]
    field_simp
    ring
  have ha0 : 0 < a := by
    have := (lt_div_iff₀ hκ).1 hwρ
    rw [hadef]
    linarith
  have har : a < (ρ - κ) / 2 := by
    rw [hadef]
    nlinarith
  have hpos : ∀ x ∈ Ico 0 a, 0 < (2 * x - ρ) * edgeH ρ x + 1 := by
    intro x hx
    obtain ⟨hv, h⟩ := key x (by linarith [hx.2])
    have hvw : w < (ρ - 2 * x) / κ := by
      rw [lt_div_iff₀ hκ]
      linarith [hx.2]
    have := strictAntiOn_edgeF hw1 hv hvw
    rw [h]
    exact mul_pos (by linarith) (by linarith)
  have hneg : ∀ x ∈ Ioo a ((ρ - κ) / 2), (2 * x - ρ) * edgeH ρ x + 1 < 0 := by
    intro x hx
    obtain ⟨hv, h⟩ := key x hx.2
    have hvw : (ρ - 2 * x) / κ < w := by
      rw [div_lt_iff₀ hκ]
      linarith [hx.1]
    have := strictAntiOn_edgeF hv hw1 hvw
    rw [h]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hcrit : (2 * a - ρ) * edgeH ρ a + 1 = 0 := by
    rw [(key a har).2, hva, sub_self, mul_zero]
  have hHa : edgeH ρ a = (κ * w)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination -hcrit + 2 * edgeH ρ a * hadef)
  have hq := q_eq hρ a
  rw [← hκdef, hva] at hq
  refine ⟨a, hadef, ha0, har, hpos, hcrit, hneg, ?_, hHa⟩
  rw [quadraticOrbitEndpoint_of_two_lt hρ, ← hκdef, ← hwdef, phi, hHa, hq]
  have hw0 : w ≠ 0 := by linarith
  have hw2 : w ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

private lemma radius_gt_two {ρ : ℝ} (hρ : 2 < ρ) :
    0 < quadraticOrbitEndpoint ρ ∧
      (∀ t, 0 ≤ t → t < (quadraticOrbitEndpoint ρ)⁻¹ →
        Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k) ∧
      ∀ t, (quadraticOrbitEndpoint ρ)⁻¹ < t →
        ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  obtain ⟨a, -, ha0, har, hpos, hcrit, -, hφ, -⟩ := critical_data hρ
  have hH := isPrimitive_edgeH hρ
  have hτ := hH.phi_pos ha0 har hpos
  obtain ⟨h1, h2⟩ := hH.radius (quadraticOrbitLimitMoment_nonneg hρ.le) ha0 har hpos hcrit
  rw [hφ] at hτ h1 h2
  exact ⟨inv_pos.1 hτ, h1, h2⟩

/-! ### The radius of convergence of the moment series -/

private lemma radius_endpoint {ρ : ℝ} (hρ : 2 ≤ ρ) :
    0 < quadraticOrbitEndpoint ρ ∧
      (∀ t, 0 ≤ t → t < (quadraticOrbitEndpoint ρ)⁻¹ →
        Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k) ∧
      ∀ t, (quadraticOrbitEndpoint ρ)⁻¹ < t →
        ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  rcases hρ.eq_or_lt with rfl | h
  · rw [quadraticOrbitEndpoint, ite_eq_left le_rfl]
    exact ⟨by norm_num, radius_two⟩
  · exact radius_gt_two h

/-- `b(2) = 4`, the endpoint of the Marchenko–Pastur law `(1 / (2 π)) √((4 - y) / y)`. -/
theorem quadraticOrbitEndpoint_two : quadraticOrbitEndpoint 2 = 4 :=
  ite_eq_left le_rfl

/-- `b(ρ) > 0` for `ρ ≥ 2`. -/
theorem quadraticOrbitEndpoint_pos {ρ : ℝ} (hρ : 2 ≤ ρ) : 0 < quadraticOrbitEndpoint ρ :=
  (radius_endpoint hρ).1

/-- **The moment series converges below `1 / b(ρ)` (issue #2114, §2).**  For `ρ ≥ 2`,
`0 ≤ t` and `t b(ρ) < 1`, the series `∑ m_k t ^ k` converges. -/
theorem summable_quadraticOrbitLimitMoment {ρ t : ℝ} (hρ : 2 ≤ ρ) (ht0 : 0 ≤ t)
    (ht : t * quadraticOrbitEndpoint ρ < 1) :
    Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  obtain ⟨hb, h1, -⟩ := radius_endpoint hρ
  refine h1 t ht0 ?_
  rw [← one_div]
  exact (lt_div_iff₀ hb).2 ht

/-- **The moment series diverges above `1 / b(ρ)` (issue #2114, §2).**  For `ρ ≥ 2` and
`t b(ρ) > 1`, the series `∑ m_k t ^ k` diverges.  With `summable_quadraticOrbitLimitMoment`,
the radius of convergence is exactly `1 / b(ρ)`, that is `limsup m_k ^ (1 / k) = b(ρ)`. -/
theorem not_summable_quadraticOrbitLimitMoment {ρ t : ℝ} (hρ : 2 ≤ ρ)
    (ht : 1 < t * quadraticOrbitEndpoint ρ) :
    ¬ Summable fun k => quadraticOrbitLimitMoment ρ k * t ^ k := by
  obtain ⟨hb, -, h2⟩ := radius_endpoint hρ
  refine h2 t ?_
  rw [← one_div]
  exact (div_lt_iff₀ hb).2 ht

/-! ### The top of the support from the radius of the moment series -/

/-- Markov bounds `μ (R, ∞) ≤ M_j / R ^ j` and a convergent `∑ M_k R⁻ᵏ` give `μ (R, ∞) = 0`. -/
private lemma measure_Ioi_of_summable {μ : Measure ℝ} {M : ℕ → ℝ} {R : ℝ}
    (hle : ∀ j, μ (Ioi R) ≤ ENNReal.ofReal (M j / R ^ j))
    (hsum : Summable fun k => M k * R⁻¹ ^ k) : μ (Ioi R) = 0 :=
  measure_Ioi_of_le_tendsto hle (fun j => by rw [inv_pow, div_eq_mul_inv])
    hsum.tendsto_atTop_zero

/-- A probability measure on `[0, ∞)` with moments `M_k`, whose moment series diverges at every
`t` with `t b > 1`, charges `(y, ∞)` for every `y < b`.  Otherwise `M_j ≤ y₀ ^ j` with `y₀ < b`,
and the moment series would converge beyond `1 / b`. -/
private lemma measure_Ioi_pos_of_not_summable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℕ → ℝ} {b y : ℝ} (hb : 0 < b) (h0 : μ (Iio 0) = 0) (hmom : ∀ j, ∫ x, x ^ j ∂μ = M j)
    (hns : ∀ t, 1 < t * b → ¬ Summable fun k => M k * t ^ k) (hy : y < b) : 0 < μ (Ioi y) := by
  set y₀ := max y 0
  have hy₀ : y₀ < b := max_lt hy hb
  have hy₀0 : 0 ≤ y₀ := le_max_right _ _
  have hM : ∀ j, 0 ≤ M j := fun j => by
    rw [← hmom j]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.2 (measure_mono_null (fun _ hx => not_le.1 hx) h0)] with x hx
    exact pow_nonneg hx j
  refine pos_iff_ne_zero.2 fun hz => ?_
  have h1 : μ (Ioi y₀) = 0 := measure_mono_null (Ioi_subset_Ioi (le_max_left _ _)) hz
  have hmj : ∀ j, M j ≤ y₀ ^ j := fun j => by
    have hae : ∀ᵐ x ∂μ, ‖x ^ j‖ ≤ y₀ ^ j := by
      refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (measure_union_null h0 h1))
      by_contra hx'
      simp only [mem_union, mem_Iio, mem_Ioi, not_or, not_lt] at hx'
      rw [mem_ofPred_eq, norm_pow, Real.norm_of_nonneg hx'.1] at hx
      exact hx (pow_le_pow_left₀ hx'.1 hx'.2 j)
    have h := norm_integral_le_of_norm_le_const hae
    rw [probReal_univ, mul_one, hmom j, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hpos : 0 < b + y₀ := by linarith
  have hyt : y₀ * (2 / (b + y₀)) < 1 := by
    rw [mul_div_assoc', div_lt_one hpos]
    linarith
  have htb : 1 < 2 / (b + y₀) * b := by
    rw [div_mul_eq_mul_div, one_lt_div hpos]
    linarith
  refine hns _ htb
    ((summable_geometric_of_lt_one (by positivity) hyt).of_nonneg_of_le (fun j => ?_) fun j => ?_)
  · have := hM j
    positivity
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hmj j) (by positivity)

/-! ### The sharp support of the limiting root measure -/

variable {P : ℕ → ℝ[X]} {γ : ℝ}

/-- Every weak limit of empirical root measures gives no mass to `(R, ∞)` for `R > b(ρ)`. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioi_endpoint (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {R : ℝ}
    (hR : quadraticOrbitEndpoint ρ < R) : (μ : Measure ℝ) (Ioi R) = 0 := by
  have hR0 : 0 < R := (quadraticOrbitEndpoint_pos hρ).trans hR
  exact measure_Ioi_of_summable (hP.limit_Ioi_le hρ hγ ν hm hν hlim hR0)
    (summable_quadraticOrbitLimitMoment hρ (inv_nonneg.2 hR0.le)
      (by rw [inv_mul_lt_iff₀ hR0, mul_one]; exact hR))

/-- **Sharp upper support bound (issue #2114, §2).**  Every weak limit of empirical root
measures along ranks tending to infinity lives on `[0, b(ρ)]`. -/
theorem IsQuadraticDifferentialOrbit.limit_compl_Icc_endpoint
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0 :=
  measure_compl_Icc_of_Ioi (hP.limit_Iio_zero_eq_zero hρ hγ ν m hν hlim) fun _ hR =>
    hP.limit_Ioi_endpoint hρ hγ ν hm hν hlim hR

/-- **The endpoint is in the support (issue #2114, §2).**  Every weak limit of empirical root
measures along ranks tending to infinity charges `(y, ∞)` for every `y < b(ρ)`.  Otherwise its
moments would satisfy `m_j ≤ y₀ ^ j` with `y₀ < b(ρ)`, and the moment series would converge
beyond `1 / b(ρ)`. -/
theorem IsQuadraticDifferentialOrbit.limit_Ioi_pos (hP : IsQuadraticDifferentialOrbit P ρ γ)
    (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ) (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k))
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto ν atTop (𝓝 μ)) {y : ℝ}
    (hy : y < quadraticOrbitEndpoint ρ) : 0 < (μ : Measure ℝ) (Ioi y) :=
  measure_Ioi_pos_of_not_summable (quadraticOrbitEndpoint_pos hρ)
    (hP.limit_Iio_zero_eq_zero hρ hγ ν m hν hlim) (hP.integral_pow_limit hρ hγ ν hm hν hlim)
    (fun _ ht => not_summable_quadraticOrbitLimitMoment hρ ht) hy

/-- **Weak convergence with the sharp support (issue #2114).**  For `2 ≤ ρ`, `0 ≤ γ` and ranks
`m k → ∞`, the empirical root distributions converge weakly to a probability measure `μ` with
moments `m_j` that lives on `[0, b(ρ)]` and charges every interval `(y, ∞)` with `y < b(ρ)`. -/
theorem IsQuadraticDifferentialOrbit.tendsto_rootMeasure_endpoint
    (hP : IsQuadraticDifferentialOrbit P ρ γ) (hρ : 2 ≤ ρ) (hγ : 0 ≤ γ)
    (ν : ℕ → ProbabilityMeasure ℝ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hν : ∀ k, (ν k : Measure ℝ) = scaledNegRootMeasure (P (m k)) (m k)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Icc 0 (quadraticOrbitEndpoint ρ))ᶜ = 0 ∧
      (∀ y < quadraticOrbitEndpoint ρ, 0 < (μ : Measure ℝ) (Ioi y)) ∧
      (∀ j : ℕ, ∫ y, y ^ j ∂(μ : Measure ℝ) = quadraticOrbitLimitMoment ρ j) ∧
      Tendsto ν atTop (𝓝 μ) := by
  obtain ⟨μ, -, hmom, hlim⟩ := hP.tendsto_rootMeasure hρ hγ ν hm hν
  exact ⟨μ, hP.limit_compl_Icc_endpoint hρ hγ ν hm hν hlim,
    fun _ hy => hP.limit_Ioi_pos hρ hγ ν hm hν hlim hy, hmom, hlim⟩

/-- **The moments grow like `b(ρ) ^ k` (issue #2114, §2).**  For `ρ ≥ 2`,
`m_k ^ (1 / k) → b(ρ)`.  The limit measure lives on `[0, b(ρ)]`, which gives `m_k ≤ b(ρ) ^ k`,
and it charges every `(y, ∞)` with `y < b(ρ)`, which gives `m_k ≥ y ^ k μ_ρ (y, ∞)`. -/
theorem tendsto_quadraticOrbitLimitMoment_rpow {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Tendsto (fun k : ℕ => quadraticOrbitLimitMoment ρ k ^ ((k : ℝ)⁻¹)) atTop
      (𝓝 (quadraticOrbitEndpoint ρ)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ[X], IsQuadraticDifferentialOrbit P ρ 0 :=
    ⟨fun n => (rhoGammaOperator ρ 0)^[n] 1, rfl, fun _ => Function.iterate_succ_apply' _ _ _⟩
  have hprob := fun k : ℕ => hP.isProbability_rootMeasure hρ le_rfl (Nat.succ_ne_zero k)
  obtain ⟨μ, hsupp, hcharge, hmom, -⟩ := hP.tendsto_rootMeasure_endpoint hρ le_rfl
    (fun k => ⟨scaledNegRootMeasure (P (k + 1)) (k + 1), hprob k⟩) (tendsto_add_atTop_nat 1)
    fun _ => rfl
  have hb := quadraticOrbitEndpoint_pos hρ
  set b := quadraticOrbitEndpoint ρ
  have hae : ∀ k : ℕ, ∀ᵐ x ∂(μ : Measure ℝ), ‖x ^ k‖ ≤ b ^ k := fun k =>
    ae_iff.2 (measure_mono_null (by
      intro x hx hx'
      refine hx ?_
      rw [norm_pow, Real.norm_of_nonneg hx'.1]
      exact pow_le_pow_left₀ hx'.1 hx'.2 k) hsupp)
  have hup : ∀ k : ℕ, quadraticOrbitLimitMoment ρ k ≤ b ^ k := fun k => by
    have h := norm_integral_le_of_norm_le_const (hae k)
    rw [probReal_univ, mul_one, hmom k, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hlow : ∀ (k : ℕ) {y : ℝ}, 0 ≤ y →
      y ^ k * (μ : Measure ℝ).real (Ioi y) ≤ quadraticOrbitLimitMoment ρ k := fun k y hy => by
    have hint : Integrable (fun x : ℝ => x ^ k) (μ : Measure ℝ) :=
      (integrable_const (b ^ k)).mono' (continuous_pow k).aestronglyMeasurable (hae k)
    have hnn : 0 ≤ᵐ[(μ : Measure ℝ)] fun x : ℝ => x ^ k :=
      ae_iff.2 (measure_mono_null (by
        intro x hx hx'
        exact hx (pow_nonneg hx'.1 k)) hsupp)
    have h := mul_meas_ge_le_integral_of_nonneg hnn hint (y ^ k)
    rw [hmom k] at h
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x (hx : y < x) =>
      pow_le_pow_left₀ hy hx.le k) (by positivity)) h
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt hl hb)
    have hy0 : 0 < y := (le_max_right l 0).trans_lt hy1
    have hc : 0 < (μ : Measure ℝ).real (Ioi y) :=
      ENNReal.toReal_pos (hcharge y hy2).ne' (measure_ne_top _ _)
    have hlim : Tendsto (fun k : ℕ => y * (μ : Measure ℝ).real (Ioi y) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 y) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := (Real.continuousAt_const_rpow hc.ne').tendsto.comp h1
      rw [Real.rpow_zero] at h2
      simpa using h2.const_mul y
    filter_upwards [hlim.eventually (lt_mem_nhds ((le_max_left l 0).trans_lt hy1)),
      eventually_ne_atTop 0] with k hk hk0
    refine hk.trans_le ?_
    calc y * (μ : Measure ℝ).real (Ioi y) ^ ((k : ℝ)⁻¹)
        = (y ^ k * (μ : Measure ℝ).real (Ioi y)) ^ ((k : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hc.le, Real.pow_rpow_inv_natCast hy0.le hk0]
      _ ≤ quadraticOrbitLimitMoment ρ k ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hlow k hy0.le) (by positivity)
  · filter_upwards [eventually_ne_atTop 0] with k hk0
    calc quadraticOrbitLimitMoment ρ k ^ ((k : ℝ)⁻¹) ≤ (b ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (quadraticOrbitLimitMoment_nonneg hρ k) (hup k) (by positivity)
      _ = b := Real.pow_rpow_inv_natCast hb.le hk0
      _ < u := hu

end RealRooted
