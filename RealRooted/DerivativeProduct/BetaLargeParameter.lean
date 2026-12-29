module

public import RealRooted.DerivativeProduct.BetaFinite
public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.RootLocation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import RealRooted.DerivativeProduct.LogPotentialComparison
import RealRooted.DerivativeProduct.BetaDegree
import RealRooted.DerivativeProduct.BetaDiameter
import RealRooted.DerivativeProduct.OrderedBellTransport
import RealRooted.Derivative.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Generalized diamond products with large parameters

This file formalizes the remaining finite estimates and the large-parameter theorem of the
unpublished root-distribution note in RealRooted issue #2370.

* **Bounds (4) and (5).** Put `r_k = (β)_k / k!`. For `0 < β ≤ 1` and `1 ≤ k ≤ n` we have
  `1 ≤ r_k / r_n ≤ n`, uniformly in `β`, even for `β` tending to zero arbitrarily fast. For
  `β ≥ 1` we have `r_k / r_n ≤ 1` and `log (r_n / r_1) ≤ n ψ ((β - 1) / n)` with
  `ψ(u) = (1 + u) log (1 + u) - u log u`, so that `r_k / r_n ≥ e ^ (-n ψ ((β - 1) / n))`. The
  integral comparison of the note is replaced by the mean value theorem on unit intervals.
* **Theorem 5.** For factors of prescribed degrees with roots in `[-1, 0]` and positive leading
  coefficients, `F_N = *_(β_N) f_i` and `H_N = ∏ f_i` satisfy `W₁(μ_(F_N), μ_(H_N)) → 0`,
  uniformly over the factors, as soon as `Q_N / (β_N N) → 0`, where `Q_N = ∑_(i<j) d_i d_j`.
  In particular `β_N / N → ∞` suffices. The proof bounds the evaluations and leading
  coefficients coefficientwise, `1 ≤ F_N(x) / H_N(x) ≤ exp (Q_N (1 + 1 / x) / β_N)` and
  `1 ≤ lc F_N / lc H_N ≤ exp (Q_N / β_N)`, and applies the logarithmic-potential comparison
  (Lemma 1, `tendsto_wassersteinEDist_of_tendsto_logPotential_sub`) along the filter of all
  admissible factor choices, which gives the uniformity.
-/

public section

noncomputable section

open Polynomial Set Filter Topology MeasureTheory Finset

namespace RealRooted

/-! ### The generalized geometric coefficient ratios: bounds (4) and (5) -/

private theorem geomRatio_succ (β : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (k + 1)).eval β / ((k + 1).factorial : ℝ) =
      (ascPochhammer ℝ k).eval β / (k.factorial : ℝ) * ((β + k) / (k + 1)) := by
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

private theorem geomRatio_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval β / (k.factorial : ℝ) :=
  div_pos (ascPochhammer_pos k β hβ) (by positivity)

private theorem geomRatio_one (β : ℝ) :
    (ascPochhammer ℝ 1).eval β / ((1 : ℕ).factorial : ℝ) = β := by
  simp

private theorem geomRatio_antitone {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) ≤
      (ascPochhammer ℝ k).eval β / (k.factorial : ℝ) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [geomRatio_succ]
    have h1 : (β + n) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h0 := geomRatio_pos hβ n
    calc _ ≤ (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 h0.le
      _ ≤ _ := by rw [mul_one]; exact ih

private theorem geomRatio_monotone {β : ℝ} (hβ : 1 ≤ β) {k n : ℕ} (hkn : k ≤ n) :
    (ascPochhammer ℝ k).eval β / (k.factorial : ℝ) ≤
      (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [geomRatio_succ]
    have h1 : 1 ≤ (β + n) / (n + 1) := (one_le_div (by positivity)).2 (by linarith)
    have h0 := geomRatio_pos (β := β) (by linarith) n
    calc _ ≤ (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * 1 := by rw [mul_one]; exact ih
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0.le

private theorem mul_geomRatio_mono {β : ℝ} (hβ : 0 < β) {k n : ℕ} (hkn : k ≤ n) :
    k * ((ascPochhammer ℝ k).eval β / (k.factorial : ℝ)) ≤
      n * ((ascPochhammer ℝ n).eval β / (n.factorial : ℝ)) := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [geomRatio_succ]
    have h0 := geomRatio_pos hβ n
    have he : ((n + 1 : ℕ) : ℝ) * ((ascPochhammer ℝ n).eval β / (n.factorial : ℝ) *
        ((β + n) / (n + 1))) = (ascPochhammer ℝ n).eval β / (n.factorial : ℝ) * (β + n) := by
      push_cast
      field_simp
    rw [he]
    nlinarith

/-- **Bound (4) of issue #2370.** With `r_k = (β)_k / k!`, for `0 < β ≤ 1` and `1 ≤ k ≤ n`,
`1 ≤ r_k / r_n ≤ n`. The bound is uniform in `β`, which may tend to zero arbitrarily fast. -/
theorem geometricCoeffRatio_bounds_of_le_one {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ (ascPochhammer ℝ k).eval β / k.factorial /
        ((ascPochhammer ℝ n).eval β / n.factorial) ∧
      (ascPochhammer ℝ k).eval β / k.factorial /
        ((ascPochhammer ℝ n).eval β / n.factorial) ≤ n := by
  have hn := geomRatio_pos hβ n
  have hk0 := geomRatio_pos hβ k
  refine ⟨(one_le_div hn).2 (geomRatio_antitone hβ hβ1 hkn), (div_le_iff₀ hn).2 ?_⟩
  have h := mul_geomRatio_mono hβ hkn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- The middle term of bound (4) of issue #2370: `r_1 / r_n = ∏_(j = 1)^(n - 1) (j + 1) / (β + j)`
with `r_k = (β)_k / k!`, so that `r_1 = β`. -/
theorem geometricCoeffRatio_one_div_eq_prod {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    β / ((ascPochhammer ℝ n).eval β / n.factorial) = ∏ j ∈ Ico 1 n, ((j : ℝ) + 1) / (β + j) := by
  induction n, hn using Nat.le_induction with
  | base => simp [hβ.ne']
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ← ih, geomRatio_succ]
    have h0 := geomRatio_pos hβ n
    have h1 : 0 < β + n := by positivity
    field_simp

/-- The entropy-type antiderivative `s ↦ (s + b) log (s + b) - s log s` of `log (1 + b / s)`. -/
private def geomPsi (b s : ℝ) : ℝ := (s + b) * Real.log (s + b) - s * Real.log s

private theorem log_one_add_div_le_geomPsi {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Real.log (1 + b / (t + 1)) ≤ geomPsi b (t + 1) - geomPsi b t := by
  have hcont : ContinuousOn (geomPsi b) (Icc t (t + 1)) := by
    have : Continuous (geomPsi b) :=
      (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
        Real.continuous_mul_log
    exact this.continuousOn
  have hderiv : ∀ s ∈ Ioo t (t + 1),
      HasDerivAt (geomPsi b) (Real.log (s + b) - Real.log s) s := by
    intro s hs
    have hs0 : 0 < s := ht.trans_lt hs.1
    have h1 := (Real.hasDerivAt_mul_log (by linarith : s + b ≠ 0)).comp s
      ((hasDerivAt_id s).add_const b)
    have h2 := Real.hasDerivAt_mul_log hs0.ne'
    have h3 : HasDerivAt (geomPsi b) ((Real.log (id s + b) + 1) * 1 - (Real.log s + 1)) s :=
      h1.sub h2
    convert h3 using 1
    simp
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (geomPsi b) _ (by linarith : t < t + 1)
    hcont hderiv
  rw [show t + 1 - t = 1 by ring, div_one] at hceq
  have hc0 : 0 < c := ht.trans_lt hc.1
  have hle : Real.log (1 + b / (t + 1)) ≤ Real.log (c + b) - Real.log c := by
    rw [← Real.log_div (by linarith) hc0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [show (c + b) / c = 1 + b / c by field_simp]
    gcongr
    exact hc.2.le
  linarith

private theorem log_geomRatio_div_le {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((ascPochhammer ℝ n).eval β / n.factorial / β) ≤
      geomPsi (β - 1) n - geomPsi (β - 1) 0 := by
  have hb : 0 ≤ β - 1 := by linarith
  have hβ0 : 0 < β := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    rw [geomRatio_one, div_self hβ0.ne', Real.log_one]
    have h := log_one_add_div_le_geomPsi hb (le_refl 0)
    have h0 : 0 ≤ Real.log (1 + (β - 1) / (0 + 1)) := Real.log_nonneg (by
      have : 0 ≤ (β - 1) / (0 + 1) := by positivity
      linarith)
    norm_num at h h0 ⊢
    linarith
  | succ n hn ih =>
    have h0 := geomRatio_pos hβ0 n
    have hβn : 0 < (β + n) / (n + 1) := by positivity
    rw [geomRatio_succ, mul_div_right_comm, Real.log_mul (by positivity) hβn.ne']
    have hstep := log_one_add_div_le_geomPsi hb (Nat.cast_nonneg n)
    have he : (β + n) / (n + 1) = 1 + (β - 1) / (n + 1) := by field_simp; ring
    rw [he]
    push_cast
    linarith

private theorem geomPsi_sub_eq {b : ℝ} (hb : 0 ≤ b) {n : ℝ} (hn : 0 < n) :
    geomPsi b n - geomPsi b 0 =
      n * ((1 + b / n) * Real.log (1 + b / n) - b / n * Real.log (b / n)) := by
  unfold geomPsi
  rw [zero_add, zero_mul, sub_zero]
  have h1 : 1 + b / n = (n + b) / n := by field_simp
  rw [h1, Real.log_div (by positivity) hn.ne']
  rcases hb.eq_or_lt with rfl | hb'
  · simp
  · rw [Real.log_div hb'.ne' hn.ne']
    field_simp
    ring

/-- **Bound (5) of issue #2370.** For `β ≥ 1` and `n ≥ 1`, with `r_k = (β)_k / k!` and
`r_1 = β`, `log (r_n / r_1) ≤ n ψ ((β - 1) / n)`, where `ψ(u) = (1 + u) log (1 + u) - u log u`. -/
theorem log_geometricCoeffRatio_le {β : ℝ} (hβ : 1 ≤ β) {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((ascPochhammer ℝ n).eval β / n.factorial / β) ≤
      n * ((1 + (β - 1) / n) * Real.log (1 + (β - 1) / n) -
        (β - 1) / n * Real.log ((β - 1) / n)) := by
  rw [← geomPsi_sub_eq (by linarith) (by exact_mod_cast hn : (0 : ℝ) < n)]
  exact log_geomRatio_div_le hβ hn

/-- **Bounds (5) of issue #2370, ratio form.** For `β ≥ 1` and `1 ≤ k ≤ n`, with
`r_k = (β)_k / k!` and `ψ(u) = (1 + u) log (1 + u) - u log u`,
`e ^ (-n ψ ((β - 1) / n)) ≤ r_k / r_n ≤ 1`. -/
theorem geometricCoeffRatio_bounds_of_one_le {β : ℝ} (hβ : 1 ≤ β) {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Real.exp (-(n * ((1 + (β - 1) / n) * Real.log (1 + (β - 1) / n) -
        (β - 1) / n * Real.log ((β - 1) / n)))) ≤
        (ascPochhammer ℝ k).eval β / k.factorial /
          ((ascPochhammer ℝ n).eval β / n.factorial) ∧
      (ascPochhammer ℝ k).eval β / k.factorial /
        ((ascPochhammer ℝ n).eval β / n.factorial) ≤ 1 := by
  have hβ0 : 0 < β := by linarith
  have hn := geomRatio_pos hβ0 n
  refine ⟨?_, (div_le_one hn).2 (geomRatio_monotone hβ hkn)⟩
  have h1k : β ≤ (ascPochhammer ℝ k).eval β / k.factorial := by
    have := geomRatio_monotone hβ hk
    rwa [geomRatio_one] at this
  calc _ ≤ Real.exp (-Real.log ((ascPochhammer ℝ n).eval β / n.factorial / β)) :=
        Real.exp_le_exp.2 (neg_le_neg (log_geometricCoeffRatio_le hβ (hk.trans hkn)))
    _ = β / ((ascPochhammer ℝ n).eval β / n.factorial) := by
        rw [Real.exp_neg, Real.exp_log (div_pos hn hβ0), inv_div]
    _ ≤ _ := div_le_div_of_nonneg_right h1k hn.le

/-- The exponent `ψ(u) = (1 + u) log (1 + u) - u log u` of bound (5) tends to `0` at `0`, which
turns (4) and (5) into the coefficientwise comparison (2) when `β_n = o(n)`. -/
theorem tendsto_geometricExponent_zero :
    Tendsto (fun u : ℝ => (1 + u) * Real.log (1 + u) - u * Real.log u) (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun u : ℝ => (1 + u) * Real.log (1 + u) - u * Real.log u :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      Real.continuous_mul_log
  simpa using hc.tendsto 0

/-! ### Evaluation and leading-coefficient bounds for large parameters -/

private theorem hasNonnegCoeffs_of_roots_nonpos {p : ℝ[X]} (hp : p.Splits)
    (hlc : 0 ≤ p.leadingCoeff) (hr : ∀ r ∈ p.roots, r ≤ 0) : HasNonnegCoeffs p := by
  have key : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) → HasNonnegCoeffs (s.map (X - C ·)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simpa using hasNonnegCoeffs_one
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine HasNonnegCoeffs.mul ?_ (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
      rw [sub_eq_add_neg, ← C_neg]
      exact hasNonnegCoeffs_X.add
        (hasNonnegCoeffs_C (by linarith [hs a (Multiset.mem_cons_self a s)]))
  rw [hp.eq_prod_roots]
  exact hasNonnegCoeffs_C_mul hlc (key _ hr)

private theorem hasNonnegCoeffs_of_isRealRootedIn {p : ℝ[X]}
    (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) (hlc : HasPosLeadingCoeff p) :
    HasNonnegCoeffs p :=
  hasNonnegCoeffs_of_roots_nonpos hp.splits (le_of_lt hlc) fun _ hr =>
    (hp.mem_of_mem_roots hr).2

private theorem hasNonnegCoeffs_iterate_derivative {p : ℝ[X]} (hp : HasNonnegCoeffs p) :
    ∀ k : ℕ, HasNonnegCoeffs (derivative^[k] p)
  | 0 => hp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hasNonnegCoeffs_iterate_derivative hp k).derivative

private theorem mul_eval_derivative_le {p : ℝ[X]} (hp : HasNonnegCoeffs p) {d : ℕ}
    (hd : p.natDegree ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    x * (derivative p).eval x ≤ d * p.eval x := by
  have hq : HasNonnegCoeffs (C (d : ℝ) * p - X * derivative p) := by
    intro n
    rcases n with _ | n
    · simp only [coeff_sub, coeff_C_mul, coeff_X_mul_zero, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hp 0)
    · rw [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
      by_cases hn : n + 1 ≤ d
      · have h : ((n : ℝ) + 1) ≤ d := by exact_mod_cast hn
        nlinarith [hp (n + 1)]
      · rw [coeff_eq_zero_of_natDegree_lt (by lia)]
        simp
  have := hq.eval_nonneg hx
  simp only [eval_sub, eval_mul, eval_C, eval_X] at this
  linarith

private theorem pow_mul_eval_iterate_derivative_le {d : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ∀ (k : ℕ) (p : ℝ[X]), HasNonnegCoeffs p → p.natDegree ≤ d →
      x ^ k * (derivative^[k] p).eval x ≤ (d : ℝ) ^ k * p.eval x
  | 0, p, _, _ => by simp
  | k + 1, p, hp, hd => by
    rw [Function.iterate_succ_apply]
    have ih := pow_mul_eval_iterate_derivative_le (d := d) hx k (derivative p) hp.derivative
      ((natDegree_derivative_le p).trans (by lia))
    have h1 := mul_eval_derivative_le hp hd hx
    calc x ^ (k + 1) * (derivative^[k] (derivative p)).eval x =
          x * (x ^ k * (derivative^[k] (derivative p)).eval x) := by ring
      _ ≤ x * ((d : ℝ) ^ k * (derivative p).eval x) := mul_le_mul_of_nonneg_left ih hx
      _ = (d : ℝ) ^ k * (x * (derivative p).eval x) := by ring
      _ ≤ (d : ℝ) ^ k * (d * p.eval x) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring

private theorem pow_le_ascPochhammer_eval {β : ℝ} (hβ : 0 < β) :
    ∀ k : ℕ, β ^ k ≤ (ascPochhammer ℝ k).eval β
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_eval, pow_succ]
    exact mul_le_mul (pow_le_ascPochhammer_eval hβ k)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hβ.le (ascPochhammer_pos k β hβ).le

private theorem betaCoeff_le {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    betaCoeff β k ≤ 1 / (k.factorial * β ^ k) := by
  unfold betaCoeff
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_ascPochhammer_eval hβ k) (by positivity))

private theorem hasNonnegCoeffs_betaProduct {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]}
    (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (betaProduct β f g) := by
  unfold betaProduct derivProduct
  refine hasNonnegCoeffs_finsetSum _ _ fun k _ => ?_
  exact (((hasNonnegCoeffs_C (betaCoeff_nonneg hβ k)).mul
    ((hasNonnegCoeffs_X.mul (hasNonnegCoeffs_X.add hasNonnegCoeffs_one)).pow k)).mul
    (hasNonnegCoeffs_iterate_derivative hf k)).mul (hasNonnegCoeffs_iterate_derivative hg k)

/-- The binary evaluation bound of Theorem 5 of issue #2370: for nonnegative coefficients,
degrees at most `m` and `d`, and `x > 0`,
`f(x) g(x) ≤ (f *_β g)(x) ≤ f(x) g(x) exp (m d (1 + 1 / x) / β)`. -/
private theorem eval_betaProduct_le {β : ℝ} (hβ : 0 < β) {f g : ℝ[X]} (hf : HasNonnegCoeffs f)
    (hg : HasNonnegCoeffs g) {m d : ℕ} (hm : f.natDegree ≤ m) (hd : g.natDegree ≤ d) {x : ℝ}
    (hx : 0 < x) :
    f.eval x * g.eval x ≤ (betaProduct β f g).eval x ∧
      (betaProduct β f g).eval x ≤ f.eval x * g.eval x * Real.exp (m * d * (1 + 1 / x) / β) := by
  set t : ℕ → ℝ := fun k => betaCoeff β k * (x * (x + 1)) ^ k *
    (derivative^[k] f).eval x * (derivative^[k] g).eval x with ht
  have heval : (betaProduct β f g).eval x = ∑ k ∈ range (f.natDegree + 1), t k := by
    simp [betaProduct, derivProduct, eval_finsetSum, ht]
  have hF k := (hasNonnegCoeffs_iterate_derivative hf k).eval_nonneg hx.le
  have hG k := (hasNonnegCoeffs_iterate_derivative hg k).eval_nonneg hx.le
  have hfx := hf.eval_nonneg hx.le
  have hgx := hg.eval_nonneg hx.le
  have ht0 k : 0 ≤ t k :=
    mul_nonneg (mul_nonneg (mul_nonneg (betaCoeff_nonneg hβ k) (by positivity)) (hF k)) (hG k)
  rw [heval]
  constructor
  · have h0 := Finset.single_le_sum (fun k _ => ht0 k)
      (Finset.mem_range.2 (Nat.succ_pos f.natDegree))
    simpa [ht] using h0
  · set c : ℝ := m * d * (1 + 1 / x) / β with hc
    have hc0 : 0 ≤ c := by positivity
    have hterm k : t k ≤ f.eval x * g.eval x * (c ^ k / k.factorial) := by
      have hFk := pow_mul_eval_iterate_derivative_le hx.le k f hf hm
      have hGk := pow_mul_eval_iterate_derivative_le hx.le k g hg hd
      have hx0 : x ≠ 0 := hx.ne'
      have hxk : (x * (x + 1)) ^ k = ((x + 1) / x) ^ k * x ^ k * x ^ k := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
      have hsplit : t k = betaCoeff β k * ((x + 1) / x) ^ k *
          ((x ^ k * (derivative^[k] f).eval x) * (x ^ k * (derivative^[k] g).eval x)) := by
        simp only [ht]
        rw [hxk]
        ring
      rw [hsplit]
      have hA : betaCoeff β k * ((x + 1) / x) ^ k ≤
          1 / (k.factorial * β ^ k) * ((x + 1) / x) ^ k :=
        mul_le_mul_of_nonneg_right (betaCoeff_le hβ k) (by positivity)
      have hB : (x ^ k * (derivative^[k] f).eval x) * (x ^ k * (derivative^[k] g).eval x) ≤
          ((m : ℝ) ^ k * f.eval x) * ((d : ℝ) ^ k * g.eval x) :=
        mul_le_mul hFk hGk (mul_nonneg (by positivity) (hG k)) (mul_nonneg (by positivity) hfx)
      calc _ ≤ 1 / (k.factorial * β ^ k) * ((x + 1) / x) ^ k *
            (((m : ℝ) ^ k * f.eval x) * ((d : ℝ) ^ k * g.eval x)) :=
            mul_le_mul hA hB (mul_nonneg (mul_nonneg (by positivity) (hF k))
              (mul_nonneg (by positivity) (hG k))) (by positivity)
        _ = _ := by
            rw [hc, show (1 : ℝ) + 1 / x = (x + 1) / x by field_simp]
            simp only [div_pow, mul_pow]
            ring
    calc ∑ k ∈ range (f.natDegree + 1), t k
        ≤ ∑ k ∈ range (f.natDegree + 1), f.eval x * g.eval x * (c ^ k / k.factorial) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = f.eval x * g.eval x * ∑ k ∈ range (f.natDegree + 1), c ^ k / k.factorial := by
          rw [Finset.mul_sum]
      _ ≤ f.eval x * g.eval x * Real.exp c :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hc0 _) (mul_nonneg hfx hgx)

private theorem cast_sum_natDegree (fs : List ℝ[X]) :
    (((fs.map natDegree).sum : ℕ) : ℝ) = (fs.map fun g => (g.natDegree : ℝ)).sum := by
  simp [Nat.cast_list_sum, Function.comp_def]

/-- Iterated evaluation bound: `∏ f_i(x) ≤ F(x) ≤ ∏ f_i(x) exp (Q (1 + 1 / x) / β)`. -/
private theorem eval_betaProductList_le {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 < x) :
    ∀ fs : List ℝ[X], (∀ f ∈ fs, HasNonnegCoeffs f) →
      HasNonnegCoeffs (betaProductList β fs) ∧
      (betaProductList β fs).natDegree ≤ (fs.map natDegree).sum ∧
      fs.prod.eval x ≤ (betaProductList β fs).eval x ∧
      (betaProductList β fs).eval x ≤
        fs.prod.eval x * Real.exp (degreePairSum fs * (1 + 1 / x) / β)
  | [], _ => by simp [betaProductList, degreePairSum, hasNonnegCoeffs_one]
  | f :: fs, hf => by
    obtain ⟨hF, hdeg, hlo, hhi⟩ := eval_betaProductList_le hβ hx fs fun g hg =>
      hf g (List.mem_cons_of_mem f hg)
    have hf0 := hf f (by simp)
    obtain ⟨hb1, hb2⟩ := eval_betaProduct_le hβ hf0 hF le_rfl hdeg hx
    have hfx := hf0.eval_nonneg hx.le
    rw [cast_sum_natDegree] at hb2
    refine ⟨hasNonnegCoeffs_betaProduct hβ hf0 hF, ?_, ?_, ?_⟩
    · simp only [betaProductList, List.map_cons, List.sum_cons]
      exact (natDegree_derivProduct_le natDegree_X_mul_X_add_one_le f _).trans (by lia)
    · simp only [betaProductList, List.prod_cons, eval_mul]
      exact (mul_le_mul_of_nonneg_left hlo hfx).trans hb1
    · simp only [betaProductList, List.prod_cons, eval_mul, degreePairSum]
      refine hb2.trans ?_
      calc f.eval x * (betaProductList β fs).eval x *
            Real.exp (f.natDegree * (fs.map fun g => (g.natDegree : ℝ)).sum * (1 + 1 / x) / β)
          ≤ f.eval x * (fs.prod.eval x * Real.exp (degreePairSum fs * (1 + 1 / x) / β)) *
            Real.exp (f.natDegree * (fs.map fun g => (g.natDegree : ℝ)).sum * (1 + 1 / x) / β) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hfx) (Real.exp_pos _).le
        _ = _ := by
            rw [add_mul, add_div, Real.exp_add]
            ring

private theorem derivProductLeadingFactor_le {β : ℝ} (hβ : 0 < β) (m d : ℕ) :
    derivProductLeadingFactor 1 (betaCoeff β) m d ≤ Real.exp (m * d / β) := by
  unfold derivProductLeadingFactor
  have hterm : ∀ k ∈ range (m + 1), betaCoeff β k * 1 ^ k *
      ((m.descFactorial k : ℝ) * (d.descFactorial k : ℝ)) ≤ (m * d / β) ^ k / k.factorial := by
    intro k _
    have hm : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    have hd : (d.descFactorial k : ℝ) ≤ (d : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow d k
    rw [one_pow, mul_one]
    calc betaCoeff β k * ((m.descFactorial k : ℝ) * (d.descFactorial k : ℝ))
        ≤ 1 / (k.factorial * β ^ k) * ((m : ℝ) ^ k * (d : ℝ) ^ k) :=
          mul_le_mul (betaCoeff_le hβ k) (mul_le_mul hm hd (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by
          simp only [div_pow, mul_pow]
          ring
  exact (Finset.sum_le_sum hterm).trans (Real.sum_le_exp_of_nonneg (by positivity) _)

/-- Iterated leading-coefficient bound: `lc H ≤ lc F ≤ lc H exp (Q / β)`. -/
private theorem leadingCoeff_betaProductList_le {β : ℝ} (hβ : 0 < β) :
    ∀ fs : List ℝ[X], (∀ f ∈ fs, HasPosLeadingCoeff f) →
      0 < fs.prod.leadingCoeff ∧ fs.prod.leadingCoeff ≤ (betaProductList β fs).leadingCoeff ∧
      (betaProductList β fs).leadingCoeff ≤
        fs.prod.leadingCoeff * Real.exp (degreePairSum fs / β)
  | [], _ => by simp [betaProductList, degreePairSum]
  | f :: fs, hf => by
    have hft : ∀ g ∈ fs, HasPosLeadingCoeff g := fun g hg => hf g (List.mem_cons_of_mem f hg)
    obtain ⟨hH, hlo, hhi⟩ := leadingCoeff_betaProductList_le hβ fs hft
    have hf0 : 0 < f.leadingCoeff := hf f (by simp)
    have hF0 := betaProductList_ne_zero hβ fun g hg => (hft g hg).ne_zero
    have hL := leadingCoeff_derivProduct natDegree_X_mul_X_add_one_le
      (by rw [coeff_two_X_mul_X_add_one]; exact zero_le_one) (betaCoeff_zero β)
      (betaCoeff_nonneg hβ) (hf f (by simp)).ne_zero hF0
    rw [coeff_two_X_mul_X_add_one,
      natDegree_betaProductList hβ fun g hg => (hft g hg).ne_zero] at hL
    have hL1 := one_le_derivProductLeadingFactor zero_le_one (betaCoeff_zero β)
      (betaCoeff_nonneg hβ) f.natDegree (fs.map natDegree).sum
    have hL2 := derivProductLeadingFactor_le hβ f.natDegree (fs.map natDegree).sum
    rw [cast_sum_natDegree] at hL2
    have hFpos : 0 < (betaProductList β fs).leadingCoeff := hH.trans_le hlo
    simp only [betaProductList, List.prod_cons, leadingCoeff_mul, degreePairSum]
    change 0 < f.leadingCoeff * fs.prod.leadingCoeff ∧
      f.leadingCoeff * fs.prod.leadingCoeff ≤
        (derivProduct (X * (X + 1)) (betaCoeff β) f (betaProductList β fs)).leadingCoeff ∧
      (derivProduct (X * (X + 1)) (betaCoeff β) f (betaProductList β fs)).leadingCoeff ≤
        f.leadingCoeff * fs.prod.leadingCoeff *
          Real.exp ((f.natDegree * (fs.map fun g => (g.natDegree : ℝ)).sum +
            degreePairSum fs) / β)
    rw [hL]
    refine ⟨mul_pos hf0 hH, ?_, ?_⟩
    · calc f.leadingCoeff * fs.prod.leadingCoeff
          ≤ f.leadingCoeff * (betaProductList β fs).leadingCoeff :=
            mul_le_mul_of_nonneg_left hlo hf0.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hL1
    · calc _ ≤ f.leadingCoeff * (fs.prod.leadingCoeff * Real.exp (degreePairSum fs / β)) *
            Real.exp (f.natDegree * (fs.map fun g => (g.natDegree : ℝ)).sum / β) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hhi hf0.le) hL2 (by linarith)
              (by positivity)
        _ = _ := by
            rw [add_div, Real.exp_add]
            ring

private theorem degreePairSum_nonneg : ∀ fs : List ℝ[X], 0 ≤ degreePairSum fs
  | [] => le_refl 0
  | f :: fs => by
    simp only [degreePairSum]
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (List.sum_nonneg fun a ha => ?_))
      (degreePairSum_nonneg fs)
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 ha
    exact Nat.cast_nonneg _

/-- The logarithmic-potential estimate (13) of issue #2370, for one admissible factor list. -/
private theorem abs_logPotential_sub_le {β : ℝ} (hβ : 0 < β) {fs : List ℝ[X]}
    (hf : ∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : ∀ f ∈ fs, HasPosLeadingCoeff f)
    (hN : (fs.map natDegree).sum ≠ 0) {x : ℝ} (hx : 0 < x) :
    |∫ r, Real.log (x - r) ∂(empiricalRootLaw (betaProductList β fs) : Measure ℝ) -
      ∫ r, Real.log (x - r) ∂(empiricalRootLaw fs.prod : Measure ℝ)| ≤
      degreePairSum fs * (1 + 1 / x) / (β * (fs.map natDegree).sum) := by
  have hF := isRealRootedIn_betaProductList hβ hf
  have hH : IsRealRootedIn (Icc (-1 : ℝ) 0) fs.prod := by
    have := IsRealRootedIn.multiset_prod (S := Icc (-1 : ℝ) 0) (m := (fs : Multiset ℝ[X]))
      (by simpa using hf)
    simpa using this
  have hdF : (betaProductList β fs).natDegree = (fs.map natDegree).sum :=
    natDegree_betaProductList hβ fun f hm => (hf f hm).ne_zero
  have hdH : fs.prod.natDegree = (fs.map natDegree).sum := by
    rw [← Multiset.prod_coe, natDegree_multiset_prod _ fun h => (hf 0 (by simpa using h)).ne_zero
      rfl]
    simp
  obtain ⟨hlcH, hlc1, hlc2⟩ := leadingCoeff_betaProductList_le hβ fs hpos
  obtain ⟨-, -, hev1, hev2⟩ := eval_betaProductList_le hβ hx fs fun f hm =>
    hasNonnegCoeffs_of_isRealRootedIn (hf f hm) (hpos f hm)
  have hlcF : 0 < (betaProductList β fs).leadingCoeff := hlcH.trans_le hlc1
  have hlt (p : ℝ[X]) (hp : IsRealRootedIn (Icc (-1 : ℝ) 0) p) : ∀ r ∈ p.roots, r < x :=
    fun r hr => by linarith [(hp.mem_of_mem_roots hr).2]
  have hHx := eval_pos_of_roots_lt hH.splits hlcH (hlt _ hH)
  rw [coe_empiricalRootLaw hF.splits (hdF ▸ hN), coe_empiricalRootLaw hH.splits (hdH ▸ hN),
    integral_log_empiricalRootMeasure hF.splits hlcF (hlt _ hF),
    integral_log_empiricalRootMeasure hH.splits hlcH (hlt _ hH), hdF, hdH]
  have hN0 : (0 : ℝ) < (fs.map natDegree).sum := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hQ := degreePairSum_nonneg fs
  have hx1 : 1 ≤ 1 + 1 / x := by
    have : 0 ≤ 1 / x := by positivity
    linarith
  have hA1 : Real.log (fs.prod.eval x) ≤ Real.log ((betaProductList β fs).eval x) :=
    Real.log_le_log hHx hev1
  have hA2 : Real.log ((betaProductList β fs).eval x) ≤
      Real.log (fs.prod.eval x) + degreePairSum fs * (1 + 1 / x) / β := by
    have := Real.log_le_log (lt_of_lt_of_le hHx hev1) hev2
    rwa [Real.log_mul hHx.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hB1 : Real.log fs.prod.leadingCoeff ≤ Real.log (betaProductList β fs).leadingCoeff :=
    Real.log_le_log hlcH hlc1
  have hB2 : Real.log (betaProductList β fs).leadingCoeff ≤
      Real.log fs.prod.leadingCoeff + degreePairSum fs / β := by
    have := Real.log_le_log hlcF hlc2
    rwa [Real.log_mul hlcH.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hcQ : degreePairSum fs / β ≤ degreePairSum fs * (1 + 1 / x) / β :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hQ hx1) hβ.le
  have habs : |Real.log ((betaProductList β fs).eval x) -
      Real.log (betaProductList β fs).leadingCoeff -
      (Real.log (fs.prod.eval x) - Real.log fs.prod.leadingCoeff)| ≤
      degreePairSum fs * (1 + 1 / x) / β := by
    rw [abs_le]
    constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hN0, ← div_div]
  exact div_le_div_of_nonneg_right habs hN0.le

private theorem empiricalRootMeasure_eq_zero {p : ℝ[X]} (hp : p.natDegree = 0) :
    empiricalRootMeasure p = 0 := by
  rw [empiricalRootMeasure, rootCountingMeasure, eq_C_of_natDegree_eq_zero hp, roots_C]
  simp

/-- **Theorem 5 of issue #2370.** Let `β_N > 0` and let `ds N` be prescribed degree lists with
total degree `N` and pair sum `Q_N = (N ^ 2 - ∑ d_i ^ 2) / 2 = ∑_(i<j) d_i d_j`. If
`Q_N / (β_N N) → 0`, then the generalized products `F_N = *_(β_N) f_i` and the ordinary products
`H_N = ∏ f_i` of factors with roots in `[-1, 0]` and positive leading coefficients have
empirical root measures at Wasserstein distance tending to zero, uniformly over the factors. -/
theorem tendsto_uniform_wasserstein_betaProductList_prod {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n)
    (hQ : Tendsto (fun n => (((ds n).sum : ℝ) ^ 2 - ((ds n).map fun d : ℕ => (d : ℝ) ^ 2).sum) /
      (2 * β n * (ds n).sum)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ fs : List ℝ[X], fs.map natDegree = ds n →
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) → (∀ f ∈ fs, HasPosLeadingCoeff f) →
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList (β n) fs))
        (empiricalRootMeasure fs.prod)).toReal < ε := by
  intro ε hε
  let ι := {p : ℕ × List ℝ[X] // p.2.map natDegree = ds p.1 ∧
    (∀ f ∈ p.2, IsRealRootedIn (Icc (-1 : ℝ) 0) f) ∧ (∀ f ∈ p.2, HasPosLeadingCoeff f) ∧
    (ds p.1).sum ≠ 0}
  let l : Filter ι := comap (fun p => p.1.1) atTop
  have hpair (p : ι) : degreePairSum p.1.2 = (((ds p.1.1).sum : ℝ) ^ 2 -
      ((ds p.1.1).map fun d : ℕ => (d : ℝ) ^ 2).sum) / 2 := by
    have h := two_mul_degreePairSum p.1.2
    have h2 : (p.1.2.map fun f => (f.natDegree : ℝ) ^ 2) =
        (ds p.1.1).map fun d : ℕ => (d : ℝ) ^ 2 := by
      rw [← p.2.1, List.map_map]
      rfl
    rw [p.2.1, h2] at h
    linarith
  have hmem (p : ι) := p.2.2.1
  have hdeg (p : ι) : (betaProductList (β p.1.1) p.1.2).natDegree ≠ 0 := by
    rw [natDegree_betaProductList (hβ _) fun f hm => (hmem p f hm).ne_zero, p.2.1]
    exact p.2.2.2.2
  have hH (p : ι) : IsRealRootedIn (Icc (-1 : ℝ) 0) p.1.2.prod := by
    have := IsRealRootedIn.multiset_prod (S := Icc (-1 : ℝ) 0) (m := (p.1.2 : Multiset ℝ[X]))
      (by simpa using hmem p)
    simpa using this
  have hHdeg (p : ι) : p.1.2.prod.natDegree ≠ 0 := by
    rw [← Multiset.prod_coe, natDegree_multiset_prod _ fun h =>
      (hmem p 0 (by simpa using h)).ne_zero rfl]
    simpa [p.2.1] using p.2.2.2.2
  have hW := tendsto_wassersteinEDist_of_tendsto_logPotential_sub (l := l) (R := 1)
    (μ := fun p : ι => empiricalRootLaw (betaProductList (β p.1.1) p.1.2))
    (ν := fun p : ι => empiricalRootLaw p.1.2.prod)
    (fun p => ae_mem_empiricalRootLaw measurableSet_Icc
      (isRealRootedIn_betaProductList (hβ _) (hmem p)) (hdeg p))
    (fun p => ae_mem_empiricalRootLaw measurableSet_Icc (hH p) (hHdeg p)) fun x hx => by
      have hb := ((hQ.const_mul (1 + 1 / x)).comp (tendsto_comap (f := fun p : ι => p.1.1)))
      rw [mul_zero] at hb
      refine squeeze_zero_norm (fun p => ?_) hb
      rw [Real.norm_eq_abs]
      refine (abs_logPotential_sub_le (hβ _) (hmem p) p.2.2.2.1 (by rw [p.2.1]; exact p.2.2.2.2)
        hx).trans (le_of_eq ?_)
      rw [hpair p, p.2.1]
      simp only [Function.comp_apply]
      ring
  have hev := Filter.eventually_comap.1 (hW.eventually (gt_mem_nhds hε))
  filter_upwards [hev] with n hn fs hfd hf hpos
  by_cases hN : (ds n).sum = 0
  · have hFd : (betaProductList (β n) fs).natDegree = 0 := by
      rw [natDegree_betaProductList (hβ n) fun f hm => (hf f hm).ne_zero, hfd, hN]
    have hHd : fs.prod.natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_list_prod_le fs).trans (by rw [hfd, hN]))
    rw [empiricalRootMeasure_eq_zero hFd, empiricalRootMeasure_eq_zero hHd,
      TauCeti.wassersteinEDist_self]
    simpa using hε
  · have h := hn ⟨(n, fs), hfd, hf, hpos, hN⟩ rfl
    simp only at h
    rwa [coe_empiricalRootLaw (isRealRootedIn_betaProductList (hβ n) hf).splits
      (hdeg ⟨(n, fs), hfd, hf, hpos, hN⟩),
      coe_empiricalRootLaw (hH ⟨(n, fs), hfd, hf, hpos, hN⟩).splits
      (hHdeg ⟨(n, fs), hfd, hf, hpos, hN⟩)] at h

private theorem degree_square_sum_le (ds : List ℕ) :
    0 ≤ (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ∧
      (ds.map fun d : ℕ => (d : ℝ) ^ 2).sum ≤ (ds.sum : ℝ) ^ 2 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hs : (0 : ℝ) ≤ ds.sum := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    constructor <;> nlinarith [ih.1, ih.2]

/-- **Theorem 5 of issue #2370, sufficient condition.** If `β_N / N → ∞`, then the generalized
products and the ordinary products of admissible factors have empirical root measures at
Wasserstein distance tending to zero, uniformly over the factors, with no restriction on the
largest degree. -/
theorem tendsto_uniform_wasserstein_betaProductList_prod_of_div {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hb : Tendsto (fun n => β n / (ds n).sum) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ fs : List ℝ[X], fs.map natDegree = ds n →
      (∀ f ∈ fs, IsRealRootedIn (Icc (-1 : ℝ) 0) f) → (∀ f ∈ fs, HasPosLeadingCoeff f) →
      (TauCeti.wassersteinEDist 1 (empiricalRootMeasure (betaProductList (β n) fs))
        (empiricalRootMeasure fs.prod)).toReal < ε := by
  refine tendsto_uniform_wasserstein_betaProductList_prod hβ ?_
  have hinv := (hb.inv_tendsto_atTop).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at hinv
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hinv
  · have h := degree_square_sum_le (ds n)
    have := hβ n
    exact div_nonneg (by linarith) (by positivity)
  · have h := degree_square_sum_le (ds n)
    have hβn := hβ n
    rcases eq_or_lt_of_le (Nat.cast_nonneg (ds n).sum : (0 : ℝ) ≤ (ds n).sum) with hN | hN
    · simp only [Pi.inv_apply]
      rw [← hN]
      simp
    · rw [Pi.inv_apply, inv_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) / 2 * ((ds n).sum / β n) * (2 * β n * (ds n).sum) =
          ((ds n).sum : ℝ) ^ 2 := by
        field_simp
      nlinarith

/-- **Theorem 5 of issue #2370, pooled input measure.** Under the hypothesis of Theorem 5, and
with eventually positive total degrees, the generalized products of an array of admissible
factors have exactly the same weak limits of empirical root laws as the ordinary products, whose
root measure is the pooled input measure `∑_i (d_i / N) μ_(f_i)`. -/
theorem tendsto_empiricalRootLaw_betaProductList_iff_prod {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n)
    (hQ : Tendsto (fun n => (((ds n).sum : ℝ) ^ 2 - ((ds n).map fun d : ℕ => (d : ℝ) ^ 2).sum) /
      (2 * β n * (ds n).sum)) atTop (𝓝 0))
    (hN : ∀ᶠ n in atTop, (ds n).sum ≠ 0) {fs : ℕ → List ℝ[X]}
    (hfd : ∀ n, (fs n).map natDegree = ds n)
    (hf : ∀ n, ∀ f ∈ fs n, IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hpos : ∀ n, ∀ f ∈ fs n, HasPosLeadingCoeff f) {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun n => empiricalRootLaw (betaProductList (β n) (fs n))) atTop (𝓝 μ) ↔
      Tendsto (fun n => empiricalRootLaw (fs n).prod) atTop (𝓝 μ) := by
  have hF n := isRealRootedIn_betaProductList (hβ n) (hf n)
  have hH n : IsRealRootedIn (Icc (-1 : ℝ) 0) (fs n).prod := by
    have := IsRealRootedIn.multiset_prod (S := Icc (-1 : ℝ) 0) (m := (fs n : Multiset ℝ[X]))
      (by simpa using hf n)
    simpa using this
  have hdF n : (betaProductList (β n) (fs n)).natDegree = (ds n).sum := by
    rw [natDegree_betaProductList (hβ n) fun f hm => (hf n f hm).ne_zero, hfd]
  have hdH n : (fs n).prod.natDegree = (ds n).sum := by
    rw [← Multiset.prod_coe, natDegree_multiset_prod _ fun h =>
      (hf n 0 (by simpa using h)).ne_zero rfl]
    simp [hfd n]
  refine tendsto_empiricalRootLaw_iff_of_rootDistance (fun n => (hF n).splits)
    (fun n => (hH n).splits) (fun n => (hdF n).trans (hdH n).symm)
    (hN.mono fun n hn => by rwa [hdF]) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [tendsto_uniform_wasserstein_betaProductList_prod hβ hQ ε hε, hN] with n h1 hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (rootDistance_nonneg _ _)
    (Nat.cast_nonneg _)), ← wassersteinEDist_empiricalRootMeasure_toReal (hF n).splits
    (hH n).splits ((hdF n).trans (hdH n).symm) (by rwa [hdF])]
  exact h1 (fs n) (hfd n) (hf n) (hpos n)

end RealRooted
