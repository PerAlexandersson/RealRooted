module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Complex.GrowthOrder
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import RealRooted.Mathlib.Analysis.Complex.Polynomial.RealRootsGrowth
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth and reciprocal root sums of Laguerre–Pólya limits

Every Laguerre–Pólya function satisfies a quadratic exponential growth bound and hence
has order at most two. The sharp bound at a real point is determined by the first two
derivatives there. The corresponding squared reciprocal root sums of polynomial
approximants converge to the negative second logarithmic derivative.

These are growth milestones for the converse Laguerre–Pólya characterization, tracked
in [RealRooted issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
Summability over the zeros of the limit and the canonical factorization remain separate.
-/

public section

noncomputable section

open Polynomial Complex

namespace RealRooted

open Filter Topology Asymptotics

/-- The value of a Laguerre–Pólya function at a real argument is real. -/
theorem IsLaguerrePolya.im_ofReal {f : ℂ → ℂ} (hf : IsLaguerrePolya f) (x : ℝ) :
    (f (x : ℂ)).im = 0 := by
  have h := congrArg Complex.im (hf.conj (x : ℂ))
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_im] at h
  linarith

/-- A Laguerre–Pólya function satisfies the sharp quadratic exponential estimate at every
real point where it is nonzero. -/
theorem IsLaguerrePolya.norm_add_le_exp {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    {x : ℝ} (hx : f (x : ℂ) ≠ 0) (z : ℂ) :
    ‖f ((x : ℂ) + z)‖ ≤ |(f (x : ℂ)).re| *
      Real.exp ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re * z.re +
        (((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
          (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re) * ‖z‖ ^ 2 / 2) := by
  have hxre : (f (x : ℂ)).re ≠ 0 := by
    intro h
    exact hx (Complex.ext h (hf.im_ofReal x))
  obtain ⟨p, hp, hlim⟩ := hf
  have h0 := tendstoLocallyUniformlyOn_univ.mpr hlim
  have h1 := h0.deriv
    (Eventually.of_forall fun n =>
      (Polynomial.differentiable ((p n).map Complex.ofRealHom)).differentiableOn)
    isOpen_univ
  have h2 := h1.deriv
    (Eventually.of_forall fun n =>
      (Polynomial.differentiable ((p n).map Complex.ofRealHom)).differentiableOn.deriv isOpen_univ)
    isOpen_univ
  have p0 := (Complex.continuous_re.tendsto _).comp (h0.tendsto_at (Set.mem_univ (x : ℂ)))
  have p1 := (Complex.continuous_re.tendsto _).comp (h1.tendsto_at (Set.mem_univ (x : ℂ)))
  have p2 := (Complex.continuous_re.tendsto _).comp (h2.tendsto_at (Set.mem_univ (x : ℂ)))
  have hslope := p1.div p0 hxre
  have hvariance := (hslope.pow 2).sub (p2.div p0 hxre)
  have hbound := p0.abs.mul
    ((Real.continuous_exp.tendsto _).comp
      ((hslope.mul_const z.re).add ((hvariance.mul_const (‖z‖ ^ 2)).div_const 2)))
  apply le_of_tendsto_of_tendsto
    (h0.tendsto_at (Set.mem_univ ((x : ℂ) + z))).norm hbound
  have hre (q : ℝ[X]) : ((q.map Complex.ofRealHom).eval (x : ℂ)).re = q.eval x := by
    rw [Polynomial.eval_map, show (x : ℂ) = Complex.ofRealHom x from rfl,
      Polynomial.eval₂_at_apply]
    rfl
  have hderiv (q : ℂ[X]) : _root_.deriv (fun w => q.eval w) = fun w => q.derivative.eval w :=
    funext fun _ => Polynomial.deriv q
  filter_upwards [p0.eventually_ne hxre] with n hn
  simp only [Pi.div_apply, Function.comp_apply, hderiv, Polynomial.derivative_map, hre] at hn ⊢
  have hs : (p n).Splits := (hp n).elim (fun h => h ▸ Polynomial.Splits.zero) id
  simpa only [Polynomial.aeval_def, Polynomial.eval_map,
    show Complex.ofRealHom = algebraMap ℝ ℂ from rfl] using hs.norm_aeval_add_le_exp hn z

/-- The approximating polynomials of a Laguerre–Pólya function may be chosen so that their
squared reciprocal root distances converge to the negative second logarithmic derivative.
In particular these sums are eventually bounded. This does not yet assert summability over
the zeros of the limiting entire function. -/
theorem IsLaguerrePolya.exists_tendsto_sum_inv_sq_sub_roots {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) {x : ℝ} (hx : f (x : ℂ) ≠ 0) :
    ∃ p : ℕ → ℝ[X], (∀ n, (p n).Splits) ∧
      TendstoLocallyUniformly (fun n (z : ℂ) => ((p n).map Complex.ofRealHom).eval z) f atTop ∧
      Tendsto (fun n => ((p n).roots.map (fun r => (x - r)⁻¹ ^ 2)).sum) atTop
        (𝓝 (((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
          (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re)) := by
  have hxre : (f (x : ℂ)).re ≠ 0 := by
    intro h
    exact hx (Complex.ext h (hf.im_ofReal x))
  obtain ⟨p, hp, hlim⟩ := hf
  have hs : ∀ n, (p n).Splits := fun n =>
    (hp n).elim (fun h => h ▸ Polynomial.Splits.zero) id
  refine ⟨p, hs, hlim, ?_⟩
  have h0 := tendstoLocallyUniformlyOn_univ.mpr hlim
  have h1 := h0.deriv
    (Eventually.of_forall fun n =>
      (Polynomial.differentiable ((p n).map Complex.ofRealHom)).differentiableOn)
    isOpen_univ
  have h2 := h1.deriv
    (Eventually.of_forall fun n =>
      (Polynomial.differentiable ((p n).map Complex.ofRealHom)).differentiableOn.deriv isOpen_univ)
    isOpen_univ
  have p0 := (Complex.continuous_re.tendsto _).comp (h0.tendsto_at (Set.mem_univ (x : ℂ)))
  have p1 := (Complex.continuous_re.tendsto _).comp (h1.tendsto_at (Set.mem_univ (x : ℂ)))
  have p2 := (Complex.continuous_re.tendsto _).comp (h2.tendsto_at (Set.mem_univ (x : ℂ)))
  have hvariance := ((p1.div p0 hxre).pow 2).sub (p2.div p0 hxre)
  apply hvariance.congr'
  have hre (q : ℝ[X]) : ((q.map Complex.ofRealHom).eval (x : ℂ)).re = q.eval x := by
    rw [Polynomial.eval_map, show (x : ℂ) = Complex.ofRealHom x from rfl,
      Polynomial.eval₂_at_apply]
    rfl
  have hderiv (q : ℂ[X]) : _root_.deriv (fun w => q.eval w) = fun w => q.derivative.eval w :=
    funext fun _ => Polynomial.deriv q
  filter_upwards [p0.eventually_ne hxre] with n hn
  simp only [Pi.div_apply, Function.comp_apply, hderiv, Polynomial.derivative_map, hre] at hn ⊢
  exact ((hs n).sum_inv_sq_sub_roots hn).symm

/-- A nonzero Laguerre–Pólya function is nonzero at some real point. -/
theorem IsLaguerrePolya.exists_pos_ne_zero_ofReal {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    (hne : f ≠ 0) : ∃ x : ℝ, 0 < x ∧ f (x : ℂ) ≠ 0 := by
  have ha := hf.analyticOnNhd
  have hpunct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
    rcases (ha 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact (hne (funext fun z =>
        ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ _) h (Set.mem_univ z))).elim
    · exact h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpunct
  obtain ⟨ε, hε, hball⟩ := hpunct
  refine ⟨ε / 2, half_pos hε, hball ?_ ?_⟩
  · simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  · simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero] using
      (half_pos hε).ne'

/-- Every Laguerre–Pólya function has a global quadratic exponential growth bound. -/
theorem IsLaguerrePolya.exists_norm_le_exp_sq {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ 2)) := by
  by_cases hzero : f = 0
  · refine ⟨1, one_pos, fun z => ?_⟩
    simpa only [hzero, Pi.zero_apply, norm_zero] using (Real.exp_pos (1 * (1 + ‖z‖ ^ 2))).le
  obtain ⟨x, _, hx⟩ := hf.exists_pos_ne_zero_ofReal hzero
  let s := (_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re
  let v := s ^ 2 - (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re
  let B := (|s| + |v|) * (2 + 2 * x ^ 2)
  have hB : 0 ≤ B := by positivity
  refine ⟨|(f (x : ℂ)).re| + B + 1, by positivity, fun z => ?_⟩
  have ht : ‖z - (x : ℂ)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * x ^ 2 := by
    have h := norm_sub_le z (x : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    nlinarith [sq_nonneg (‖z‖ - |x|), sq_abs x, norm_nonneg (z - (x : ℂ))]
  have hnorm : 1 + ‖z - (x : ℂ)‖ ^ 2 ≤ (2 + 2 * x ^ 2) * (1 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg x, sq_nonneg ‖z‖, mul_nonneg (sq_nonneg x) (sq_nonneg ‖z‖)]
  have hs : s * (z - (x : ℂ)).re ≤ |s| * (1 + ‖z - (x : ℂ)‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z - (x : ℂ)))
      (abs_nonneg s)
    have ht' : ‖z - (x : ℂ)‖ ≤ 1 + ‖z - (x : ℂ)‖ ^ 2 := by nlinarith [sq_nonneg (‖z - (x : ℂ)‖ - 1)]
    have habs : |s * (z - (x : ℂ)).re| ≤ |s| * ‖z - (x : ℂ)‖ := by
      rw [abs_mul]
      exact h
    exact (le_abs_self _).trans (habs.trans
      (mul_le_mul_of_nonneg_left ht' (abs_nonneg s)))
  have hv : v * ‖z - (x : ℂ)‖ ^ 2 / 2 ≤ |v| * (1 + ‖z - (x : ℂ)‖ ^ 2) := by
    nlinarith [mul_nonneg (abs_nonneg v) (sq_nonneg ‖z - (x : ℂ)‖),
      mul_le_mul_of_nonneg_right (le_abs_self v) (sq_nonneg ‖z - (x : ℂ)‖), abs_nonneg v]
  have hexp : s * (z - (x : ℂ)).re + v * ‖z - (x : ℂ)‖ ^ 2 / 2 ≤
      B * (1 + ‖z‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hnorm (add_nonneg (abs_nonneg s) (abs_nonneg v))
    dsimp only [B]
    nlinarith
  have h := hf.norm_add_le_exp hx (z - (x : ℂ))
  rw [add_sub_cancel] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    (abs_nonneg _)).trans ?_)
  calc
    |(f (x : ℂ)).re| * Real.exp (B * (1 + ‖z‖ ^ 2)) ≤
        Real.exp |(f (x : ℂ)).re| * Real.exp (B * (1 + ‖z‖ ^ 2)) := by
      gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ ≤ Real.exp ((|(f (x : ℂ)).re| + B + 1) * (1 + ‖z‖ ^ 2)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (abs_nonneg (f (x : ℂ)).re) (sq_nonneg ‖z‖), sq_nonneg ‖z‖]

/-- A Laguerre–Pólya function has growth order at most two. -/
theorem IsLaguerrePolya.orderLE {f : ℂ → ℂ} (hf : IsLaguerrePolya f) :
    TauCeti.OrderLE f 2 := by
  obtain ⟨C, _, hC⟩ := hf.exists_norm_le_exp_sq
  apply TauCeti.orderLE_def.mpr
  intro A hA
  have hbound : f =O[Bornology.cobounded ℂ] (fun z : ℂ => Real.exp (C * (1 + ‖z‖ ^ 2))) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => by
      simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hC z)
  refine hbound.trans ?_
  have h := (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) C hA).const_mul_left (Real.exp C)
  simpa only [Real.rpow_ofNat, Real.exp_add, mul_add, mul_one] using h

end RealRooted
