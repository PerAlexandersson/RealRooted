module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.Calculus.Deriv.Basic
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.ZeroRemoval
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Growth
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Inequality
import RealRooted.Mathlib.Analysis.Complex.Polynomial.RealRootsGrowth
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Meromorphic.Divisor
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Zeros
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reciprocal square sums over Laguerre–Pólya zeros

Finite real zero factors can be removed within the Laguerre–Pólya class.
Laguerre's inequality for the remaining function bounds their reciprocal
square sum by the negative second logarithmic derivative of the original.
The multiplicities are the analytic orders of the limiting function, rather
than those of its polynomial approximants.

This is a summability milestone for the product converse in
[issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
-/

public section

noncomputable section

open Polynomial Complex Filter Topology

namespace RealRooted

/-- The negative second logarithmic derivative is additive under multiplication. -/
private theorem log_curvature_mul {f g : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hg : IsLaguerrePolya g) (x : ℝ)
    (hfx : (f (x : ℂ)).re ≠ 0) (hgx : (g (x : ℂ)).re ≠ 0) :
    ((_root_.deriv (f * g) (x : ℂ)).re / ((f * g) (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv (f * g)) (x : ℂ)).re / ((f * g) (x : ℂ)).re =
      (((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re) +
      (((_root_.deriv g (x : ℂ)).re / (g (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv g) (x : ℂ)).re / (g (x : ℂ)).re) := by
  have hD : _root_.deriv (f * g) =
      fun z => _root_.deriv f z * g z + f z * _root_.deriv g z :=
    funext fun z => deriv_mul (hf.differentiable z) (hg.differentiable z)
  have hDD := (((hf.deriv.differentiable (x : ℂ)).hasDerivAt.mul
    (hg.differentiable (x : ℂ)).hasDerivAt).add
    ((hf.differentiable (x : ℂ)).hasDerivAt.mul
      (hg.deriv.differentiable (x : ℂ)).hasDerivAt)).deriv
  change _root_.deriv (fun z => _root_.deriv f z * g z + f z * _root_.deriv g z)
    (x : ℂ) = _ at hDD
  rw [hD, hDD]
  simp only [Pi.mul_apply, mul_re, add_re, hf.im_ofReal x, hg.im_ofReal x,
    hf.deriv.im_ofReal x, hg.deriv.im_ofReal x, zero_mul, mul_zero, sub_zero]
  field_simp [hfx, hgx]
  ring

/-- Laguerre's inequality divided by the square of a nonzero real value. -/
private theorem log_curvature_nonneg {g : ℂ → ℂ} (hg : IsLaguerrePolya g)
    (x : ℝ) (hx : (g (x : ℂ)).re ≠ 0) :
    0 ≤ ((_root_.deriv g (x : ℂ)).re / (g (x : ℂ)).re) ^ 2 -
      (_root_.deriv (_root_.deriv g) (x : ℂ)).re / (g (x : ℂ)).re := by
  have h := div_nonneg (hg.laguerre_form_nonneg x) (sq_nonneg (g (x : ℂ)).re)
  convert h using 1
  field_simp [hx]

/-- The reciprocal square sum of any real polynomial factor is bounded by the
negative second logarithmic derivative of the Laguerre–Pólya function. -/
theorem IsLaguerrePolya.sum_inv_sq_sub_roots_le {f g : ℂ → ℂ}
    (hf : IsLaguerrePolya f) {p : ℝ[X]} (hp : p.Splits)
    (hg : Differentiable ℂ g) (hfg : ∀ z, f z = aeval z p * g z)
    {x : ℝ} (hx : f (x : ℂ) ≠ 0) :
    (p.roots.map (fun r => (x - r)⁻¹ ^ 2)).sum ≤
      ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re := by
  have hprod : f = (fun z => aeval z p) * g := funext hfg
  have hpx : aeval (x : ℂ) p ≠ 0 := left_ne_zero_of_mul (hfg (x : ℂ) ▸ hx)
  have hgx : g (x : ℂ) ≠ 0 := right_ne_zero_of_mul (hfg (x : ℂ) ▸ hx)
  have hp0 : p ≠ 0 := by
    intro h
    exact hpx (by rw [h, map_zero])
  have hco : IsLaguerrePolya g :=
    (hprod ▸ hf).of_aeval_mul hp hp0 hg
  have hpre : (aeval (x : ℂ) p).re ≠ 0 := by
    intro h
    exact hpx (Complex.ext h ((isLaguerrePolya_aeval hp).im_ofReal x))
  have hgre : (g (x : ℂ)).re ≠ 0 := by
    intro h
    exact hgx (Complex.ext h (hco.im_ofReal x))
  have hadd := log_curvature_mul (isLaguerrePolya_aeval hp) hco x hpre hgre
  rw [← hprod] at hadd
  have hbound := log_curvature_nonneg hco x hgre
  have heval (q : ℝ[X]) : aeval (x : ℂ) q = ((q.eval x : ℝ) : ℂ) := by
    simpa only [coe_algebraMap] using
      aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) x q
  have hevalre (q : ℝ[X]) : (aeval (x : ℂ) q).re = q.eval x := by
    rw [heval, ofReal_re]
  have hderiv (q : ℝ[X]) : _root_.deriv (fun z : ℂ => aeval z q) =
      fun z => aeval z q.derivative := funext fun _ => q.deriv_aeval
  simp only [hderiv, hevalre] at hadd
  rw [hp.sum_inv_sq_sub_roots (by simpa only [heval, ofReal_ne_zero] using hpx)]
  linarith

/-- A finite collection of zeros, with any multiplicities bounded by their analytic
orders, satisfies the sharp reciprocal-square bound. -/
theorem IsLaguerrePolya.sum_mul_inv_sq_sub_le {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    (s : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ r ∈ s, (m r : ℕ∞) ≤ analyticOrderAt f (r : ℂ))
    {x : ℝ} (hx : f (x : ℂ) ≠ 0) :
    ∑ r ∈ s, (m r : ℝ) * (x - r)⁻¹ ^ 2 ≤
      ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re := by
  classical
  let p : ℝ[X] := ∏ r ∈ s, (X - C r) ^ m r
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ =>
    pow_ne_zero _ (X_sub_C_ne_zero r)
  have hp : p.Splits := Splits.prod fun r _ => (Splits.X_sub_C r).pow (m r)
  obtain ⟨g, hg, hfg⟩ := hf.analyticOnNhd.exists_eq_prod_pow_smul
    (s.image fun r : ℝ => (r : ℂ)) (fun z => m z.re) (by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      simpa only [ofReal_re] using hm r hr)
  have hfact (z : ℂ) : f z = aeval z p * g z := by
    rw [hfg, Finset.prod_image (fun a _ b _ h => ofReal_injective h)]
    simp only [p, map_prod, map_pow, map_sub, aeval_X, aeval_C, coe_algebraMap,
      smul_eq_mul, ofReal_re]
  have hbound := hf.sum_inv_sq_sub_roots_le hp
    (differentiableOn_univ.mp hg.differentiableOn) hfact hx
  have hroots : (p.roots.map (fun r => (x - r)⁻¹ ^ 2)).sum =
      ∑ r ∈ s, (m r : ℝ) * (x - r)⁻¹ ^ 2 := by
    rw [roots_prod _ _ hp0]
    simp [roots_pow, roots_X_sub_C, Multiset.map_bind, Multiset.sum_bind,
      Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  rwa [hroots] at hbound

/-- The zeros of the limiting function have square-summable reciprocal distances
from every real point where the function is nonzero, counted with analytic multiplicity. -/
theorem IsLaguerrePolya.summable_analyticOrderNatAt_mul_inv_sq_sub {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) {x : ℝ} (hx : f (x : ℂ) ≠ 0) :
    Summable (fun r : ℝ => (analyticOrderNatAt f (r : ℂ) : ℝ) * (x - r)⁻¹ ^ 2) := by
  refine summable_of_sum_le (c :=
    ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
      (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re)
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
  intro s
  exact hf.sum_mul_inv_sq_sub_le s (fun r => analyticOrderNatAt f (r : ℂ))
    (fun r _ => ENat.natCast_toNat_le_self _) hx

/-- The full reciprocal-square sum over zeros is bounded by the negative second
logarithmic derivative, with analytic multiplicity at each real zero. -/
theorem IsLaguerrePolya.tsum_analyticOrderNatAt_mul_inv_sq_sub_le {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) {x : ℝ} (hx : f (x : ℂ) ≠ 0) :
    ∑' r : ℝ, (analyticOrderNatAt f (r : ℂ) : ℝ) * (x - r)⁻¹ ^ 2 ≤
      ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re) ^ 2 -
        (_root_.deriv (_root_.deriv f) (x : ℂ)).re / (f (x : ℂ)).re := by
  apply (hf.summable_analyticOrderNatAt_mul_inv_sq_sub hx).tsum_le_of_sum_le
  intro s
  exact hf.sum_mul_inv_sq_sub_le s (fun r => analyticOrderNatAt f (r : ℂ))
    (fun r _ => ENat.natCast_toNat_le_self _) hx

/-- The nonzero real zeros have square-summable reciprocals with their analytic
multiplicities, even when the function vanishes at the origin. The term at zero
vanishes under the totalized inverse convention. -/
theorem IsLaguerrePolya.summable_analyticOrderNatAt_mul_inv_sq {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) :
    Summable (fun r : ℝ => (analyticOrderNatAt f (r : ℂ) : ℝ) * r⁻¹ ^ 2) := by
  by_cases hzero : f = 0
  · simp [hzero, analyticOrderNatAt]
  obtain ⟨g, hg, hg0, hfg⟩ := hf.exists_eq_sub_pow_mul hzero 0
  have hfg' : f = fun z => z ^ analyticOrderNatAt f 0 * g z := by
    funext z
    simpa only [ofReal_zero, sub_zero] using hfg z
  have hs : Summable (fun r : ℝ => (analyticOrderNatAt g (r : ℂ) : ℝ) * r⁻¹ ^ 2) := by
    simpa only [zero_sub, inv_neg, neg_sq] using
      hg.summable_analyticOrderNatAt_mul_inv_sq_sub hg0
  refine hs.congr fun r => ?_
  by_cases hr : r = 0
  · simp only [hr, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  have hpow : analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) (r : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (pow_ne_zero _ (ofReal_ne_zero.mpr hr)))
  have hord : analyticOrderAt f (r : ℂ) = analyticOrderAt g (r : ℂ) := by
    rw [hfg', analyticOrderAt_fun_mul (f := fun z : ℂ => z ^ analyticOrderNatAt f 0)
      (by fun_prop) (hg.differentiable.analyticAt _), hpow, zero_add]
  simp only [analyticOrderNatAt, hord]

/-- The exact summability hypothesis of the genus-one divisor product holds for
all Laguerre–Pólya functions, including those of order two. -/
theorem IsLaguerrePolya.summable_divisor_toNat_mul_norm_inv_sq {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support =>
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) * ‖(ρ : ℂ)⁻¹‖ ^ 2) := by
  by_cases hzero : f = 0
  · simp [hzero]
  have hreal (ρ : (MeromorphicOn.divisor f Set.univ).support) :
      ((ρ : ℂ).re : ℂ) = ρ := by
    apply Complex.ext (by rfl)
    exact (hf.im_eq_zero_of_eq_zero hzero (by
      by_contra hn
      exact ((hf.differentiable.analyticAt _).notMem_divisor_support_of_ne_zero hn)
        ρ.property)).symm
  have hinj : Function.Injective
      (fun ρ : (MeromorphicOn.divisor f Set.univ).support => (ρ : ℂ).re) := by
    intro a b hab
    apply Subtype.ext
    rw [← hreal a, ← hreal b]
    exact congrArg Complex.ofReal hab
  have hs := hf.summable_analyticOrderNatAt_mul_inv_sq.comp_injective hinj
  refine hs.congr fun ρ => ?_
  change (analyticOrderNatAt f (((ρ : ℂ).re : ℝ) : ℂ) : ℝ) * (ρ : ℂ).re⁻¹ ^ 2 = _
  rw [hreal ρ, hf.analyticOnNhd.meromorphicOn.divisor_eq_analyticOrderNatAt
    (hf.differentiable.analyticAt _) (Set.mem_univ _), Int.toNat_natCast]
  congr 1
  rw [norm_inv, ← hreal ρ, norm_real, Real.norm_eq_abs, ofReal_re]
  rw [← abs_inv, sq_abs]

end RealRooted
