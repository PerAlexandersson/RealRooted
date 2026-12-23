module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeI
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Complex.GrowthOrder
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Growth
import RealRooted.Mathlib.Analysis.Complex.Polynomial.RealRootsGrowth
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponential type of Type-I Laguerre–Pólya functions

A Type-I Laguerre–Pólya function is of exponential type, including when it vanishes at
zero. At a positive real point where it is nonzero, its logarithmic derivative controls
a global exponential bound. Consequently it has growth order at most one.

This is the growth step for the Type-I converse in
[RealRooted issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
It does not yet assert the Type-I canonical product representation.
-/

public section

noncomputable section

open Polynomial Complex

namespace RealRooted

open Filter Topology Asymptotics

/-- A Type-I Laguerre–Pólya function has an exponential bound controlled by its logarithmic
derivative at any strictly positive real point where it does not vanish. -/
theorem IsLaguerrePolyaTypeI.norm_add_le_exp {f : ℂ → ℂ} (hf : IsLaguerrePolyaTypeI f)
    {x : ℝ} (hxpos : 0 < x) (hx : f (x : ℂ) ≠ 0) (z : ℂ) :
    ‖f ((x : ℂ) + z)‖ ≤ |(f (x : ℂ)).re| *
      Real.exp ((_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re * ‖z‖) := by
  have hxre : (f (x : ℂ)).re ≠ 0 := fun h => hx (Complex.ext h (hf.toLaguerrePolya.im_ofReal x))
  obtain ⟨p, hp, hlim⟩ := hf
  have h0 := tendstoLocallyUniformlyOn_univ.mpr hlim
  have h1 := h0.deriv
    (Eventually.of_forall fun n => (Polynomial.differentiable _).differentiableOn) isOpen_univ
  have p0 := (Complex.continuous_re.tendsto _).comp (h0.tendsto_at (Set.mem_univ (x : ℂ)))
  have p1 := (Complex.continuous_re.tendsto _).comp (h1.tendsto_at (Set.mem_univ (x : ℂ)))
  refine le_of_tendsto_of_tendsto (h0.tendsto_at (Set.mem_univ ((x : ℂ) + z))).norm
    (p0.abs.mul ((Real.continuous_exp.tendsto _).comp ((p1.div p0 hxre).mul_const ‖z‖))) ?_
  have hre (q : ℝ[X]) : ((q.map Complex.ofRealHom).eval (x : ℂ)).re = q.eval x := by
    rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]
    simp
  filter_upwards [p0.eventually_ne hxre] with n hn
  simp only [Pi.div_apply, Function.comp_apply, Polynomial.deriv, Polynomial.derivative_map,
    hre] at hn ⊢
  simpa only [Polynomial.aeval_def, Polynomial.eval_map,
    show Complex.ofRealHom = algebraMap ℝ ℂ from rfl] using
    (hp n).splits.norm_aeval_add_le_exp_of_roots_lt hn
      (fun r hr => lt_of_le_of_lt ((hp n).roots_nonpos r hr) hxpos) z

/-- Every Type-I Laguerre–Pólya function is of exponential type, including those that vanish
at the origin. -/
theorem IsLaguerrePolyaTypeI.exists_norm_le_exp {f : ℂ → ℂ} (hf : IsLaguerrePolyaTypeI f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖)) := by
  by_cases hzero : f = 0
  · exact ⟨1, one_pos, fun z => by simp [hzero, Real.exp_nonneg]⟩
  obtain ⟨x, hxpos, hx⟩ := hf.toLaguerrePolya.exists_pos_ne_zero_ofReal hzero
  let s := (_root_.deriv f (x : ℂ)).re / (f (x : ℂ)).re
  let A := |(f (x : ℂ)).re|
  refine ⟨A + |s| * (x + 1) + 1, by positivity, fun z => ?_⟩
  have hz := norm_sub_le z (x : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos] at hz
  have hexp : s * ‖z - (x : ℂ)‖ ≤ |s| * (‖z‖ + x) := by
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self s)) (norm_nonneg (z - (x : ℂ))),
      mul_nonneg (abs_nonneg s) (sub_nonneg.2 hz)]
  have h := hf.norm_add_le_exp hxpos hx (z - (x : ℂ))
  rw [add_sub_cancel] at h
  refine h.trans (le_trans ?_ (Real.exp_le_exp.mpr (?_ : A + |s| * (‖z‖ + x) ≤ _)))
  · rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp A]
  · nlinarith [abs_nonneg s, mul_nonneg (abs_nonneg (f (x : ℂ)).re) (norm_nonneg z),
      mul_nonneg (mul_nonneg (abs_nonneg s) hxpos.le) (norm_nonneg z), norm_nonneg z]

/-- A Type-I Laguerre–Pólya function has growth order at most one. -/
theorem IsLaguerrePolyaTypeI.orderLE {f : ℂ → ℂ} (hf : IsLaguerrePolyaTypeI f) :
    TauCeti.OrderLE f 1 := by
  obtain ⟨C, _, hC⟩ := hf.exists_norm_le_exp
  apply TauCeti.orderLE_def.mpr
  intro A hA
  have hbound : f =O[Bornology.cobounded ℂ] (fun z : ℂ => Real.exp (C * (1 + ‖z‖))) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => by
      simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hC z)
  refine hbound.trans ?_
  have h := (TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) C hA).const_mul_left (Real.exp C)
  simpa only [Real.rpow_one, Real.exp_add, mul_add, mul_one] using h

end RealRooted
