module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeI
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.TypeIGrowth
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Growth
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.CanonicalProduct
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Derivative
import RealRooted.Mathlib.Analysis.Complex.EntireExponentialType
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Zero-free Type-I Laguerre–Pólya functions

Type-I limits are closed under differentiation and are nonnegative on the nonnegative
real axis. Together with their exponential-type growth, this proves that the zero-free
members are exactly `c exp (σ z)` with `c > 0` and `σ ≥ 0`.

This is the zero-free case of the Type-I canonical-product converse in
[RealRooted issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
The product representation for functions with zeros remains open.
-/

public section

noncomputable section

open Complex Polynomial Filter Topology

namespace RealRooted

/-- The Type-I Laguerre–Pólya class is closed under the complex derivative. -/
theorem IsLaguerrePolyaTypeI.deriv {f : ℂ → ℂ} (hf : IsLaguerrePolyaTypeI f) :
    IsLaguerrePolyaTypeI (_root_.deriv f) := by
  obtain ⟨p, hp, hlim⟩ := hf
  refine ⟨fun n => (p n).derivative, fun n => (hp n).derivative, ?_⟩
  have hderiv := (tendstoLocallyUniformlyOn_univ.mpr hlim).deriv
    (Eventually.of_forall fun n =>
      (Polynomial.differentiable ((p n).map Complex.ofRealHom)).differentiableOn)
    isOpen_univ
  rw [tendstoLocallyUniformlyOn_univ] at hderiv
  convert hderiv using 1
  ext n z
  simp only [Function.comp_apply, Polynomial.deriv, Polynomial.derivative_map]

/-- A Type-I Laguerre–Pólya function is nonnegative at every nonnegative real point. -/
theorem IsLaguerrePolyaTypeI.re_nonneg {f : ℂ → ℂ} (hf : IsLaguerrePolyaTypeI f)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (f (x : ℂ)).re := by
  obtain ⟨p, hp, hlim⟩ := hf
  have ht := (Complex.continuous_re.tendsto _).comp
    (hlim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ (x : ℂ)))
  apply ge_of_tendsto ht
  filter_upwards [] with n
  have hre : ((p n).map Complex.ofRealHom |>.eval (x : ℂ)).re = (p n).eval x := by
    rw [Polynomial.eval_map, show (x : ℂ) = Complex.ofRealHom x from rfl,
      Polynomial.eval₂_at_apply]
    rfl
  simp only [Function.comp_apply, hre]
  exact (hp n).hasNonnegCoeffs.eval_nonneg hx

/-- A zero-free Type-I Laguerre–Pólya function is a positive real multiple of
`exp (σ z)` with `σ ≥ 0`. -/
theorem IsLaguerrePolyaTypeI.exists_eq_exp_of_forall_ne_zero {f : ℂ → ℂ}
    (hf : IsLaguerrePolyaTypeI f) (hne : ∀ z, f z ≠ 0) :
    ∃ c σ : ℝ, 0 < c ∧ 0 ≤ σ ∧
      ∀ z : ℂ, f z = (c : ℂ) * exp ((σ : ℂ) * z) := by
  have hcne : (f 0).re ≠ 0 := by
    intro h
    exact hne 0 (Complex.ext h (hf.toLaguerrePolya.im_ofReal 0))
  have hcpos : 0 < (f 0).re :=
    lt_of_le_of_ne (hf.re_nonneg (x := 0) le_rfl) hcne.symm
  obtain ⟨C, _, hC⟩ := hf.exists_norm_le_exp
  obtain ⟨σ, b, hab⟩ := hf.toLaguerrePolya.differentiable
    |>.exists_eq_exp_real_affine_of_norm_le_exp hne hC
      hf.toLaguerrePolya.im_ofReal hcpos
  have hfun : f = fun z : ℂ => exp ((σ : ℂ) * z + (b : ℂ)) := funext hab
  have hd : _root_.deriv f 0 = exp (b : ℂ) * (σ : ℂ) := by
    rw [hfun]
    simpa only [id, mul_one, mul_zero, zero_add] using
      ((((hasDerivAt_id (0 : ℂ)).const_mul (σ : ℂ)).add_const (b : ℂ)).cexp).deriv
  have hσ : 0 ≤ σ := by
    have h := hf.deriv.re_nonneg (x := 0) le_rfl
    simp only [Complex.ofReal_zero] at h
    rw [hd] at h
    have hmul : 0 ≤ Real.exp b * σ := by
      simpa only [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re] using h
    exact nonneg_of_mul_nonneg_right hmul (Real.exp_pos b)
  refine ⟨Real.exp b, σ, Real.exp_pos b, hσ, fun z => ?_⟩
  rw [hab z, exp_add, Complex.ofReal_exp, mul_comm]

/-- The zero-free members of the Type-I Laguerre–Pólya class are precisely
`c exp (σ z)` with `c > 0` and `σ ≥ 0`. -/
theorem isLaguerrePolyaTypeI_iff_exp_of_forall_ne_zero {f : ℂ → ℂ}
    (hne : ∀ z, f z ≠ 0) :
    IsLaguerrePolyaTypeI f ↔ ∃ c σ : ℝ, 0 < c ∧ 0 ≤ σ ∧
      ∀ z : ℂ, f z = (c : ℂ) * exp ((σ : ℂ) * z) := by
  refine ⟨fun hf => hf.exists_eq_exp_of_forall_ne_zero hne, ?_⟩
  rintro ⟨c, σ, hc, hσ, h⟩
  have heq : f = fun z => (c : ℂ) * exp ((σ : ℂ) * z) := funext h
  rw [heq]
  simpa only [Complex.ofReal_zero, pow_zero, mul_one, zero_mul, add_zero, tprod_one] using
    isLaguerrePolyaTypeI_product hc.le 0 hσ (y := fun _ => 0) (by simp) (by simp)

end RealRooted
