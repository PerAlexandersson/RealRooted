module

public import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya
import Mathlib.Analysis.Complex.Exponential
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Growth
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.Inequality
import RealRooted.MultiplierSequence.PolyaSchur.LaguerrePolya.CanonicalProduct
import RealRooted.Mathlib.Analysis.Complex.EntireExponentialType
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-free Laguerre–Pólya functions

A zero-free Laguerre–Pólya function is exactly `c exp (-a z² + b z)`, with real
`c ≠ 0`, `a ≥ 0`, and `b`. Finite-order growth and Borel–Carathéodory make an entire
logarithm quadratic. Reality of the first two derivatives makes its nonconstant
coefficients real, and Laguerre's inequality gives the sign of the quadratic term.

This proves the zero-free case of the canonical-product converse in
[RealRooted issue #1868](https://github.com/PerAlexandersson/RealRooted/issues/1868).
The factorization of functions with zeros remains a separate problem.
-/

public section

noncomputable section

open Complex Polynomial Asymptotics Bornology

namespace RealRooted

/-- The derivative of a constant multiple of a quadratic exponential. -/
private theorem hasDerivAt_mul_exp_quadratic (a b c z : ℂ) :
    HasDerivAt (fun w : ℂ => c * exp (a * w ^ 2 + b * w))
      (c * exp (a * z ^ 2 + b * z) * (2 * a * z + b)) z := by
  convert (((((hasDerivAt_id z).pow 2).const_mul a).add
    ((hasDerivAt_id z).const_mul b)).cexp.const_mul c) using 1 <;>
    simp only [id, Pi.pow_apply, Pi.add_apply]; ring

/-- The first two derivatives of a quadratic exponential at the origin. -/
private theorem deriv_mul_exp_quadratic_zero (a b c : ℂ) :
    _root_.deriv (fun z : ℂ => c * exp (a * z ^ 2 + b * z)) 0 = c * b ∧
      _root_.deriv (_root_.deriv (fun z : ℂ => c * exp (a * z ^ 2 + b * z))) 0 =
        c * (b ^ 2 + 2 * a) := by
  have hd := hasDerivAt_mul_exp_quadratic a b c
  have heq : _root_.deriv (fun z : ℂ => c * exp (a * z ^ 2 + b * z)) =
      fun z => c * exp (a * z ^ 2 + b * z) * (2 * a * z + b) :=
    funext fun z => (hd z).deriv
  constructor
  · simpa only [pow_two, mul_zero, zero_add, add_zero, exp_zero, mul_one] using (hd 0).deriv
  · rw [heq]
    have hlin : HasDerivAt (fun z : ℂ => 2 * a * z + b) (2 * a) 0 := by
      simpa only [id, mul_one] using
        ((hasDerivAt_id (0 : ℂ)).const_mul (2 * a)).add_const b
    have hmul := (hd 0).mul hlin
    change HasDerivAt (fun z : ℂ => c * exp (a * z ^ 2 + b * z) * (2 * a * z + b)) _ 0
      at hmul
    convert hmul.deriv using 1
    simp only [mul_zero, pow_two, zero_add, add_zero, exp_zero, mul_one]
    ring

/-- Borel–Carathéodory and polynomial Liouville reduce a zero-free limit to a
quadratic exponential, before imposing the real-parameter restrictions. -/
private theorem exists_eq_mul_exp_quadratic {f : ℂ → ℂ} (hf : IsLaguerrePolya f)
    (hne : ∀ z, f z ≠ 0) :
    ∃ a b : ℂ, ∀ z, f z = f 0 * exp (a * z ^ 2 + b * z) := by
  obtain ⟨H, hH, hHf⟩ := hf.differentiable.exists_log_of_ne_zero hne
  have heq : (fun z => exp (H z)) = f := funext hHf
  have hbound := hH.isBigO_of_cexp_isBigO (p := 5 / 2) (by norm_num)
    (heq.symm ▸ hf.orderLE.isBigO (by norm_num : (2 : ℝ) < 5 / 2))
  have hlo : H =o[cobounded ℂ] (fun z : ℂ => z ^ (2 + 1)) := by
    apply hbound.trans_isLittleO
    rw [← isLittleO_norm_right]
    simpa only [norm_pow, Real.rpow_ofNat] using
      (TauCeti.isLittleO_norm_rpow_norm_rpow_cobounded (E := ℂ)
        (by norm_num : (5 / 2 : ℝ) < 3))
  obtain ⟨p, hp, hHp⟩ := hH.exists_eq_polynomial_eval_of_isLittleO_pow hlo
  have hpoly (z : ℂ) : p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
    rw [p.eval_eq_sum_range' (n := 3) (by lia)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, mul_one]
  refine ⟨p.coeff 2, p.coeff 1, fun z => ?_⟩
  rw [← hHf z, ← hHf 0, congrFun hHp z, congrFun hHp 0, hpoly z, hpoly 0]
  simp only [mul_zero, pow_two, add_zero]
  rw [← exp_add]
  congr 1
  ring

/-- A zero-free Laguerre–Pólya function has the canonical exponential factor:
`c exp (-a z² + b z)` with real `c ≠ 0`, `a ≥ 0`, and `b`. -/
theorem IsLaguerrePolya.exists_eq_exp_quadratic_of_forall_ne_zero {f : ℂ → ℂ}
    (hf : IsLaguerrePolya f) (hne : ∀ z, f z ≠ 0) :
    ∃ c a b : ℝ, c ≠ 0 ∧ 0 ≤ a ∧
      ∀ z : ℂ, f z = (c : ℂ) * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) := by
  obtain ⟨a, b, hab⟩ := exists_eq_mul_exp_quadratic hf hne
  obtain ⟨h1, h2⟩ := deriv_mul_exp_quadratic_zero a b (f 0)
  rw [← funext hab] at h1 h2
  lift f 0 to ℝ using hf.im_ofReal 0 with c hc
  have hcne : c ≠ 0 := fun h => hne 0 (by rw [← hc, h, Complex.ofReal_zero])
  have hdim : (_root_.deriv f 0).im = 0 := hf.deriv.im_ofReal 0
  have hddim : (_root_.deriv (_root_.deriv f) 0).im = 0 := hf.deriv.deriv.im_ofReal 0
  lift b to ℝ using by simpa [hdim, hcne] using congrArg Complex.im h1
  lift a to ℝ using by simpa [pow_two, hddim, hcne] using congrArg Complex.im h2
  have hsign := hf.laguerre_form_nonneg 0
  rw [Complex.ofReal_zero, h1, h2, ← hc] at hsign
  norm_cast at hsign
  refine ⟨c, -a, b, hcne, ?_, fun z => ?_⟩
  · nlinarith only [hsign, sq_pos_of_ne_zero hcne]
  · rw [Complex.ofReal_neg, neg_neg]
    exact hab z

/-- The zero-free members of the Laguerre–Pólya class are precisely the
real nonzero multiples of `exp (-a z² + b z)` with `a ≥ 0`. -/
theorem isLaguerrePolya_iff_exp_quadratic_of_forall_ne_zero {f : ℂ → ℂ}
    (hne : ∀ z, f z ≠ 0) :
    IsLaguerrePolya f ↔ ∃ c a b : ℝ, c ≠ 0 ∧ 0 ≤ a ∧
      ∀ z : ℂ, f z = (c : ℂ) * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) := by
  refine ⟨fun hf => hf.exists_eq_exp_quadratic_of_forall_ne_zero hne, ?_⟩
  rintro ⟨c, a, b, _, ha, h⟩
  have heq : f = fun z => (c : ℂ) * exp (-(a : ℂ) * z ^ 2 + (b : ℂ) * z) := funext h
  rw [heq]
  simpa only [Complex.ofReal_zero, pow_zero, mul_one, zero_mul, sub_zero, exp_zero,
    one_mul, tprod_one] using
    isLaguerrePolya_canonicalProduct c 0 ha b (fun _ => 0) (by simp)

end RealRooted
