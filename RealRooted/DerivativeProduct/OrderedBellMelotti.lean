module

public import RealRooted.DerivativeProduct.OrderedBellLimit
public import RealRooted.DerivativeProduct.OrderedBellMoments
public import RealRooted.DerivativeProduct.BetaVaryingRootLaw
public import RealRooted.DerivativeProduct.ProductPowerRootLawLimit
import RealRooted.DerivativeProduct.OrderedBellComparison
import RealRooted.Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

/-!
# Melotti's theorem: the ordered Bell root limit

This file proves `OrderedBellRootLimit` unconditionally: the empirical root laws of the ordered
Bell polynomials `B_N` converge weakly to `orderedBellLimitLaw`, the image of the Cauchy law of
scale `π` under `u ↦ -1 / (1 + e ^ (-u))`. This is the theorem of Sobolev and Sirazhdinov on
Eulerian roots, in the form proved by Melotti (arXiv:2507.15908, Theorem 1), transported by
`t ↦ -t / (1 + t)`. It completes the limiting statement of RealRooted issue #2367. The proof
uses the method of moments, which applies because all measures live on `[-1, 0]`.

* `integral_melottiPolynomial`: the moment sequence `m_p = orderedBellMoment p` equals
  `∫_0^1 φ_p`, where `φ_p(x) = ∏_(i = 1)^p (i - x) / i`. These are Melotti's numbers
  `C_p / p!`, with `C_p` the Cauchy numbers of the second kind. The proof uses the polynomial
  identity `∑_(i + j = p) k_j φ_i = (x φ_p)' / (p + 1)`, where `k_j` are the coefficients
  of `(1 - X) K`. Both sides satisfy the same first-order difference equation and agree at
  `0`.
* `integral_one_add_pow_orderedBellLimitLaw`: `∫ (1 + x) ^ p d(orderedBellLimitLaw) = m_p`.
  We write the Cauchy density as a mixture,
  `(u ^ 2 + π ^ 2)⁻¹ = π⁻¹ (1 + e ^ u)⁻¹ ∫_0^1 e ^ (u x) sin (π x) dx`, swap the integrals,
  and evaluate the inner integral as a beta integral in logistic coordinates with the reflection
  formula `Γ(x) Γ(1 - x) = π / sin (π x)`. This avoids Melotti's inverse Stieltjes transform.
* `tendsto_of_tendsto_integral_eval`: the method of moments on a compact interval.
* `orderedBellRootLimit`: the main theorem. Its proof combines the exact finite moments
  `sum_roots_one_add_pow_orderedBell`, which give `(N + 1) / N · m_p` for `p ≤ N`, with the
  three items above.

As corollaries we obtain unconditional versions of the merged results that assumed
`OrderedBellRootLimit`. These are the universality statements for diamond products and
diamond powers from issue #2367, equation (8) and Theorem 4 of issue #2370, and the `β = 1`
limit law of issue #2374.
-/

@[expose] public section

noncomputable section

open Polynomial Set MeasureTheory Filter Topology ProbabilityTheory
open scoped PowerSeries

namespace RealRooted

/-! ### The moments as integrals of binomial polynomials -/

/-- The polynomials `φ_p(x) = ∏_(i = 1)^p (i - x) / i`, so that `∫_0^1 φ_p = C_p / p!`. -/
def melottiPolynomial : ℕ → ℝ[X]
  | 0 => 1
  | p + 1 => C ((p : ℝ) + 1)⁻¹ * (C ((p : ℝ) + 1) - X) * melottiPolynomial p

private theorem eval_melottiPolynomial_succ (p : ℕ) (x : ℝ) :
    (melottiPolynomial (p + 1)).eval x =
      ((p + 1 - x) / (p + 1)) * (melottiPolynomial p).eval x := by
  simp only [melottiPolynomial, eval_mul, eval_C, eval_sub, eval_X]
  ring

private theorem eval_melottiPolynomial_zero_pt (p : ℕ) : (melottiPolynomial p).eval 0 = 1 := by
  induction p with
  | zero => simp [melottiPolynomial]
  | succ p ih =>
    rw [eval_melottiPolynomial_succ, ih]
    field_simp
    ring

private theorem eval_melottiPolynomial_one_pt (p : ℕ) :
    (melottiPolynomial (p + 1)).eval 1 = 0 := by
  induction p with
  | zero => simp [melottiPolynomial]
  | succ p ih => rw [eval_melottiPolynomial_succ, ih, mul_zero]

private theorem eval_melottiPolynomial_shift (p : ℕ) (x : ℝ) :
    (melottiPolynomial (p + 1)).eval (x + 1) =
      (melottiPolynomial (p + 1)).eval x - (melottiPolynomial p).eval x := by
  induction p generalizing x with
  | zero => simp [melottiPolynomial]
  | succ p ih =>
    rw [eval_melottiPolynomial_succ, ih, eval_melottiPolynomial_succ (p + 1),
      eval_melottiPolynomial_succ p x]
    push_cast
    field_simp
    ring

/-- The polynomial identity `∑_(i + j = p) k_j φ_i = (x φ_p)' / (p + 1)`, with `k_j` the
coefficients of `(1 - X) K`, written as a difference. -/
private def melottiDefect (p : ℕ) : ℝ[X] :=
  (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p,
    C (PowerSeries.coeff q.2 ((1 - PowerSeries.X) * orderedBellLogKernel)) *
      melottiPolynomial q.1) -
    C ((p : ℝ) + 1)⁻¹ * derivative (X * melottiPolynomial p)

private theorem eq_C_of_eval_add_one {D : ℝ[X]} (h : ∀ x, D.eval (x + 1) = D.eval x) :
    D = C (D.eval 0) := by
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_C]
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, h, ih]

private theorem X_mul_melottiPolynomial_shift (p : ℕ) :
    C ((p : ℝ) + 2)⁻¹ * (X * melottiPolynomial (p + 1)).comp (X + 1) =
      C ((p : ℝ) + 2)⁻¹ * (X * melottiPolynomial (p + 1)) -
        C ((p : ℝ) + 1)⁻¹ * (X * melottiPolynomial p) := by
  refine Polynomial.funext fun x => ?_
  simp only [eval_mul, eval_comp, eval_C, eval_X, eval_add, eval_one, eval_sub]
  rw [eval_melottiPolynomial_shift, eval_melottiPolynomial_succ]
  field_simp
  ring

private theorem eval_derivative_X_mul_shift (p : ℕ) (x : ℝ) :
    ((p : ℝ) + 2)⁻¹ * (derivative (X * melottiPolynomial (p + 1))).eval (x + 1) =
      ((p : ℝ) + 2)⁻¹ * (derivative (X * melottiPolynomial (p + 1))).eval x -
        ((p : ℝ) + 1)⁻¹ * (derivative (X * melottiPolynomial p)).eval x := by
  have h := congrArg (fun q => (derivative q).eval x) (X_mul_melottiPolynomial_shift p)
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, derivative_add,
    derivative_X, derivative_one, add_zero, one_mul, eval_mul, eval_C, eval_comp, eval_add,
    eval_X, eval_one, eval_sub, derivative_sub] at h
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X]
  linear_combination h

private theorem coeff_kernel_sum (m : ℕ) :
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
      PowerSeries.coeff q.2 ((1 - PowerSeries.X) * orderedBellLogKernel) = ((m : ℝ) + 1)⁻¹ := by
  have h := congrArg (PowerSeries.coeff m)
    (show PowerSeries.mk 1 * ((1 - PowerSeries.X) * orderedBellLogKernel) =
      orderedBellLogKernel by rw [← mul_assoc, PowerSeries.mk_one_mul_one_sub_eq_one, one_mul])
  rw [PowerSeries.coeff_mul] at h
  simpa [orderedBellLogKernel] using h

private theorem melottiDefect_eq_zero (p : ℕ) : melottiDefect p = 0 := by
  induction p with
  | zero =>
    simp [melottiDefect, melottiPolynomial, orderedBellLogKernel]
  | succ p ih =>
    have hshift : ∀ x, (melottiDefect (p + 1)).eval (x + 1) = (melottiDefect (p + 1)).eval x := by
      intro x
      have h0 : (melottiDefect p).eval x = 0 := by rw [ih, eval_zero]
      simp only [melottiDefect, eval_sub, eval_finsetSum, eval_mul, eval_C] at h0 ⊢
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp only [eval_melottiPolynomial_shift]
      push_cast
      rw [show ((p : ℝ) + 1 + 1) = p + 2 by ring, eval_derivative_X_mul_shift]
      have he : (melottiPolynomial 0).eval (x + 1) = (melottiPolynomial 0).eval x := by
        simp [melottiPolynomial]
      rw [he]
      simp only [mul_sub, Finset.sum_sub_distrib]
      linear_combination -h0
    rw [eq_C_of_eval_add_one hshift]
    simp only [melottiDefect, eval_sub, eval_finsetSum, eval_mul, eval_C,
      eval_melottiPolynomial_zero_pt, mul_one, coeff_kernel_sum, derivative_mul, derivative_X,
      one_mul, eval_add, eval_X, zero_mul, add_zero, map_eq_zero]
    push_cast
    ring

/-- The moments `m_p` are the integrals `∫_0^1 φ_p = C_p / p!` (Cauchy numbers of the second
kind): `∑_(i + j = p) k_j φ_i = (x φ_p)' / (p + 1)` integrates to `δ_(p, 0)`. -/
theorem integral_melottiPolynomial (p : ℕ) :
    ∫ x in (0 : ℝ)..1, (melottiPolynomial p).eval x = orderedBellMoment p := by
  refine orderedBellMoment_eq_of_mul_eq_one
    (c := fun p => ∫ x in (0 : ℝ)..1, (melottiPolynomial p).eval x) ?_ p
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk]
  have hD := melottiDefect_eq_zero n
  rw [melottiDefect, sub_eq_zero] at hD
  have hsum : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∫ x in (0 : ℝ)..1, (melottiPolynomial q.1).eval x) *
        PowerSeries.coeff q.2 ((1 - PowerSeries.X) * orderedBellLogKernel) =
      ∫ x in (0 : ℝ)..1, (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        C (PowerSeries.coeff q.2 ((1 - PowerSeries.X) * orderedBellLogKernel)) *
          melottiPolynomial q.1).eval x := by
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [intervalIntegral.integral_finsetSum fun q _ =>
      ((melottiPolynomial q.1).continuous.const_mul _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm]
  have hftc : ∫ x in (0 : ℝ)..1, (derivative (X * melottiPolynomial n)).eval x =
      (melottiPolynomial n).eval 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Polynomial.hasDerivAt (X * melottiPolynomial n) x)
      ((derivative _).continuous.intervalIntegrable _ _)]
    simp
  rw [hsum, hD]
  simp only [eval_mul, eval_C]
  rw [intervalIntegral.integral_const_mul, hftc]
  rcases n with _ | n
  · simp [melottiPolynomial]
  · rw [eval_melottiPolynomial_one_pt, mul_zero, ite_eq_right (Nat.succ_ne_zero n)]

/-- The zeroth moment is `1`. -/
theorem orderedBellMoment_zero : orderedBellMoment 0 = 1 := by
  rw [← integral_melottiPolynomial]
  simp [melottiPolynomial]

/-! ### The moments of the limit law -/

private theorem integral_cauchyMeasure_pi (g : ℝ → ℝ) :
    ∫ u, g u ∂cauchyMeasure 0 NNReal.pi = ∫ u, (u ^ 2 + Real.pi ^ 2)⁻¹ * g u := by
  rw [cauchyMeasure_of_scale_ne_zero _ NNReal.pi_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [cauchyPDF_def, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (cauchyPDF_pos 0 NNReal.pi_ne_zero u).le]
  simp only [cauchyPDFReal_def, NNReal.coe_real_pi, sub_zero]
  field_simp

private theorem one_add_orderedBellLimitMap (u : ℝ) :
    1 + orderedBellLimitMap u = (1 + Real.exp u)⁻¹ := by
  have := Real.exp_pos u
  rw [orderedBellLimitMap, Real.exp_neg]
  field_simp
  ring

/-- The kernel identity `∫_0^1 e^(u x) sin (π x) dx = π (1 + e^u) / (u ^ 2 + π ^ 2)`. -/
private theorem integral_exp_mul_sin (u : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.exp (u * x) * Real.sin (Real.pi * x) =
      Real.pi * (1 + Real.exp u) / (u ^ 2 + Real.pi ^ 2) := by
  have hD : 0 < u ^ 2 + Real.pi ^ 2 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.exp (u * x) *
      (u * Real.sin (Real.pi * x) - Real.pi * Real.cos (Real.pi * x)) / (u ^ 2 + Real.pi ^ 2))
      (Real.exp (u * x) * Real.sin (Real.pi * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => u * x) u x := by
      simpa using (hasDerivAt_id x).const_mul u
    have h2 : HasDerivAt (fun x => Real.pi * x) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h := (h1.exp.mul ((h2.sin.const_mul u).sub (h2.cos.const_mul Real.pi))).div_const
      (u ^ 2 + Real.pi ^ 2)
    convert h using 1
    simp only [Pi.sub_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_zero, Real.exp_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero,
    Real.cos_zero]
  field_simp
  ring

/-- The logistic map `u ↦ e ^ u / (1 + e ^ u)`, a diffeomorphism of `ℝ` onto `(0, 1)`. -/
private def logistic (u : ℝ) : ℝ :=
  Real.exp u / (1 + Real.exp u)

private theorem hasDerivAt_logistic (u : ℝ) :
    HasDerivAt logistic (Real.exp u / (1 + Real.exp u) ^ 2) u := by
  have h := (Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).const_add 1)
    (by positivity : (1 : ℝ) + Real.exp u ≠ 0)
  convert h using 1
  · ext v
    simp [logistic]
  · ring

private theorem strictMono_logistic : StrictMono logistic := by
  intro a b hab
  simp only [logistic]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_lt_exp.2 hab
  nlinarith

private theorem image_logistic : logistic '' univ = Ioo 0 1 := by
  ext t
  simp only [image_univ, mem_range, mem_Ioo]
  constructor
  · rintro ⟨u, rfl⟩
    have := Real.exp_pos u
    simp only [logistic]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith
  · rintro ⟨h0, h1⟩
    refine ⟨Real.log (t / (1 - t)), ?_⟩
    have h2 : 0 < 1 - t := by linarith
    simp only [logistic, Real.exp_log (div_pos h0 h2)]
    field_simp
    ring

private theorem logistic_weight (u x : ℝ) (p : ℕ) :
    |Real.exp u / (1 + Real.exp u) ^ 2| • ((Real.exp u / (1 + Real.exp u)) ^ (x - 1) *
      (1 - Real.exp u / (1 + Real.exp u)) ^ ((p : ℝ) - x)) =
      Real.exp (u * x) * ((1 + Real.exp u)⁻¹) ^ (p + 1) := by
  have hB : 0 < 1 + Real.exp u := by positivity
  rw [smul_eq_mul, abs_of_pos (by positivity),
    show 1 - Real.exp u / (1 + Real.exp u) = (1 + Real.exp u)⁻¹ by field_simp; ring]
  obtain ⟨L, hL⟩ : ∃ L, 1 + Real.exp u = Real.exp L := ⟨_, (Real.exp_log hB).symm⟩
  rw [hL]
  simp only [← Real.exp_sub, ← Real.exp_neg, ← Real.exp_mul, ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The beta integral in logistic coordinates:
`∫ e^(u x) (1 + e^u)^(-(p + 1)) du = Γ(x) Γ(p + 1 - x) / Γ(p + 1)` for `0 < x < 1`. -/
private theorem integral_exp_mul_inv_one_add_exp_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (p : ℕ) :
    ∫ u, Real.exp (u * x) * ((1 + Real.exp u)⁻¹) ^ (p + 1) =
      Real.Gamma x * Real.Gamma (p + 1 - x) / Real.Gamma (p + 1) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => (hasDerivAt_logistic u).hasDerivWithinAt) strictMono_logistic.injective.injOn
    (fun t => t ^ (x - 1) * (1 - t) ^ ((p : ℝ) - x))
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [image_logistic, Measure.restrict_univ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_rpow_mul_one_sub_rpow_zero_one (by linarith) (by linarith)] at hsub
  simp only [logistic, logistic_weight] at hsub
  rw [← hsub]
  ring_nf

private theorem Gamma_ratio_eq {x : ℝ} (hx1 : x < 1) (p : ℕ) :
    Real.Gamma (p + 1 - x) / Real.Gamma (p + 1) =
      Real.Gamma (1 - x) * (melottiPolynomial p).eval x := by
  induction p with
  | zero => simp [melottiPolynomial]
  | succ p ih =>
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have h1 : Real.Gamma ((p + 1 : ℕ) + 1 - x) = ((p : ℝ) + 1 - x) * Real.Gamma (p + 1 - x) := by
      rw [show ((p + 1 : ℕ) : ℝ) + 1 - x = ((p : ℝ) + 1 - x) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by linarith)
    have h2 : Real.Gamma ((p + 1 : ℕ) + 1) = ((p : ℝ) + 1) * Real.Gamma (p + 1) := by
      rw [show ((p + 1 : ℕ) : ℝ) + 1 = ((p : ℝ) + 1) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by linarith)
    have hG : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [h1, h2, eval_melottiPolynomial_succ, ← mul_assoc, mul_comm (Real.Gamma (1 - x)),
      mul_assoc, ← ih]
    field_simp

private theorem integral_kernel_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (p : ℕ) :
    ∫ u, Real.pi⁻¹ * (Real.exp (u * x) * Real.sin (Real.pi * x)) *
      ((1 + Real.exp u)⁻¹) ^ (p + 1) = (melottiPolynomial p).eval x := by
  have hs : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hG := Real.Gamma_mul_Gamma_one_sub x
  calc ∫ u, Real.pi⁻¹ * (Real.exp (u * x) * Real.sin (Real.pi * x)) *
        ((1 + Real.exp u)⁻¹) ^ (p + 1) =
      Real.pi⁻¹ * Real.sin (Real.pi * x) *
        ∫ u, Real.exp (u * x) * ((1 + Real.exp u)⁻¹) ^ (p + 1) := by
        rw [← integral_const_mul]
        congr 1
        ext u
        ring
    _ = Real.pi⁻¹ * Real.sin (Real.pi * x) * (Real.Gamma x * Real.Gamma (1 - x)) *
        (melottiPolynomial p).eval x := by
        rw [integral_exp_mul_inv_one_add_exp_pow hx0 hx1, mul_div_assoc, Gamma_ratio_eq hx1]
        ring
    _ = (melottiPolynomial p).eval x := by
        rw [hG]
        field_simp

private theorem integrable_inv_sq_add_pi_sq :
    Integrable (fun u : ℝ => (u ^ 2 + Real.pi ^ 2)⁻¹) := by
  convert integrable_cauchyPDFReal 0 (γ := NNReal.pi) using 1
  ext u
  simp only [cauchyPDFReal_def, NNReal.coe_real_pi, sub_zero]
  field_simp

/-- **Moments of the limit law.** The `p`-th moment of `1 + x` under `orderedBellLimitLaw` is
`m_p`. The proof writes the Cauchy density as the mixture
`(u ^ 2 + π ^ 2)⁻¹ = π⁻¹ (1 + e ^ u)⁻¹ ∫_0^1 e ^ (u x) sin (π x) dx`, swaps the integrals, and
evaluates the inner integral as a beta integral with the reflection formula. -/
theorem integral_one_add_pow_orderedBellLimitLaw (p : ℕ) :
    ∫ x, (1 + x) ^ p ∂(orderedBellLimitLaw : Measure ℝ) = orderedBellMoment p := by
  change ∫ x, (1 + x) ^ p ∂(cauchyMeasure 0 NNReal.pi).map orderedBellLimitMap = _
  rw [integral_map continuous_orderedBellLimitMap.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ p).aestronglyMeasurable]
  simp only [one_add_orderedBellLimitMap]
  rw [integral_cauchyMeasure_pi]
  set k : ℝ → ℝ → ℝ := fun u x => Real.pi⁻¹ * (Real.exp (u * x) * Real.sin (Real.pi * x)) *
    ((1 + Real.exp u)⁻¹) ^ (p + 1) with hk
  have hF : ∀ u, (u ^ 2 + Real.pi ^ 2)⁻¹ * ((1 + Real.exp u)⁻¹) ^ p =
      ∫ x in Ioo (0 : ℝ) 1, k u x := by
    intro u
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hk]
    simp only
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_exp_mul_sin]
    have hc : (1 + Real.exp u) * (1 + Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    field_simp
    linear_combination (-(1 + Real.exp u)⁻¹ ^ p) * hc
  have hinv : Continuous fun u : ℝ => (1 + Real.exp u)⁻¹ :=
    (continuous_const.add Real.continuous_exp).inv₀ fun u =>
      (by positivity : (0 : ℝ) < 1 + Real.exp u).ne'
  have hk_cont : Continuous (Function.uncurry k) :=
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))).mul
      ((hinv.comp continuous_fst).pow _)
  have hk_nonneg : ∀ u, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ k u x := by
    intro u x hx
    have hs : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx.1])
        (by nlinarith [Real.pi_pos, hx.2])
    rw [hk]
    positivity
  have hint : Integrable (Function.uncurry k) (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [integrable_prod_iff hk_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u => ?_, ?_⟩
    · exact ((hk_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
        (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    · have hnorm : (fun u => ∫ x in Ioo (0 : ℝ) 1, ‖Function.uncurry k (u, x)‖) =
          fun u => (u ^ 2 + Real.pi ^ 2)⁻¹ * ((1 + Real.exp u)⁻¹) ^ p := by
        ext u
        rw [hF u]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        simp only [Function.uncurry_apply_pair]
        exact Real.norm_of_nonneg (hk_nonneg u x hx)
      rw [hnorm]
      refine integrable_inv_sq_add_pi_sq.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
      have h0 : 0 < (1 + Real.exp u)⁻¹ := by positivity
      have h1 : (1 + Real.exp u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0.le h1)
  calc ∫ u, (u ^ 2 + Real.pi ^ 2)⁻¹ * ((1 + Real.exp u)⁻¹) ^ p =
      ∫ u, ∫ x in Ioo (0 : ℝ) 1, k u x := integral_congr_ae (ae_of_all _ hF)
    _ = ∫ x in Ioo (0 : ℝ) 1, ∫ u, k u x := integral_integral_swap hint
    _ = ∫ x in Ioo (0 : ℝ) 1, (melottiPolynomial p).eval x :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx => integral_kernel_eq hx.1 hx.2 p
    _ = orderedBellMoment p := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_melottiPolynomial]

/-! ### The method of moments on a compact interval -/

private theorem integrable_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  have h := hg.integrableOn_Icc (μ := μ) (a := a) (b := b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at h

private theorem abs_integral_sub_le_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b δ : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ Icc a b, |f x - g x| ≤ δ) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ δ := by
  rw [← integral_sub (integrable_of_ae_mem_Icc hμ hf) (integrable_of_ae_mem_Icc hμ hg),
    ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (C := δ)
    (hμ.mono fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)
  simpa using this

/-- **Method of moments on a compact interval.** Probability measures concentrated on
`[a, b]` converge weakly to a probability measure concentrated on `[a, b]` as soon as the
integrals of all polynomials converge (Weierstrass approximation). -/
theorem tendsto_of_tendsto_integral_eval {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure ℝ), x ∈ Icc a b)
    (hν : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc a b)
    (h : ∀ q : ℝ[X], Tendsto (fun i => ∫ x, q.eval x ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, q.eval x ∂(ν : Measure ℝ)))) :
    Tendsto μs l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b f f.continuous.continuousOn
    (ε / 3) (by positivity)
  have hqf : ∀ x ∈ Icc a b, |f x - q.eval x| ≤ ε / 3 := fun x hx => by
    rw [abs_sub_comm]
    exact (hq x hx).le
  filter_upwards [hμ, Metric.tendsto_nhds.1 (h q) (ε / 3) (by positivity)] with i hi hqi
  have h1 := abs_le.1 (abs_integral_sub_le_of_ae_mem_Icc hi f.continuous q.continuous hqf)
  have h2 := abs_le.1 (abs_integral_sub_le_of_ae_mem_Icc hν f.continuous q.continuous hqf)
  rw [Real.dist_eq] at hqi ⊢
  have h3 := abs_lt.1 hqi
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Proof of the ordered Bell root limit -/

private theorem sum_dirac_apply_eq_zero (s : Multiset ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ r ∈ s, r ∉ S) : (s.map Measure.dirac).sum S = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply, Measure.dirac_apply' _ hS,
      ih fun r hr => h r (Multiset.mem_cons_of_mem hr),
      Set.indicator_of_notMem (h a (Multiset.mem_cons_self a s))]
    simp

private theorem ae_mem_Icc_empiricalRootLaw_orderedBell {N : ℕ} (hN : N ≠ 0) :
    ∀ᵐ x ∂(empiricalRootLaw (orderedBellPolynomial N) : Measure ℝ), x ∈ Icc (-1 : ℝ) 0 := by
  have hB := isRealRootedIn_orderedBellPolynomial N
  rw [coe_empiricalRootLaw hB.splits ((orderedBellPolynomial_natDegree N).trans_ne hN), ae_iff,
    empiricalRootMeasure, smul_apply, rootCountingMeasure,
    sum_dirac_apply_eq_zero (S := {a | a ∉ Icc (-1 : ℝ) 0}) _ measurableSet_Icc.compl
      fun r hr hrc => hrc (hB.mem_of_mem_roots hr), smul_zero]

private theorem integral_eval_eq_sum {κ : Measure ℝ} [IsFiniteMeasure κ]
    (hκ : ∀ᵐ x ∂κ, x ∈ Icc (-1 : ℝ) 0) (q : ℝ[X]) :
    ∫ x, q.eval x ∂κ = ∑ i ∈ Finset.range ((q.comp (X - 1)).natDegree + 1),
      (q.comp (X - 1)).coeff i * ∫ x, (1 + x) ^ i ∂κ := by
  have hq : ∀ x, q.eval x = (q.comp (X - 1)).eval (1 + x) := fun x => by simp
  simp_rw [hq, eval_eq_sum_range]
  rw [integral_finsetSum _ fun i _ => integrable_of_ae_mem_Icc hκ (by fun_prop)]
  simp_rw [integral_const_mul]

private theorem tendsto_integral_one_add_pow_orderedBell (p : ℕ) :
    Tendsto (fun N => ∫ x, (1 + x) ^ p ∂(empiricalRootLaw (orderedBellPolynomial N) : Measure ℝ))
      atTop (𝓝 (orderedBellMoment p)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [orderedBellMoment_zero]
  have h := (tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)).mul_const
    (orderedBellMoment p)
  rw [add_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop p] with N hN
  have hN0 : N ≠ 0 := by lia
  rw [coe_empiricalRootLaw (isRealRootedIn_orderedBellPolynomial N).splits
      ((orderedBellPolynomial_natDegree N).trans_ne hN0), integral_empiricalRootMeasure,
    sum_roots_one_add_pow_orderedBell hp hN, orderedBellPolynomial_natDegree]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  field_simp

/-- **Melotti's theorem, ordered Bell form** (Sobolev, Sirazhdinov; Melotti,
arXiv:2507.15908, Theorem 1, transported by `t ↦ -t / (1 + t)`). The empirical root laws of
the ordered Bell polynomials converge weakly to `orderedBellLimitLaw`. -/
theorem orderedBellRootLimit : OrderedBellRootLimit := by
  have hc : (orderedBellLimitLaw : Measure ℝ) (Ioo (-1 : ℝ) 0)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), orderedBellLimitLaw_Ioo,
      measure_univ, tsub_self]
  have hν : ∀ᵐ x ∂(orderedBellLimitLaw : Measure ℝ), x ∈ Icc (-1 : ℝ) 0 :=
    (ae_iff.2 hc : ∀ᵐ x ∂(orderedBellLimitLaw : Measure ℝ), x ∈ Ioo (-1 : ℝ) 0).mono
      fun x hx => Ioo_subset_Icc_self hx
  refine tendsto_of_tendsto_integral_eval ((eventually_ne_atTop 0).mono fun N hN =>
    ae_mem_Icc_empiricalRootLaw_orderedBell hN) hν fun q => ?_
  rw [integral_eval_eq_sum hν]
  simp only [integral_one_add_pow_orderedBellLimitLaw]
  refine (tendsto_finsetSum _ fun i _ =>
    (tendsto_integral_one_add_pow_orderedBell i).const_mul _).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [integral_eval_eq_sum (ae_mem_Icc_empiricalRootLaw_orderedBell hN)]

/-- Every triangular array of diamond products of `[-1, 0]`-rooted factors whose largest factor
degree is `o(N)` has empirical root laws converging weakly to `orderedBellLimitLaw`. -/
theorem tendsto_empiricalRootLaw_diamondProductList_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {fs : ι → List ℝ[X]} {D : ι → ℕ}
    (hf : ∀ n f, f ∈ fs n → IsRealRootedIn (Icc (-1 : ℝ) 0) f)
    (hD : ∀ n f, f ∈ fs n → f.natDegree ≤ D n)
    (hN : ∀ n, ((fs n).map natDegree).sum ≠ 0)
    (hsmall : Tendsto (fun n => (D n : ℝ) / ((fs n).map natDegree).sum) l (𝓝 0)) :
    Tendsto (fun n => empiricalRootLaw (diamondProductList (fs n))) l
      (𝓝 orderedBellLimitLaw) :=
  orderedBellRootLimit.tendsto_diamondProductList hf hD hN hsmall

/-- The diamond powers of every fixed positive-degree `[-1, 0]`-rooted kernel have empirical
root laws converging weakly to `orderedBellLimitLaw`. -/
theorem tendsto_empiricalRootLaw_derivProductPow_limit {f : ℝ[X]}
    (hf : IsRealRootedIn (Icc (-1 : ℝ) 0) f) (hpos : f.natDegree ≠ 0) :
    Tendsto (fun n => empiricalRootLaw (derivProductPow (X * (X + 1)) (betaCoeff 1) f n))
      atTop (𝓝 orderedBellLimitLaw) :=
  orderedBellRootLimit.tendsto_derivProductPow hf hpos

/-- **Equation (8) of issue #2370**, unconditionally: the root laws of `G_{β_n,N_n}` converge
weakly to `orderedBellLimitLaw` if and only if `β_n = o(N_n)`. -/
theorem tendsto_empiricalRootLaw_geometric_iff {β : ℕ → ℝ} {N : ℕ → ℕ} (hβ : ∀ n, 0 < β n)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => empiricalRootLaw (generalizedGeometricPolynomial (β n) (N n)))
      atTop (𝓝 orderedBellLimitLaw) ↔ Tendsto (fun n => β n / N n) atTop (𝓝 0) :=
  orderedBellRootLimit.tendsto_geometric_iff hβ hN

/-- **Theorem 4 of issue #2370**, unconditionally: every choice of `[-1, 0]`-rooted factors
of prescribed degrees has product root laws converging weakly to `orderedBellLimitLaw` if and
only if `β_N = o(N)` and `D_N = o(N)`. -/
theorem tendsto_empiricalRootLaw_betaProductList_iff {β : ℕ → ℝ} {ds : ℕ → List ℕ}
    (hβ : ∀ n, 0 < β n) (hN : Tendsto (fun n => (ds n).sum) atTop atTop) :
    (∀ fs : ℕ → List ℝ[X], (∀ n, (fs n).map natDegree = ds n) →
      (∀ n, ∀ f ∈ fs n, IsRealRootedIn (Icc (-1 : ℝ) 0) f) →
      Tendsto (fun n => empiricalRootLaw (betaProductList (β n) (fs n))) atTop
        (𝓝 orderedBellLimitLaw)) ↔
      Tendsto (fun n => β n / (ds n).sum) atTop (𝓝 0) ∧
      Tendsto (fun n => (((ds n).foldr max 0 : ℕ) : ℝ) / (ds n).sum) atTop (𝓝 0) :=
  orderedBellRootLimit.tendsto_betaProductList_iff hβ hN

/-- **The limit law of issue #2374 at `β = 1`**, unconditionally: the empirical root laws of
diamond product-power images of sources rooted in a preserving interval, with degrees tending
to infinity, converge weakly to `orderedBellLimitLaw`. -/
theorem tendsto_empiricalRootLaw_derivProductPowMap_limit {g : ℝ[X]} (hg : g.natDegree ≠ 0)
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hT : ∀ p : ℝ[X], IsRealRootedIn J p →
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g p).Splits)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → ℝ[X]}
    (hp : ∀ i, IsRealRootedIn J (p i)) (hdeg : Tendsto (fun i => (p i).natDegree) l atTop) :
    Tendsto (fun i => empiricalRootLaw
      (derivProductPowMap (X * (X + 1)) (betaCoeff 1) g (p i))) l (𝓝 orderedBellLimitLaw) :=
  orderedBellRootLimit.tendsto_derivProductPowMap hg hJ hT hp hdeg

end RealRooted
