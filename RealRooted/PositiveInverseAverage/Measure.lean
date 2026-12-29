module

import RealRooted.PositiveInverseAverage.DiffOpComp
public import RealRooted.PositiveInverseAverage.Uniform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Tactic

/-!
# Positive inverse averages for general measures

For a measure `μ` on `ℝ` with finite moments, issue #2681 (remaining item 1) considers the
averaging operator `A_μ q(x) = ∫ q(x - s) dμ(s)` and the transform `T_μ = A_μ⁻¹ G_h`, where
`G_h(Xⁿ) = x (x + h) ⋯ (x + (n - 1) h)`. On polynomials, Taylor expansion gives
`A_μ = m_μ(D)` for the moment series `m_μ(z) = ∫ e^{-s z} dμ(s)`, so we *define*

* `momentSeries μ`: the series with coefficients `∫ (-s)^k dμ(s) / k!`;
* `measureAverage μ = m_μ(D)`, and prove `eval_measureAverage`:
  `(A_μ q)(x) = ∫ q(x - s) dμ(s)` as a Bochner integral;
* `measureDenominator μ h`: the EGF denominator `M_μ(z) = ∫ (1 - h z)^(s/h) dμ(s)`, with
  coefficients `∫ (-s | h)_k dμ(s) / k!` (`coeff_measureDenominator`);
* `measureInverse μ = (1/m_μ)(D)` and `measureTransform μ h = A_μ⁻¹ G_h`.

The main identities, for a probability measure with finite moments, are

* `measureAverage_basisTransform`: `A_μ G_h = G_h M_μ(D)`;
* `measureTransform_eq_diffOp_inv`: `T_μ = G_h (1/M_μ)(D)`;
* `coeff_inv_measureDenominator_nonneg`: `1/M_μ` has nonnegative coefficients when `μ` lives
  on `[0,h]`.

The finitely supported averages of `Finite`, the point masses and the uniform measure of
`Uniform` are special cases: `measureTransform_discreteMeasure`,
`measureDenominator_discreteMeasure`, `measureDenominator_dirac`,
`measureDenominator_uniformMeasure` and `measureTransform_uniformMeasure`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset MeasureTheory

namespace RealRooted.PositiveInverseAverage

/-! ### Moments -/

/-- A measure on `ℝ` has finite moments of every order. -/
def HasMoments (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun s : ℝ => s ^ k) μ

variable {μ : Measure ℝ}

/-- With finite moments, every polynomial is integrable. -/
theorem HasMoments.integrable_eval (hμ : HasMoments μ) (p : ℝ[X]) :
    Integrable (fun s => p.eval s) μ := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun k _ => (hμ k).const_mul _

/-- With finite moments, every reflected polynomial `s ↦ p(-s)` is integrable. -/
theorem HasMoments.integrable_eval_neg (hμ : HasMoments μ) (p : ℝ[X]) :
    Integrable (fun s => p.eval (-s)) μ := by
  simpa using hμ.integrable_eval (p.comp (-X))

/-- With finite moments, every reflected power `s ↦ (-s)^k` is integrable. -/
theorem HasMoments.integrable_neg_pow (hμ : HasMoments μ) (k : ℕ) :
    Integrable (fun s : ℝ => (-s) ^ k) μ := by
  simpa using hμ.integrable_eval_neg (X ^ k)

/-- A finite measure living on a compact interval has finite moments. -/
theorem hasMoments_of_ae_mem_Icc [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc a b) : HasMoments μ := fun k => by
  rw [← Measure.restrict_eq_self_of_ae_mem hμ]
  exact (continuous_pow k).continuousOn.integrableOn_compact isCompact_Icc

/-! ### The averaging operator -/

/-- The moment series `m_μ(z) = ∫ e^{-s z} dμ(s) = ∑_k (∫ (-s)^k dμ(s)) z^k / k!`. -/
def momentSeries (μ : Measure ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (∫ s, (-s) ^ k ∂μ) / k.factorial

/-- The averaging operator `A_μ q(x) = ∫ q(x - s) dμ(s)` on polynomials, written as the
differential operator `m_μ(D)` (see `eval_measureAverage`). -/
def measureAverage (μ : Measure ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  diffOp (momentSeries μ)

/-- **The averaging operator is the integral average.** `(A_μ q)(x) = ∫ q(x - s) dμ(s)`. -/
theorem eval_measureAverage (hμ : HasMoments μ) (q : ℝ[X]) (x : ℝ) :
    (measureAverage μ q).eval x = ∫ s, q.eval (x - s) ∂μ := by
  have hN : q.natDegree < q.natDegree + 1 := Nat.lt_succ_self _
  have htay : ∀ s : ℝ, q.eval (x - s) =
      ∑ k ∈ range (q.natDegree + 1), (taylor x q).coeff k * (-s) ^ k := fun s => by
    rw [← eval_eq_sum_range' ((natDegree_taylor q x).symm ▸ hN), taylor_eval, neg_add_eq_sub]
  simp_rw [htay]
  rw [integral_finsetSum _ fun k _ => (hμ.integrable_neg_pow k).const_mul _,
    measureAverage, diffOp_apply_of_natDegree_lt _ hN, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, taylor_coeff, eval_mul, eval_C, momentSeries, PowerSeries.coeff_mk,
    ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- A probability measure has `m_μ(0) = 1`. -/
theorem constantCoeff_momentSeries [IsProbabilityMeasure μ] :
    PowerSeries.constantCoeff (momentSeries μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, momentSeries, PowerSeries.coeff_mk]
  simp

/-! ### The EGF denominator -/

/-- The EGF denominator `M_μ(z) = ∫ (1 - h z)^(s/h) dμ(s)`, defined coefficientwise: its
`k`-th coefficient is `∫ (-s | h)_k dμ(s) / k!`. -/
def measureDenominator (μ : Measure ℝ) (h : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (∫ s, (risingFactorialPolynomial h k).eval (-s) ∂μ) / k.factorial

/-- `M_μ = ∫ (1 - h z)^(s/h) dμ(s)` coefficientwise. -/
theorem coeff_measureDenominator (μ : Measure ℝ) (h : ℝ) (k : ℕ) :
    PowerSeries.coeff k (measureDenominator μ h) =
      ∫ s, PowerSeries.coeff k (shiftSeries h s) ∂μ := by
  simp only [measureDenominator, PowerSeries.coeff_mk, coeff_shiftSeries, integral_div]

/-- A probability measure has `M_μ(0) = 1`. -/
theorem constantCoeff_measureDenominator [IsProbabilityMeasure μ] (h : ℝ) :
    PowerSeries.constantCoeff (measureDenominator μ h) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, measureDenominator, PowerSeries.coeff_mk]
  simp [risingFactorialPolynomial]

private theorem diffOpRow_eq (F : PowerSeries ℝ) (n : ℕ) :
    diffOpRow F n = ∑ ij ∈ antidiagonal n,
      C (PowerSeries.coeff ij.1 F * ij.1.factorial * n.choose ij.1) * X ^ ij.2 := by
  rw [diffOpRow, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.cast_mul, C_mul]
  ring

/-- **`A_μ G_h = G_h M_μ(D)`** on every polynomial, for every measure with finite moments. -/
theorem measureAverage_basisTransform (hμ : HasMoments μ) (h : ℝ) (p : ℝ[X]) :
    measureAverage μ (basisTransform (risingFactorialPolynomial h) p) =
      basisTransform (risingFactorialPolynomial h) (diffOp (measureDenominator μ h) p) := by
  have hlin : measureAverage μ ∘ₗ basisTransformₗ (risingFactorialPolynomial h) =
      basisTransformₗ (risingFactorialPolynomial h) ∘ₗ diffOp (measureDenominator μ h) := by
    apply (Polynomial.basisMonomials ℝ).ext
    intro n
    simp only [Polynomial.coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
      basisTransformₗ_apply, basisTransform_X_pow, diffOp_X_pow]
    refine Polynomial.funext fun x => ?_
    rw [eval_measureAverage hμ, diffOpRow_eq, basisTransform_finset_sum, eval_finsetSum]
    simp only [basisTransform_C_mul_X_pow, eval_mul, eval_C, sub_eq_add_neg,
      eval_risingFactorialPolynomial_add]
    rw [integral_finsetSum _ fun ij _ =>
      ((hμ.integrable_eval_neg _).mul_const _).const_mul _]
    refine sum_congr rfl fun ij _ => ?_
    rw [integral_const_mul, integral_mul_const, measureDenominator, PowerSeries.coeff_mk]
    have h1 : (ij.1.factorial : ℝ) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ h1]
    ring
  exact LinearMap.congr_fun hlin p

/-- For a measure living on `[0,h]`, every nonconstant coefficient of `M_μ` is nonpositive. -/
theorem coeff_measureDenominator_nonpos {h : ℝ} (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) {k : ℕ}
    (hk : k ≠ 0) : PowerSeries.coeff k (measureDenominator μ h) ≤ 0 := by
  rw [coeff_measureDenominator]
  exact integral_nonpos_of_ae (hμ.mono fun s hs => coeff_shiftSeries_nonpos hs hk)

/-- **Nonnegativity of `1/M_μ`.** For a probability measure on `[0,h]`, the reciprocal of
the EGF denominator has nonnegative coefficients. -/
theorem coeff_inv_measureDenominator_nonneg [IsProbabilityMeasure μ] {h : ℝ}
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 h) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (measureDenominator μ h)⁻¹ :=
  coeff_inv_nonneg_of_coeff_nonpos (constantCoeff_measureDenominator h)
    (fun _ hk => coeff_measureDenominator_nonpos hμ hk) n

/-! ### The inverse average and the transform -/

/-- The inverse average `A_μ⁻¹ = (1/m_μ)(D)`. -/
def measureInverse (μ : Measure ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  diffOp (momentSeries μ)⁻¹

/-- `A_μ A_μ⁻¹ = id` for a probability measure. -/
@[simp] theorem measureAverage_measureInverse [IsProbabilityMeasure μ] (p : ℝ[X]) :
    measureAverage μ (measureInverse μ p) = p := by
  rw [measureAverage, measureInverse, ← LinearMap.comp_apply,
    diffOp_comp_diffOp_inv (by rw [constantCoeff_momentSeries]; exact one_ne_zero),
    LinearMap.id_apply]

/-- `A_μ⁻¹ A_μ = id` for a probability measure. -/
@[simp] theorem measureInverse_measureAverage [IsProbabilityMeasure μ] (p : ℝ[X]) :
    measureInverse μ (measureAverage μ p) = p := by
  rw [measureAverage, measureInverse, ← LinearMap.comp_apply,
    diffOp_inv_comp_diffOp (by rw [constantCoeff_momentSeries]; exact one_ne_zero),
    LinearMap.id_apply]

/-- The averaging operator of a probability measure is injective. -/
theorem measureAverage_injective [IsProbabilityMeasure μ] :
    Function.Injective (measureAverage μ) :=
  Function.LeftInverse.injective measureInverse_measureAverage

/-- The transform `T_μ = A_μ⁻¹ G_h`. -/
def measureTransform (μ : Measure ℝ) (h : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  measureInverse μ ∘ₗ basisTransformₗ (risingFactorialPolynomial h)

/-- The transform satisfies its defining average equation `A_μ T_μ = G_h`. -/
@[simp] theorem measureAverage_measureTransform [IsProbabilityMeasure μ] (h : ℝ) (p : ℝ[X]) :
    measureAverage μ (measureTransform μ h p) = basisTransform (risingFactorialPolynomial h) p :=
  measureAverage_measureInverse _

/-- **`T_μ M_μ(D) = G_h`.** -/
theorem measureTransform_diffOp [IsProbabilityMeasure μ] (hμ : HasMoments μ) (h : ℝ)
    (p : ℝ[X]) :
    measureTransform μ h (diffOp (measureDenominator μ h) p) =
      basisTransform (risingFactorialPolynomial h) p := by
  apply measureAverage_injective (μ := μ)
  rw [measureAverage_measureTransform, measureAverage_basisTransform hμ]

/-- **`T_μ = G_h (1/M_μ)(D)`** for every probability measure with finite moments. -/
theorem measureTransform_eq_diffOp_inv [IsProbabilityMeasure μ] (hμ : HasMoments μ) (h : ℝ)
    (p : ℝ[X]) :
    measureTransform μ h p =
      basisTransform (risingFactorialPolynomial h) (diffOp (measureDenominator μ h)⁻¹ p) := by
  have hM : PowerSeries.constantCoeff (measureDenominator μ h) ≠ 0 := by
    rw [constantCoeff_measureDenominator (μ := μ)]
    exact one_ne_zero
  conv_lhs => rw [← LinearMap.id_apply (R := ℝ) p, ← diffOp_comp_diffOp_inv hM,
    LinearMap.comp_apply]
  exact measureTransform_diffOp hμ h _

/-- **Basis rows in the rising basis.**
`T_μ(Xⁿ) = ∑_{k ≤ n} [z^k](1/M_μ) · n!/(n-k)! · (x | h)_{n-k}`; the coefficients are
nonnegative by `coeff_inv_measureDenominator_nonneg` when `μ` lives on `[0,h]`. -/
theorem measureTransform_X_pow_eq_sum [IsProbabilityMeasure μ] (hμ : HasMoments μ) (h : ℝ)
    (n : ℕ) :
    measureTransform μ h (X ^ n) = ∑ k ∈ range (n + 1),
      C (PowerSeries.coeff k (measureDenominator μ h)⁻¹ * n.descFactorial k) *
        risingFactorialPolynomial h (n - k) := by
  rw [measureTransform_eq_diffOp_inv hμ, diffOp_X_pow, diffOpRow, basisTransform_finset_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, basisTransform_C_mul_X_pow]

/-! ### Special cases: finite averages, point masses and the uniform measure -/

/-- The finitely supported measure `∑ i, w i δ_{s i}` (the weights are clipped at zero). -/
def discreteMeasure {ι : Type*} [Fintype ι] (w s : ι → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (w i) • Measure.dirac (s i)

section Discrete

variable {ι : Type*} [Fintype ι] {w s : ι → ℝ}

private theorem integrable_smul_dirac (c t : ℝ) (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal c • Measure.dirac t) :=
  (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Integrals against `∑ i, w i δ_{s i}` are weighted sums. -/
theorem integral_discreteMeasure (hw : ∀ i, 0 ≤ w i) (f : ℝ → ℝ) :
    ∫ t, f t ∂discreteMeasure w s = ∑ i, w i * f (s i) := by
  rw [discreteMeasure, integral_finsetSum_measure fun i _ => integrable_smul_dirac _ _ _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

/-- A finitely supported measure has finite moments. -/
theorem hasMoments_discreteMeasure : HasMoments (discreteMeasure w s) := fun _ =>
  integrable_finsetSum_measure.2 fun _ _ => integrable_smul_dirac _ _ _

/-- Normalized nonnegative weights give a probability measure. -/
theorem isProbabilityMeasure_discreteMeasure (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    IsProbabilityMeasure (discreteMeasure w s) := by
  constructor
  simp only [discreteMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, hsum, ENNReal.ofReal_one]

/-- The averaging operator of `∑ i, w i δ_{s i}` is the finite average `average w s`. -/
theorem measureAverage_discreteMeasure (hw : ∀ i, 0 ≤ w i) :
    measureAverage (discreteMeasure w s) = average w s := by
  refine LinearMap.ext fun q => Polynomial.funext fun x => ?_
  rw [eval_measureAverage hasMoments_discreteMeasure, integral_discreteMeasure hw, eval_average]

/-- The EGF denominator of `∑ i, w i δ_{s i}` is `egfDenominator w s h`. -/
theorem measureDenominator_discreteMeasure (hw : ∀ i, 0 ≤ w i) (h : ℝ) :
    measureDenominator (discreteMeasure w s) h = egfDenominator w s h := by
  ext k
  rw [coeff_measureDenominator, integral_discreteMeasure hw]
  simp only [egfDenominator, map_sum, PowerSeries.coeff_C_mul]

/-- The inverse average of `∑ i, w i δ_{s i}` is the finite inverse average. -/
theorem measureInverse_discreteMeasure (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (p : ℝ[X]) : measureInverse (discreteMeasure w s) p = inverse w s hsum p := by
  have := isProbabilityMeasure_discreteMeasure (s := s) hw hsum
  apply average_injective w s hsum
  rw [average_inverse, ← measureAverage_discreteMeasure hw, measureAverage_measureInverse]

/-- The transform of `∑ i, w i δ_{s i}` is the finite transform `transform w s hsum h`. -/
theorem measureTransform_discreteMeasure (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (h : ℝ)
    (p : ℝ[X]) : measureTransform (discreteMeasure w s) h p = transform w s hsum h p :=
  measureInverse_discreteMeasure hw hsum _

end Discrete

/-- For a point mass at `c`, `M(z) = (1 - h z)^(c/h)`. -/
theorem measureDenominator_dirac (c h : ℝ) :
    measureDenominator (Measure.dirac c) h = shiftSeries h c := by
  ext k
  rw [coeff_measureDenominator, integral_dirac]

/-- The uniform probability measure `h⁻¹ · Lebesgue` on `[0,h]`. -/
def uniformMeasure (h : ℝ) : Measure ℝ :=
  ENNReal.ofReal h⁻¹ • volume.restrict (Set.Ioc 0 h)

/-- For `h > 0`, the uniform measure is a probability measure. -/
theorem isProbabilityMeasure_uniformMeasure {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (uniformMeasure h) := by
  constructor
  rw [uniformMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne',
    ENNReal.ofReal_one]

/-- The uniform measure lives on `[0,h]`. -/
theorem ae_mem_Icc_uniformMeasure (h : ℝ) : ∀ᵐ s ∂uniformMeasure h, s ∈ Set.Icc 0 h := by
  exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs =>
    Set.Ioc_subset_Icc_self hs) _

/-- The EGF denominator of the uniform measure is `uniformDenominator h`, so
`M(z) = -h z / log(1 - h z)` by `uniformDenominator_eq_inv`. -/
theorem measureDenominator_uniformMeasure {h : ℝ} (hh : 0 < h) :
    measureDenominator (uniformMeasure h) h = uniformDenominator h := by
  ext k
  rw [coeff_measureDenominator, uniformMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le), smul_eq_mul,
    ← intervalIntegral.integral_of_le hh.le, uniformDenominator, PowerSeries.coeff_mk]

/-- **Uniform measure.** `T = G_h L(D)` with `L(z) = ∑_k h^k z^k / (k + 1)
= -log(1 - h z) / (h z)`. -/
theorem measureTransform_uniformMeasure {h : ℝ} (hh : 0 < h) (p : ℝ[X]) :
    measureTransform (uniformMeasure h) h p =
      basisTransform (risingFactorialPolynomial h)
        (diffOp (PowerSeries.mk fun k => h ^ k / (k + 1)) p) := by
  have := isProbabilityMeasure_uniformMeasure hh
  have hU : PowerSeries.constantCoeff (uniformDenominator h) ≠ 0 := by
    rw [← measureDenominator_uniformMeasure hh, constantCoeff_measureDenominator]
    exact one_ne_zero
  rw [measureTransform_eq_diffOp_inv (hasMoments_of_ae_mem_Icc (ae_mem_Icc_uniformMeasure h)),
    measureDenominator_uniformMeasure hh, (PowerSeries.inv_eq_iff_mul_eq_one hU).mpr
      ((mul_comm _ _).trans (uniformDenominator_mul_logQuotient hh.ne'))]

end RealRooted.PositiveInverseAverage
