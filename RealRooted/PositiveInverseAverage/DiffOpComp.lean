module

public import RealRooted.PositiveInverseAverage.Series
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# The composition law for differential symbols

For a power series `F`, `diffOp F` is the terminating differential operator
`F(D) p = ∑_k [z^k] F · D^k p` on real polynomials. We prove the composition law
`(F G)(D) = F(D) ∘ G(D)` (`diffOp_mul`) and `1(D) = id` (`diffOp_one`). Hence
`(1/F)(D) = F(D)⁻¹` whenever `F(0) ≠ 0` (`diffOp_comp_diffOp_inv`,
`diffOp_inv_comp_diffOp`).

For the EGF denominator `M` of a finite positive average this gives the rule
`(1/M)(D) = M(D)⁻¹` of issue #2681 (remaining item 2 of the last comment):

* `diffOpEquiv_symm_apply`: `M(D)⁻¹ p = (1/M)(D) p`;
* `transform_eq_diffOp_inv`: `T = G_h (1/M)(D)`;
* `transform_X_pow_eq_sum`: `T(Xⁿ) = ∑_{k ≤ n} [z^k](1/M) · n!/(n-k)! · (x | h)_{n-k}`.
  By `coeff_inv_egfDenominator_nonneg` all these coefficients are nonnegative when the
  shifts lie in `[0,h]`, so every basis row is a nonnegative combination of rising factorials.

The proof truncates `F` and `G` below the degree bound and uses that polynomial evaluation at
the derivative operator is a ring homomorphism.
-/

public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

private theorem sum_range_iterate_derivative {p : ℝ[X]} {N M : ℕ} (hN : p.natDegree < N)
    (hM : N ≤ M) (c : ℕ → ℝ) :
    ∑ k ∈ range M, C (c k) * derivative^[k] p = ∑ k ∈ range N, C (c k) * derivative^[k] p := by
  refine (sum_subset (range_mono hM) fun k _ hk => ?_).symm
  rw [iterate_derivative_eq_zero (by simp only [mem_range, not_lt] at hk; lia), mul_zero]

/-- `F(D)` on a polynomial of degree `< N` is the truncated sum `∑_{k < N} [z^k] F · D^k p`. -/
theorem diffOp_apply_of_natDegree_lt (F : PowerSeries ℝ) {p : ℝ[X]} {N : ℕ}
    (hN : p.natDegree < N) :
    diffOp F p = ∑ k ∈ range N, C (PowerSeries.coeff k F) * derivative^[k] p := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hN]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hN]
  simp only [map_sum, linearMap_C_mul, diffOp_X_pow, iterate_derivative_sum,
    iterate_derivative_C_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [diffOpRow, ← sum_range_iterate_derivative (p := X ^ i) (N := i + 1) (by simp)
    (by simpa using hi), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- `F(D)` never increases the degree. -/
theorem natDegree_diffOp_le (F : PowerSeries ℝ) (p : ℝ[X]) :
    (diffOp F p).natDegree ≤ p.natDegree := by
  rw [diffOp_apply_of_natDegree_lt F (Nat.lt_succ_self p.natDegree)]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _))

private theorem aeval_derivative_apply (q : ℝ[X]) {p : ℝ[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval (derivative : Module.End ℝ ℝ[X]) q p =
      ∑ k ∈ range N, C (q.coeff k) * derivative^[k] p := by
  rw [aeval_eq_sum_range' (by lia : q.natDegree < q.natDegree + N + 1), LinearMap.sum_apply,
    ← sum_range_iterate_derivative hN (by lia : N ≤ q.natDegree + N + 1)]
  refine sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, pow_apply_eq_iterate, smul_eq_C_mul]

private theorem diffOp_eq_aeval_trunc (F : PowerSeries ℝ) {p : ℝ[X]} {N : ℕ}
    (hN : p.natDegree < N) :
    diffOp F p = aeval (derivative : Module.End ℝ ℝ[X]) (PowerSeries.trunc N F) p := by
  rw [diffOp_apply_of_natDegree_lt F hN, aeval_derivative_apply _ hN]
  refine sum_congr rfl fun k hk => ?_
  simp [PowerSeries.coeff_trunc, mem_range.mp hk]

/-- **Composition law.** `(F G)(D) = F(D) ∘ G(D)` on polynomials. -/
theorem diffOp_mul (F G : PowerSeries ℝ) : diffOp (F * G) = diffOp F ∘ₗ diffOp G := by
  refine LinearMap.ext fun p => ?_
  have hp : p.natDegree < p.natDegree + 1 := Nat.lt_succ_self _
  have hq : (diffOp G p).natDegree < p.natDegree + 1 := (natDegree_diffOp_le G p).trans_lt hp
  rw [LinearMap.comp_apply, diffOp_eq_aeval_trunc _ hp, diffOp_eq_aeval_trunc _ hq,
    diffOp_eq_aeval_trunc _ hp, ← PowerSeries.trunc_trunc_mul_trunc, ← mul_apply_eq_comp,
    ← map_mul, aeval_derivative_apply _ hp, aeval_derivative_apply _ hp]
  refine sum_congr rfl fun k hk => ?_
  simp [PowerSeries.coeff_trunc, mem_range.mp hk, ← Polynomial.coe_mul, Polynomial.coeff_coe]

/-- The constant series `1` acts as the identity. -/
@[simp] theorem diffOp_one : diffOp 1 = LinearMap.id := by
  refine LinearMap.ext fun p => ?_
  rw [diffOp_eq_aeval_trunc 1 (Nat.lt_succ_self p.natDegree), PowerSeries.trunc_one, map_one]
  rfl

/-- **`(1/F)(D)` is a right inverse of `F(D)`** when `F(0) ≠ 0`. -/
theorem diffOp_comp_diffOp_inv {F : PowerSeries ℝ} (hF : PowerSeries.constantCoeff F ≠ 0) :
    diffOp F ∘ₗ diffOp F⁻¹ = LinearMap.id := by
  rw [← diffOp_mul, PowerSeries.mul_inv_cancel F hF, diffOp_one]

/-- **`(1/F)(D)` is a left inverse of `F(D)`** when `F(0) ≠ 0`. -/
theorem diffOp_inv_comp_diffOp {F : PowerSeries ℝ} (hF : PowerSeries.constantCoeff F ≠ 0) :
    diffOp F⁻¹ ∘ₗ diffOp F = LinearMap.id := by
  rw [← diffOp_mul, PowerSeries.inv_mul_cancel F hF, diffOp_one]

variable {ι : Type*} [Fintype ι]

/-- **`M(D)⁻¹ = (1/M)(D)`** for the EGF denominator of a normalized finite average. -/
theorem diffOpEquiv_symm_apply (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    (diffOpEquiv w s hsum h).symm p = diffOp (egfDenominator w s h)⁻¹ p := by
  have hM : PowerSeries.constantCoeff (egfDenominator w s h) ≠ 0 := by
    rw [constantCoeff_egfDenominator w s hsum]
    exact one_ne_zero
  rw [LinearEquiv.symm_apply_eq, diffOpEquiv, LinearEquiv.ofBijective_apply,
    ← LinearMap.comp_apply, diffOp_comp_diffOp_inv hM, LinearMap.id_apply]

/-- **`T = G_h (1/M)(D)`.** -/
theorem transform_eq_diffOp_inv (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    transform w s hsum h p =
      basisTransform (risingFactorialPolynomial h) (diffOp (egfDenominator w s h)⁻¹ p) := by
  rw [transform_eq, diffOpEquiv_symm_apply]

/-- **Basis rows in the rising basis.**
`T(Xⁿ) = ∑_{k ≤ n} [z^k](1/M) · n!/(n-k)! · (x | h)_{n-k}`. For shifts in `[0,h]` the
coefficients are nonnegative by `coeff_inv_egfDenominator_nonneg`. -/
theorem transform_X_pow_eq_sum (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (n : ℕ) :
    transform w s hsum h (X ^ n) = ∑ k ∈ range (n + 1),
      C (PowerSeries.coeff k (egfDenominator w s h)⁻¹ * n.descFactorial k) *
        risingFactorialPolynomial h (n - k) := by
  rw [transform_eq_diffOp_inv, diffOp_X_pow, diffOpRow, basisTransform_finset_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_pow_eq_C_mul, ← mul_assoc, ← C_mul, basisTransform_C_mul_X_pow]

end RealRooted.PositiveInverseAverage
