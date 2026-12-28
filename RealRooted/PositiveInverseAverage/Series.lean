module

public import RealRooted.PositiveInverseAverage.Preservation
public import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.PositiveInverseAverage.Interlacing
import RealRooted.Mathlib.Algebra.Polynomial.BasisTransform
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The EGF denominator of a finite positive inverse average

For a normalized finite average `A q = ∑ i, w i * q(x - s i)` and the rising-factorial
transform `G_h`, issue #2681 (remaining item 3) and issue #2416, comment 7303726050, identify
the transform `T = A⁻¹ G_h` with `G_h M(D)⁻¹`, where

`M(z) = ∑ i, w i * (1 - h z)^(s i / h)`.

We encode `(1 - h z)^(s / h)` without fractional powers: its `k`-th coefficient is
`(-s)(-s + h)⋯(-s + (k - 1) h) / k!`, the rising factorial at `-s` divided by `k!`. This is
`shiftSeries h s`. It satisfies `shiftSeries h (s + t) = shiftSeries h s * shiftSeries h t`
and `shiftSeries h h = 1 - h z`, which characterize the fractional powers.

* `eval_risingFactorialPolynomial_add`: rising factorials are of binomial type.
* `average_basisTransform`: `A G_h = G_h M(D)`.
* `transform_diffOp`: `T M(D) = G_h`; with `diffOpEquiv`, `transform_eq` states `T = G_h M(D)⁻¹`.
* `egfDenominator_mul_rowEGF`: `∑ T(Xⁿ) zⁿ/n! = (∑ G_h(Xⁿ) zⁿ/n!) / M(z)`.
* `coeff_inv_egfDenominator_nonneg`: `1 / M` has nonnegative coefficients when the shifts lie
  in `[0,h]`.
* The two-endpoint, single-atom and three-atom examples of the issue, and the uniform-measure
  row identity `uniform_average_derivative`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace RealRooted.PositiveInverseAverage

variable {ι : Type*} [Fintype ι]

/-! ### Binomial type of rising factorials -/

private theorem eval_risingFactorialPolynomial_succ (h z : ℝ) (m : ℕ) :
    (risingFactorialPolynomial h (m + 1)).eval z =
      (risingFactorialPolynomial h m).eval z * (z + m * h) := by
  simp [risingFactorialPolynomial_succ_mul]

/-- **Binomial type.** `(x + y | h)_n = ∑_{i+j=n} C(n,i) (y | h)_i (x | h)_j`. -/
theorem eval_risingFactorialPolynomial_add (h x y : ℝ) (n : ℕ) :
    (risingFactorialPolynomial h n).eval (x + y) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) *
        ((risingFactorialPolynomial h ij.1).eval y *
          (risingFactorialPolynomial h ij.2).eval x) := by
  induction n with
  | zero => simp [risingFactorialPolynomial]
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_mul (fun i j => (risingFactorialPolynomial h i).eval y *
      (risingFactorialPolynomial h j).eval x), eval_risingFactorialPolynomial_succ, ih, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    have hij' := mem_antidiagonal.mp hij
    rw [← Nat.choose_symm_of_eq_add hij'.symm, eval_risingFactorialPolynomial_succ,
      eval_risingFactorialPolynomial_succ]
    have hn : (n : ℝ) = ij.1 + ij.2 := by exact_mod_cast hij'.symm
    rw [hn]
    ring

/-- Translation of a rising factorial, expanded in the rising-factorial basis. -/
theorem taylor_risingFactorialPolynomial (h y : ℝ) (n : ℕ) :
    taylor y (risingFactorialPolynomial h n) =
      ∑ ij ∈ antidiagonal n, C ((n.choose ij.1 : ℝ) * (risingFactorialPolynomial h ij.1).eval y) *
        risingFactorialPolynomial h ij.2 := by
  refine Polynomial.funext fun x => ?_
  rw [taylor_eval, eval_risingFactorialPolynomial_add, eval_finsetSum]
  refine sum_congr rfl fun ij _ => ?_
  simp only [eval_mul, eval_C]
  ring

/-! ### The series `(1 - h z)^(s / h)` and the EGF denominator -/

/-- The power series `(1 - h z)^(s / h)`, written with rising factorials:
its `k`-th coefficient is `(-s)(-s + h)⋯(-s + (k - 1) h) / k!`. -/
def shiftSeries (h s : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (risingFactorialPolynomial h k).eval (-s) / k.factorial

/-- The coefficients of `shiftSeries`. -/
theorem coeff_shiftSeries (h s : ℝ) (k : ℕ) :
    PowerSeries.coeff k (shiftSeries h s) =
      (risingFactorialPolynomial h k).eval (-s) / k.factorial :=
  PowerSeries.coeff_mk _ _

private theorem factorial_eq_choose_mul {n : ℕ} {ij : ℕ × ℕ} (hij : ij.1 + ij.2 = n) :
    (n.factorial : ℝ) = n.choose ij.1 * ij.1.factorial * ij.2.factorial := by
  rw [← hij, Nat.choose_symm_add]
  exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2).symm

/-- `(1 - h z)^((s + t) / h) = (1 - h z)^(s / h) (1 - h z)^(t / h)`. -/
theorem shiftSeries_add (h s t : ℝ) :
    shiftSeries h (s + t) = shiftSeries h s * shiftSeries h t := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_shiftSeries, neg_add, add_comm,
    eval_risingFactorialPolynomial_add, sum_div]
  refine sum_congr rfl fun ij hij => ?_
  have hij' := mem_antidiagonal.mp hij
  rw [coeff_shiftSeries, coeff_shiftSeries, factorial_eq_choose_mul hij']
  have hc : (n.choose ij.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by lia)).ne'
  have h1 : (ij.1.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (ij.2.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `shiftSeries h 0 = 1`. -/
theorem shiftSeries_zero (h : ℝ) : shiftSeries h 0 = 1 := by
  ext k
  rw [coeff_shiftSeries, PowerSeries.coeff_one, neg_zero]
  rcases k with _ | k
  · simp [risingFactorialPolynomial]
  · simp [risingFactorialPolynomial, prod_range_succ']

/-- `shiftSeries h h = 1 - h z`. -/
theorem shiftSeries_self (h : ℝ) :
    shiftSeries h h = 1 - PowerSeries.C h * PowerSeries.X := by
  ext k
  rw [coeff_shiftSeries, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  rcases k with _ | _ | k
  · simp [risingFactorialPolynomial]
  · simp [risingFactorialPolynomial]
  · simp [risingFactorialPolynomial, prod_range_succ']

/-- The EGF denominator `M(z) = ∑ i, w i * (1 - h z)^(s i / h)` of a finite average. -/
def egfDenominator (w s : ι → ℝ) (h : ℝ) : PowerSeries ℝ :=
  ∑ i, PowerSeries.C (w i) * shiftSeries h (s i)

/-- The coefficients of `M` are the averages of the rising factorials at zero, over `k!`. -/
theorem coeff_egfDenominator (w s : ι → ℝ) (h : ℝ) (k : ℕ) :
    PowerSeries.coeff k (egfDenominator w s h) =
      (average w s (risingFactorialPolynomial h k)).eval 0 / k.factorial := by
  simp only [egfDenominator, map_sum, PowerSeries.coeff_C_mul, coeff_shiftSeries, eval_average,
    zero_sub, sum_div, mul_div_assoc]

/-- A normalized average has `M(0) = 1`. -/
theorem constantCoeff_egfDenominator (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) :
    PowerSeries.constantCoeff (egfDenominator w s h) = 1 := by
  have h0 : risingFactorialPolynomial h 0 = C 1 := by simp [risingFactorialPolynomial]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_egfDenominator, h0,
    average_C w s hsum]
  simp

/-- For a shift in `[0,h]`, every nonconstant coefficient of `(1 - h z)^(s / h)` is
nonpositive. -/
theorem coeff_shiftSeries_nonpos {h s : ℝ} (hs : s ∈ Set.Icc 0 h) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k (shiftSeries h s) ≤ 0 := by
  rw [coeff_shiftSeries]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [risingFactorialPolynomial, prod_range_succ', eval_mul, eval_prod]
  refine mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun j _ => ?_) ?_
  · simp only [eval_add, eval_X, eval_C, Nat.cast_add, Nat.cast_one]
    nlinarith [hs.1, hs.2]
  · simp [hs.1]

/-- For shifts in `[0,h]`, every nonconstant coefficient of `M` is nonpositive. -/
theorem coeff_egfDenominator_nonpos {w s : ι → ℝ} {h : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, s i ∈ Set.Icc 0 h) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.coeff k (egfDenominator w s h) ≤ 0 := by
  simp only [egfDenominator, map_sum, PowerSeries.coeff_C_mul]
  exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i)
    (coeff_shiftSeries_nonpos (hs i) hk)

/-- A power series `1 - ∑_{k ≥ 1} c_k z^k` with all `c_k ≥ 0` has a reciprocal with
nonnegative coefficients. -/
theorem coeff_inv_nonneg_of_coeff_nonpos {φ : PowerSeries ℝ}
    (h0 : PowerSeries.constantCoeff φ = 1)
    (hφ : ∀ k, k ≠ 0 → PowerSeries.coeff k φ ≤ 0) (n : ℕ) :
    0 ≤ PowerSeries.coeff n φ⁻¹ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv, h0, inv_one]
    split_ifs with hn
    · exact zero_le_one
    rw [neg_mul, one_mul, neg_nonneg]
    refine sum_nonpos fun x hx => ?_
    split_ifs with hx2
    · have hx1 : x.1 ≠ 0 := fun h1 => by
        have := mem_antidiagonal.mp hx
        lia
      exact mul_nonpos_of_nonpos_of_nonneg (hφ _ hx1) (ih _ hx2)
    · exact le_rfl

/-- **Nonnegativity of `1 / M`.** For shifts in `[0,h]`, the reciprocal of the EGF
denominator has nonnegative coefficients. -/
theorem coeff_inv_egfDenominator_nonneg {w s : ι → ℝ} {h : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hs : ∀ i, s i ∈ Set.Icc 0 h) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (egfDenominator w s h)⁻¹ :=
  coeff_inv_nonneg_of_coeff_nonpos (constantCoeff_egfDenominator w s hsum h)
    (fun _ hk => coeff_egfDenominator_nonpos hw hs hk) n

/-! ### Differential operators of power series -/

/-- The polynomial `F(D) Xⁿ = ∑_{k ≤ n} [z^k] F · D^k Xⁿ`. -/
def diffOpRow (F : PowerSeries ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (PowerSeries.coeff k F) * derivative^[k] (X ^ n)

/-- The terminating differential operator `F(D)` on polynomials. -/
def diffOp (F : PowerSeries ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  basisTransformₗ (diffOpRow F)

/-- `F(D)` acts on monomials by its rows. -/
@[simp] theorem diffOp_X_pow (F : PowerSeries ℝ) (n : ℕ) : diffOp F (X ^ n) = diffOpRow F n := by
  simp [diffOp]

private theorem diffOpRow_eq (F : PowerSeries ℝ) (n : ℕ) :
    diffOpRow F n = ∑ ij ∈ antidiagonal n,
      C (PowerSeries.coeff ij.1 F * ij.1.factorial * n.choose ij.1) * X ^ ij.2 := by
  rw [diffOpRow, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.cast_mul, C_mul]
  ring

private theorem coeff_egfDenominator_mul_factorial (w s : ι → ℝ) (h : ℝ) (k : ℕ) :
    PowerSeries.coeff k (egfDenominator w s h) * k.factorial =
      ∑ i, w i * (risingFactorialPolynomial h k).eval (-s i) := by
  simp only [egfDenominator, map_sum, PowerSeries.coeff_C_mul, coeff_shiftSeries, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **`A G_h = G_h M(D)`** on every polynomial. -/
theorem average_basisTransform (w s : ι → ℝ) (h : ℝ) (p : ℝ[X]) :
    average w s (basisTransform (risingFactorialPolynomial h) p) =
      basisTransform (risingFactorialPolynomial h) (diffOp (egfDenominator w s h) p) := by
  have hlin : average w s ∘ₗ basisTransformₗ (risingFactorialPolynomial h) =
      basisTransformₗ (risingFactorialPolynomial h) ∘ₗ diffOp (egfDenominator w s h) := by
    apply (Polynomial.basisMonomials ℝ).ext
    intro n
    simp only [Polynomial.coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
      basisTransformₗ_apply, basisTransform_X_pow, diffOp_X_pow, diffOpRow_eq,
      basisTransform_finset_sum, basisTransform_C_mul_X_pow, average_apply,
      taylor_risingFactorialPolynomial, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ij _ => ?_
    simp only [smul_eq_C_mul, ← mul_assoc, ← C_mul, ← sum_mul, ← map_sum]
    refine congrArg (fun c => C c * risingFactorialPolynomial h ij.2) ?_
    rw [coeff_egfDenominator_mul_factorial, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  exact LinearMap.congr_fun hlin p

/-- **`T M(D) = G_h`.** -/
theorem transform_diffOp (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    transform w s hsum h (diffOp (egfDenominator w s h) p) =
      basisTransform (risingFactorialPolynomial h) p := by
  apply average_injective w s hsum
  rw [average_transform]
  exact (average_basisTransform w s h p).symm

/-- `M(D)` preserves degrees, since `T M(D) = G_h` and `T`, `G_h` preserve degrees. -/
theorem natDegree_diffOp (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    (diffOp (egfDenominator w s h) p).natDegree = p.natDegree := by
  rw [← natDegree_transform w s hsum h, transform_diffOp]
  by_cases hp : p = 0
  · simp [hp]
  · exact basisTransform_natDegree_eq (natDegree_risingFactorialPolynomial h)
      (fun n => (monic_risingFactorialPolynomial h n).ne_zero) hp

/-- `M(D)` preserves leading coefficients. -/
theorem leadingCoeff_diffOp (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    (diffOp (egfDenominator w s h) p).leadingCoeff = p.leadingCoeff := by
  rw [← leadingCoeff_transform w s hsum h, transform_diffOp, ← leadingCoeff_inverse w s hsum]
  exact leadingCoeff_transform w s hsum h p

/-- `M(D)` is bijective on polynomials. -/
theorem diffOp_bijective (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) :
    Function.Bijective (diffOp (egfDenominator w s h)) := by
  refine ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun p hp => ?_), ?_⟩
  · apply leadingCoeff_eq_zero.mp
    rw [← leadingCoeff_diffOp w s hsum h, hp, leadingCoeff_zero]
  · let S : Polynomial.Sequence ℝ :=
      ⟨fun n => diffOp (egfDenominator w s h) (X ^ n), fun n => by
        have hne : diffOp (egfDenominator w s h) (X ^ n) ≠ 0 := fun h0 => by
          have := leadingCoeff_diffOp w s hsum h (X ^ n)
          rw [h0, leadingCoeff_zero, leadingCoeff_X_pow] at this
          exact zero_ne_one this
        rw [degree_eq_natDegree hne, natDegree_diffOp w s hsum h, natDegree_X_pow]⟩
    have hspan : Submodule.span ℝ (Set.range S) = ⊤ :=
      S.span fun n => by
        change IsUnit (diffOp (egfDenominator w s h) (X ^ n)).leadingCoeff
        rw [leadingCoeff_diffOp w s hsum h, leadingCoeff_X_pow]
        exact isUnit_one
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le, Set.range_subset_iff]
    exact fun n => ⟨X ^ n, rfl⟩

/-- The operator `M(D)` as a linear equivalence of polynomials. -/
def diffOpEquiv (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) : ℝ[X] ≃ₗ[ℝ] ℝ[X] :=
  LinearEquiv.ofBijective (diffOp (egfDenominator w s h)) (diffOp_bijective w s hsum h)

/-- **`T = G_h M(D)⁻¹`.** -/
theorem transform_eq (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) (p : ℝ[X]) :
    transform w s hsum h p =
      basisTransform (risingFactorialPolynomial h) ((diffOpEquiv w s hsum h).symm p) := by
  rw [← transform_diffOp w s hsum h]
  congr 1
  exact ((diffOpEquiv w s hsum h).apply_symm_apply p).symm

/-! ### The row EGF -/

/-- **The row EGF.** `M(z) ∑ T(Xⁿ) zⁿ/n! = ∑ G_h(Xⁿ) zⁿ/n!`, i.e.
`∑ T(Xⁿ) zⁿ/n! = (1 - h z)^(-x/h) / M(z)` in `ℝ[X]⟦z⟧`. -/
theorem egfDenominator_mul_rowEGF (w s : ι → ℝ) (hsum : ∑ i, w i = 1) (h : ℝ) :
    PowerSeries.map (C : ℝ →+* ℝ[X]) (egfDenominator w s h) *
        PowerSeries.mk (fun n => C ((n.factorial : ℝ)⁻¹) * transform w s hsum h (X ^ n)) =
      PowerSeries.mk (fun n => C ((n.factorial : ℝ)⁻¹) * risingFactorialPolynomial h n) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  have hrow := transform_diffOp w s hsum h (X ^ n)
  rw [diffOp_X_pow, diffOpRow_eq, map_sum, basisTransform_X_pow] at hrow
  rw [← hrow, Finset.mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  have hij' := mem_antidiagonal.mp hij
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, linearMap_C_mul, ← mul_assoc, ← C_mul,
    ← mul_assoc, ← C_mul]
  refine congrArg (fun c => C c * transform w s hsum h (X ^ ij.2)) ?_
  rw [factorial_eq_choose_mul hij']
  have hc : (n.choose ij.1 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by lia)).ne'
  have h1 : (ij.1.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (ij.2.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Examples -/

/-- For a point mass at `c`, `M(z) = (1 - h z)^(c / h)`. -/
theorem egfDenominator_of_support {w s : ι → ℝ} (hsum : ∑ i, w i = 1) {c : ℝ}
    (hs : ∀ i, w i ≠ 0 → s i = c) (h : ℝ) : egfDenominator w s h = shiftSeries h c := by
  rw [egfDenominator]
  calc ∑ i, PowerSeries.C (w i) * shiftSeries h (s i) =
        ∑ i, PowerSeries.C (w i) * shiftSeries h c := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : w i = 0
        · simp [hi]
        · rw [hs i hi]
    _ = shiftSeries h c := by rw [← sum_mul, ← map_sum, hsum, map_one, one_mul]

/-- **Two endpoint atoms.** For `(1 - λ) δ₀ + λ δ_h`, `M(z) = 1 - λ h z`. -/
theorem egfDenominator_endpoints (h l : ℝ) :
    egfDenominator ![1 - l, l] ![0, h] h = 1 - PowerSeries.C (l * h) * PowerSeries.X := by
  simp only [egfDenominator, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    shiftSeries_zero, shiftSeries_self, map_sub, map_one, map_mul]
  ring

/-- **Three atoms.** For `h = 1` and `(δ₀ + δ_{1/2} + δ₁) / 3`, `3 M(z) - (2 - z)` is the square
root of `1 - z`, i.e. `M(z) = (2 - z + √(1 - z)) / 3`. -/
theorem egfDenominator_three_atoms :
    let M := egfDenominator ![1 / 3, 1 / 3, 1 / 3] ![0, 1 / 2, 1] 1
    (PowerSeries.C 3 * M - (2 - PowerSeries.X)) ^ 2 = 1 - PowerSeries.X ∧
      PowerSeries.constantCoeff (PowerSeries.C 3 * M - (2 - PowerSeries.X)) = 1 := by
  intro M
  have hM : PowerSeries.C 3 * M - (2 - PowerSeries.X) = shiftSeries 1 (1 / 2) := by
    simp only [M, egfDenominator, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, shiftSeries_zero]
    rw [shiftSeries_self, map_one, one_mul]
    have h13 : PowerSeries.C (3 : ℝ) * PowerSeries.C (1 / 3) = 1 := by
      rw [← map_mul]
      norm_num
    linear_combination (2 - PowerSeries.X + shiftSeries 1 (1 / 2)) * h13
  refine ⟨?_, ?_⟩
  · rw [hM, sq, ← shiftSeries_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, shiftSeries_self,
      map_one, one_mul]
  · rw [hM, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftSeries]
    simp [risingFactorialPolynomial]

/-- The three equal weights `1/3` sum to one. -/
theorem sum_three_weights :
    ∑ i, (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) i = 1 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

private theorem transform_three_atoms_of_average {n : ℕ} {q : ℝ[X]}
    (hq : ∀ x : ℝ, (q.eval x + q.eval (x - 1 / 2) + q.eval (x - 1)) / 3 =
      (risingFactorialPolynomial 1 n).eval x) :
    transform ![1 / 3, 1 / 3, 1 / 3] ![0, 1 / 2, 1] sum_three_weights 1 (X ^ n) = q := by
  rw [transform_X_pow, ← inverse_average _ _ sum_three_weights q]
  congr 1
  refine (Polynomial.funext fun x => ?_).symm
  rw [eval_average, ← hq x]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero]
  ring

/-- **Three-atom rows.** For `h = 1` and `(δ₀ + δ_{1/2} + δ₁) / 3`, the first rows are
`1`, `x + 1/2`, `x² + 2x + 7/12` and `(2x + 3)(4x² + 12x + 3) / 8`. -/
theorem transform_three_atoms :
    let T := transform ![1 / 3, 1 / 3, 1 / 3] ![0, 1 / 2, 1] sum_three_weights 1
    T (X ^ 0) = 1 ∧ T (X ^ 1) = X + C (1 / 2) ∧
      T (X ^ 2) = X ^ 2 + C 2 * X + C (7 / 12) ∧
      T (X ^ 3) = C (1 / 8) * ((C 2 * X + C 3) * (C 4 * X ^ 2 + C 12 * X + C 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply transform_three_atoms_of_average <;> intro x <;>
    simp [risingFactorialPolynomial, prod_range_succ] <;> ring

/-- **Uniform measure.** For the uniform probability measure on `[0,h]`, the row
`q = (1 / (n + 1)) d/dx [x (x + h) ⋯ (x + n h)]` satisfies `(1/h) ∫₀ʰ q(x - s) ds = (x | h)_n`,
the defining equation `A q = G_h(Xⁿ)` of the uniform basis row. The uniform measure is not a
finite average, so this identity is stated with an interval integral. -/
theorem uniform_average_derivative {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) :
    h⁻¹ * ∫ s in (0 : ℝ)..h,
        (C ((n + 1 : ℝ)⁻¹) * derivative (risingFactorialPolynomial h (n + 1))).eval (x - s) =
      (risingFactorialPolynomial h n).eval x := by
  set P := risingFactorialPolynomial h (n + 1) with hP_def
  have hint : ∫ s in (0 : ℝ)..h, (C ((n + 1 : ℝ)⁻¹) * derivative P).eval (x - s) =
      (n + 1 : ℝ)⁻¹ * P.eval x - (n + 1 : ℝ)⁻¹ * P.eval (x - h) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun y => (C ((n + 1 : ℝ)⁻¹) * derivative P).eval y) x, sub_zero]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => (n + 1 : ℝ)⁻¹ * P.eval y) (fun y _ => ?_)
      ((C ((n + 1 : ℝ)⁻¹) * derivative P).continuous.intervalIntegrable _ _)
    simpa only [eval_mul, eval_C] using (P.hasDerivAt y).const_mul ((n + 1 : ℝ)⁻¹)
  have h1 : P.eval x = (risingFactorialPolynomial h n).eval x * (x + n * h) :=
    eval_risingFactorialPolynomial_succ h x n
  have h2 : P.eval (x - h) = (x - h) * (risingFactorialPolynomial h n).eval x := by
    rw [hP_def, risingFactorialPolynomial_succ_shift]
    simp [eval_comp]
  rw [hint, h1, h2]
  field_simp
  ring

end RealRooted.PositiveInverseAverage
