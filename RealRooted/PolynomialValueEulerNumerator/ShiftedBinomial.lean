module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import RealRooted.EulerOperator.OrderNumerator.Basic
public import RealRooted.PFPolynomial
public import RealRooted.PolynomialValueEulerNumerator
import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.EulerOperator.OrderNumerator.Preservation
import RealRooted.PFPolynomial.Closure
import RealRooted.PolynomialValueEulerNumerator.Interlacing
import RealRooted.PolynomialValueEulerNumerator.PF

/-!
# Shifted binomial Euler numerators

For real `α` and `b` let `K n α b` be the numerator of
`∑ m, binom(m + n + α, n) (m + b)^n x^m = K n α b / (1 - x)^(2n+1)`, where
`binom(z, n) = z (z - 1) ⋯ (z - n + 1) / n!` (RealRooted issue #2397).  Under `-1 < α` and
`0 < b`, every `K n α b` is a Pólya-frequency polynomial if and only if `α = 0, b ≤ 2` or
`α = 1, b = 1`.  Already the nonnegativity of the two signed coefficients of `K 1 α b` and of the
top three coefficients of `K 3 α b` forces these parameters.

## Main statements

* `mk_eval_shiftedBinomialSource`: the defining series identity.
* `eval_mul_factorial_eq_sum_eulerNumerator_coeff`: the polynomial extension of the
  shifted-binomial expansion by Euler-numerator coefficients, and its reciprocity form
  `neg_one_pow_mul_eval_neg_eq_sum_eulerNumerator_coeff`.
* `polynomialValueEulerNumerator_X_add_C_mul`: multiplying the values by `m + c` is the
  order-numerator step on canonical Euler numerators.
* `shiftedBinomialNumerator_succ`: the two-step order-numerator recurrence.
* `forall_isPFPolynomial_shiftedBinomialNumerator_iff`: the parameter classification.
* `forall_isPFPolynomial_shiftedBinomialNumerator_iff_coeff` and
  `forall_isPFPolynomial_shiftedBinomialNumerator_iff_nonneg`: the rank one and three criterion.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-! ### Canonical Euler numerators -/

/-- A polynomial that multiplies `(1 - X)⁻¹ ^ (deg p + 1)` to the value series of `p` is the
canonical Euler numerator of `p`. -/
theorem eq_polynomialValueEulerNumerator_of_mul_invOneSubPow {p M : ℝ[X]}
    (h : (M : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (p.natDegree + 1)).val =
      PowerSeries.mk (polynomialValueSeq p)) :
    M = polynomialValueEulerNumerator p := by
  rw [polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow, Units.mul_left_inj] at h
  exact Polynomial.coe_inj.mp h

/-- Multiplying the values of `p` by `m + c` acts on the canonical Euler numerator by the
order-numerator step with ambient degree `deg p`. -/
theorem polynomialValueEulerNumerator_X_add_C_mul (c : ℝ) {p : ℝ[X]} (hp : p ≠ 0) :
    polynomialValueEulerNumerator ((X + C c) * p) =
      orderNumeratorStep c p.natDegree (polynomialValueEulerNumerator p) := by
  symm
  apply eq_polynomialValueEulerNumerator_of_mul_invOneSubPow
  set d := p.natDegree
  set N := polynomialValueEulerNumerator p
  have hA : PowerSeries.mk (polynomialValueSeq p) =
      (N : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val :=
    polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow p
  set A := PowerSeries.mk (polynomialValueSeq p)
  have hdeg : ((X + C c) * p).natDegree = d + 1 := by
    rw [natDegree_mul (X_add_C_ne_zero c) hp, natDegree_X_add_C, add_comm]
  have hN : (N : PowerSeries ℝ) = A * (1 - PowerSeries.X) ^ (d + 1) := by
    rw [hA, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
      (PowerSeries.invOneSubPow ℝ _).val_inv, mul_one]
  have hq : PowerSeries.mk (polynomialValueSeq ((X + C c) * p)) =
      PowerSeries.C c * A + PowerSeries.X * PowerSeries.derivative (R := ℝ) A := by
    ext n
    rcases n with _ | n
    · simp [A]
    · rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp [A]
      ring
  have hDN : PowerSeries.derivative (R := ℝ) (N : PowerSeries ℝ) =
      PowerSeries.derivative (R := ℝ) A * (1 - PowerSeries.X) ^ (d + 1) -
        ((d : PowerSeries ℝ) + 1) * A * (1 - PowerSeries.X) ^ d := by
    rw [hN, Derivation.leibniz, PowerSeries.derivative_pow, smul_eq_mul, smul_eq_mul]
    simp only [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hO : (orderNumeratorStep c d N : PowerSeries ℝ) =
      PowerSeries.mk (polynomialValueSeq ((X + C c) * p)) *
        (1 - PowerSeries.X) ^ (d + 1 + 1) := by
    have hcoe : (orderNumeratorStep c d N : PowerSeries ℝ) =
        PowerSeries.C c * (N : PowerSeries ℝ) + PowerSeries.X *
          (PowerSeries.C ((d : ℝ) + 1 - c) * (N : PowerSeries ℝ) +
          (1 - PowerSeries.X) * PowerSeries.derivative (R := ℝ) (N : PowerSeries ℝ)) := by
      simp only [orderNumeratorStep, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one, PowerSeries.derivative_coe]
    rw [hcoe, hDN, hN, hq]
    simp only [map_sub, map_add, map_natCast, map_one]
    ring
  rw [hdeg, hO, mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    (PowerSeries.invOneSubPow ℝ _).inv_val, mul_one]

/-- Polynomial extension of the shifted-binomial expansion of `p` by the coefficients of its
canonical Euler numerator: `p(x) d! = ∑ hᵢ (x + d - i)(x + d - i - 1) ⋯ (x - i + 1)`. -/
theorem eval_mul_factorial_eq_sum_eulerNumerator_coeff {p : ℝ[X]} {d : ℕ}
    (hd : p.natDegree = d) (x : ℝ) :
    p.eval x * d.factorial = ∑ i ∈ Finset.range (d + 1),
      (polynomialValueEulerNumerator p).coeff i *
        (descPochhammer ℝ d).eval (x + ((d : ℝ) - i)) := by
  subst hd
  set q : ℝ[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
      C ((polynomialValueEulerNumerator p).coeff i) *
        (descPochhammer ℝ p.natDegree).comp (X + C ((p.natDegree : ℝ) - i))
  have hpq : p * C (p.natDegree.factorial : ℝ) = q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, q, eval_finsetSum, eval_comp, eval_add,
      eval_X]
    rw [eval_nat_eq_sum_eulerNumerator_coeff_mul_choose, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show (t : ℝ) + ((p.natDegree : ℝ) - i) = ((t + p.natDegree - i : ℕ) : ℝ) by
        rw [Nat.cast_sub (by lia)]
        push_cast
        ring,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  simpa [q, eval_finsetSum] using congrArg (eval x) hpq

/-- Reciprocity for canonical Euler numerators:
`(-1)^d p(-(M + 1)) = ∑ hₖ binom(M + k, d)` for every natural number `M`. -/
theorem neg_one_pow_mul_eval_neg_eq_sum_eulerNumerator_coeff (p : ℝ[X]) (M : ℕ) :
    (-1) ^ p.natDegree * p.eval (-((M : ℝ) + 1)) = ∑ k ∈ Finset.range (p.natDegree + 1),
      (polynomialValueEulerNumerator p).coeff k * ((M + k).choose p.natDegree : ℝ) := by
  have h := eval_mul_factorial_eq_sum_eulerNumerator_coeff (p := p) rfl (-((M : ℝ) + 1))
  have hfac : (0 : ℝ) < p.natDegree.factorial := by positivity
  have hterm (k : ℕ) : (descPochhammer ℝ p.natDegree).eval
      (-((M : ℝ) + 1) + ((p.natDegree : ℝ) - k)) =
        (-1) ^ p.natDegree * (p.natDegree.factorial * ((M + k).choose p.natDegree : ℝ)) := by
    rw [descPochhammer_eval_eq_ascPochhammer,
      show -((M : ℝ) + 1) + ((p.natDegree : ℝ) - k) - p.natDegree + 1 = -((M + k : ℕ) : ℝ) by
        push_cast
        ring,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  simp only [hterm] at h
  have h' : (-1) ^ p.natDegree * p.eval (-((M : ℝ) + 1)) * p.natDegree.factorial =
      (∑ k ∈ Finset.range (p.natDegree + 1),
        (polynomialValueEulerNumerator p).coeff k * ((M + k).choose p.natDegree : ℝ)) *
          p.natDegree.factorial := by
    have hsq : ((-1 : ℝ) ^ p.natDegree) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [Finset.sum_mul]
    calc _ = (-1) ^ p.natDegree * (p.eval (-((M : ℝ) + 1)) * p.natDegree.factorial) := by ring
      _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        linear_combination ((polynomialValueEulerNumerator p).coeff k *
          (p.natDegree.factorial * ((M + k).choose p.natDegree : ℝ))) * hsq
  exact mul_right_cancel₀ hfac.ne' h'

/-! ### The shifted binomial family -/

/-- The source polynomial `binom(X + n + α, n) (X + b)^n` of the shifted-binomial numerators,
written as `(X + α + 1) ⋯ (X + α + n) / n! * (X + b)^n`. -/
def shiftedBinomialSource (n : ℕ) (α b : ℝ) : ℝ[X] :=
  C (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).comp (X + C (α + 1)) * (X + C b) ^ n

/-- The shifted-binomial numerator `K_{n,α,b}` of issue #2397: the numerator of
`∑ m, binom(m + n + α, n) (m + b)^n x^m` over `(1 - x)^(2n+1)`. -/
def shiftedBinomialNumerator (n : ℕ) (α b : ℝ) : ℝ[X] :=
  polynomialValueEulerNumerator (shiftedBinomialSource n α b)

private theorem eval_shiftedBinomialSource_asc (n : ℕ) (α b x : ℝ) :
    (shiftedBinomialSource n α b).eval x =
      (ascPochhammer ℝ n).eval (x + (α + 1)) / n.factorial * (x + b) ^ n := by
  simp only [shiftedBinomialSource, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_pow]
  ring

/-- The source takes the generalized binomial values `binom(x + n + α, n) (x + b)^n`. -/
theorem eval_shiftedBinomialSource (n : ℕ) (α b x : ℝ) :
    (shiftedBinomialSource n α b).eval x =
      (descPochhammer ℝ n).eval (x + n + α) / n.factorial * (x + b) ^ n := by
  rw [descPochhammer_eval_eq_ascPochhammer, eval_shiftedBinomialSource_asc,
    show x + n + α - n + 1 = x + (α + 1) by ring]

private theorem monic_shiftedBinomialSource (n : ℕ) (α b : ℝ) :
    ((ascPochhammer ℝ n).comp (X + C (α + 1)) * (X + C b) ^ n).Monic :=
  ((monic_ascPochhammer ℝ n).comp_X_add_C (α + 1)).mul ((monic_X_add_C b).pow n)

/-- The source is nonzero. -/
theorem shiftedBinomialSource_ne_zero (n : ℕ) (α b : ℝ) : shiftedBinomialSource n α b ≠ 0 := by
  rw [shiftedBinomialSource, mul_assoc]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (by positivity)))
    (monic_shiftedBinomialSource n α b).ne_zero

/-- The source has degree exactly `2n`. -/
theorem natDegree_shiftedBinomialSource (n : ℕ) (α b : ℝ) :
    (shiftedBinomialSource n α b).natDegree = 2 * n := by
  rw [shiftedBinomialSource, mul_assoc, natDegree_C_mul (inv_ne_zero (by positivity)),
    Monic.natDegree_mul ((monic_ascPochhammer ℝ n).comp_X_add_C (α + 1))
      ((monic_X_add_C b).pow n),
    natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, natDegree_pow,
    natDegree_X_add_C]
  ring

/-- The defining identity (9) of issue #2397:
`∑ m, binom(m + n + α, n) (m + b)^n x^m = K n α b / (1 - x)^(2n+1)`. -/
theorem mk_eval_shiftedBinomialSource (n : ℕ) (α b : ℝ) :
    PowerSeries.mk (fun m : ℕ => (shiftedBinomialSource n α b).eval (m : ℝ)) =
      (shiftedBinomialNumerator n α b : PowerSeries ℝ) *
        (PowerSeries.invOneSubPow ℝ (2 * n + 1)).val := by
  rw [shiftedBinomialNumerator, ← natDegree_shiftedBinomialSource n α b]
  exact polynomialValueSeries_eq_eulerNumerator_mul_invOneSubPow _

/-- The numerator has degree at most `2n`. -/
theorem natDegree_shiftedBinomialNumerator_le (n : ℕ) (α b : ℝ) :
    (shiftedBinomialNumerator n α b).natDegree ≤ 2 * n :=
  (natDegree_polynomialValueEulerNumerator_le _).trans
    (natDegree_shiftedBinomialSource n α b).le

/-- Coefficient extraction from the defining identity: each coefficient of `K n α b` is a
finite combination of source values. -/
theorem coeff_shiftedBinomialNumerator (n : ℕ) (α b : ℝ) (i : ℕ) :
    (shiftedBinomialNumerator n α b).coeff i =
      ∑ x ∈ Finset.antidiagonal i, (shiftedBinomialSource n α b).eval (x.1 : ℝ) *
        PowerSeries.coeff x.2 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (2 * n + 1)) := by
  have h : (shiftedBinomialNumerator n α b : PowerSeries ℝ) =
      PowerSeries.mk (fun m : ℕ => (shiftedBinomialSource n α b).eval (m : ℝ)) *
        (1 - PowerSeries.X) ^ (2 * n + 1) := by
    rw [mk_eval_shiftedBinomialSource, mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow ℝ _).val_inv,
      mul_one]
  rw [← Polynomial.coeff_coe, h, PowerSeries.coeff_mul]
  simp

/-- The constant coefficient of `K n α b` is the source value at `0`. -/
theorem coeff_zero_shiftedBinomialNumerator (n : ℕ) (α b : ℝ) :
    (shiftedBinomialNumerator n α b).coeff 0 = (shiftedBinomialSource n α b).eval 0 := by
  simp [coeff_shiftedBinomialNumerator]

/-- For fixed `n`, `α` and `i`, the `i`-th coefficient of `K n α b` is continuous in `b`. -/
theorem continuous_coeff_shiftedBinomialNumerator (n : ℕ) (α : ℝ) (i : ℕ) :
    Continuous fun b => (shiftedBinomialNumerator n α b).coeff i := by
  simp_rw [coeff_shiftedBinomialNumerator, eval_shiftedBinomialSource_asc]
  fun_prop

/-- At rank zero every numerator is `1`. -/
@[simp]
theorem shiftedBinomialNumerator_zero (α b : ℝ) : shiftedBinomialNumerator 0 α b = 1 := by
  simp [shiftedBinomialNumerator, shiftedBinomialSource]

/-- The source recurrence
`binom(m+n+1+α, n+1) (m+b)^(n+1) = (m+n+1+α)(m+b) binom(m+n+α, n) (m+b)^n / (n+1)`. -/
theorem shiftedBinomialSource_succ (n : ℕ) (α b : ℝ) :
    shiftedBinomialSource (n + 1) α b = C ((n : ℝ) + 1)⁻¹ *
      ((X + C ((n : ℝ) + 1 + α)) * ((X + C b) * shiftedBinomialSource n α b)) := by
  have h1 : ((n + 1).factorial : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹ * (n.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    push_cast
    ring
  have h2 : C ((n : ℝ) + 1 + α) = C (α + 1) + (n : ℝ[X]) := by
    rw [← C_eq_natCast, ← C_add]
    ring_nf
  rw [shiftedBinomialSource, shiftedBinomialSource, ascPochhammer_succ_right, mul_comp,
    add_comp, X_comp, natCast_comp, h1, C_mul, h2, pow_succ]
  ring

/-- The order-numerator recurrence
`K (n+1) α b = O_{n+1+α, 2n+1} O_{b, 2n} K n α b / (n + 1)`. -/
theorem shiftedBinomialNumerator_succ (n : ℕ) (α b : ℝ) :
    shiftedBinomialNumerator (n + 1) α b =
      C ((n : ℝ) + 1)⁻¹ * orderNumeratorStep ((n : ℝ) + 1 + α) (2 * n + 1)
        (orderNumeratorStep b (2 * n) (shiftedBinomialNumerator n α b)) := by
  have hs := shiftedBinomialSource_ne_zero n α b
  have hbs : (X + C b) * shiftedBinomialSource n α b ≠ 0 := mul_ne_zero (X_add_C_ne_zero b) hs
  have hdeg : ((X + C b) * shiftedBinomialSource n α b).natDegree = 2 * n + 1 := by
    rw [natDegree_mul (X_add_C_ne_zero b) hs, natDegree_X_add_C, natDegree_shiftedBinomialSource]
    ring
  rw [shiftedBinomialNumerator, shiftedBinomialSource_succ,
    polynomialValueEulerNumerator_C_mul (by positivity),
    polynomialValueEulerNumerator_X_add_C_mul _ hbs, hdeg,
    polynomialValueEulerNumerator_X_add_C_mul _ hs, natDegree_shiftedBinomialSource,
    shiftedBinomialNumerator]

/-- Formula (12) of issue #2397 for the rank one numerator. -/
theorem shiftedBinomialNumerator_one (α b : ℝ) :
    shiftedBinomialNumerator 1 α b =
      C ((α + 1) * b) + C (α + 2 - (2 * α + 1) * b) * X + C (α * (b - 1)) * X ^ 2 := by
  have hd : (shiftedBinomialSource 1 α b).natDegree = 2 := natDegree_shiftedBinomialSource 1 α b
  have key := eval_mul_factorial_eq_sum_eulerNumerator_coeff hd
  have h0 := key 0
  have h1 := key 1
  have hm := key (-1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.prod_range_zero, eval_shiftedBinomialSource_asc,
    ascPochhammer_one, eval_X] at h0 h1 hm
  norm_num at h0 h1 hm
  ext k
  rcases k with _ | _ | _ | k <;>
    simp only [shiftedBinomialNumerator, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    norm_num
  · linarith
  · linarith
  · linarith
  · exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_shiftedBinomialNumerator_le 1 α b).trans_lt (by lia))

/-- Reciprocity at rank three and `m = -2`: `h₅ + 7 h₆ = binom(α + 1, 3) (b - 2)^3`. -/
theorem shiftedBinomialNumerator_three_coeff_five_six (α b : ℝ) :
    (shiftedBinomialNumerator 3 α b).coeff 5 + 7 * (shiftedBinomialNumerator 3 α b).coeff 6 =
      (α - 1) * α * (α + 1) / 6 * (b - 2) ^ 3 := by
  have h := eval_mul_factorial_eq_sum_eulerNumerator_coeff
    (natDegree_shiftedBinomialSource 3 α b) (-2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.prod_range_zero, eval_shiftedBinomialSource_asc,
    ascPochhammer_succ_eval, ascPochhammer_zero, eval_one] at h
  norm_num at h
  simp only [shiftedBinomialNumerator]
  linarith

/-- Reciprocity at rank three and `m = -3`: `h₄ + 7 h₅ + 28 h₆ = binom(α, 3) (b - 3)^3`. -/
theorem shiftedBinomialNumerator_three_coeff_four_five_six (α b : ℝ) :
    (shiftedBinomialNumerator 3 α b).coeff 4 + 7 * (shiftedBinomialNumerator 3 α b).coeff 5 +
        28 * (shiftedBinomialNumerator 3 α b).coeff 6 =
      (α - 2) * (α - 1) * α / 6 * (b - 3) ^ 3 := by
  have h := eval_mul_factorial_eq_sum_eulerNumerator_coeff
    (natDegree_shiftedBinomialSource 3 α b) (-3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, descPochhammer_eval_eq_prod_range,
    Finset.prod_range_succ, Finset.prod_range_zero, eval_shiftedBinomialSource_asc,
    ascPochhammer_succ_eval, ascPochhammer_zero, eval_one] at h
  norm_num at h
  simp only [shiftedBinomialNumerator]
  linarith

/-! ### Necessity -/

/-- Necessity in issue #2397: if `-1 < α` and the coefficients of degrees `1, 2` of `K 1 α b`
and of degrees `4, 5, 6` of `K 3 α b` are nonnegative, then `α = 0, b ≤ 2` or `α = b = 1`. -/
theorem shiftedBinomial_params_of_coeff_nonneg {α b : ℝ} (hα : -1 < α)
    (h11 : 0 ≤ (shiftedBinomialNumerator 1 α b).coeff 1)
    (h12 : 0 ≤ (shiftedBinomialNumerator 1 α b).coeff 2)
    (h34 : 0 ≤ (shiftedBinomialNumerator 3 α b).coeff 4)
    (h35 : 0 ≤ (shiftedBinomialNumerator 3 α b).coeff 5)
    (h36 : 0 ≤ (shiftedBinomialNumerator 3 α b).coeff 6) :
    (α = 0 ∧ b ≤ 2) ∨ (α = 1 ∧ b = 1) := by
  have hm2 := shiftedBinomialNumerator_three_coeff_five_six α b
  have hm3 := shiftedBinomialNumerator_three_coeff_four_five_six α b
  rw [shiftedBinomialNumerator_one] at h11 h12
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h11 h12
  norm_num at h11 h12
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · exfalso
    have hb1 : b ≤ 1 := by nlinarith
    have hprod : 0 < (α - 1) * α * (α + 1) :=
      mul_pos (mul_pos_of_neg_of_neg (by linarith) hneg) (by linarith)
    have hcube : (b - 2) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
    have := mul_neg_of_pos_of_neg (div_pos hprod (by norm_num : (0 : ℝ) < 6)) hcube
    linarith
  · exact .inl ⟨rfl, by linarith⟩
  · have hb1 : 1 ≤ b := by nlinarith
    have hα1 : α ≤ 1 := by nlinarith
    rcases hα1.lt_or_eq with hlt | rfl
    · exfalso
      have hb3 : b < 3 := by nlinarith
      have hprod : 0 < (α - 2) * (α - 1) * α :=
        mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hpos
      have hcube : (b - 3) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
      have := mul_neg_of_pos_of_neg (div_pos hprod (by norm_num : (0 : ℝ) < 6)) hcube
      linarith
    · exact .inr ⟨rfl, by linarith⟩

/-! ### Sufficiency -/

private theorem isPF_natDegree_shiftedBinomialNumerator_zero {b : ℝ} (hb0 : 0 < b)
    (hb2 : b < 2) (n : ℕ) :
    IsPFPolynomial (shiftedBinomialNumerator n 0 b) ∧
      (shiftedBinomialNumerator n 0 b).natDegree = n := by
  induction n with
  | zero => simpa using IsPFPolynomial.of_C_nonneg zero_le_one
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hK : shiftedBinomialNumerator 1 0 b = C (2 - b) * X + C b := by
        rw [shiftedBinomialNumerator_one]
        simp only [zero_add, one_mul, mul_zero, zero_mul, map_zero]
        ring
      rw [hK]
      refine ⟨IsPFPolynomial.of_realRooted_nonneg (fun k => ?_)
        (Splits.of_natDegree_le_one (by compute_degree!)), natDegree_linear (by linarith)⟩
      rcases k with _ | _ | k <;> simp [coeff_C, coeff_X] <;> linarith
    · obtain ⟨hpf, hdeg⟩ := ih
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hc0 : (shiftedBinomialNumerator n 0 b).coeff 0 ≠ 0 := by
        rw [coeff_zero_shiftedBinomialNumerator, eval_shiftedBinomialSource_asc,
          zero_add, zero_add, ascPochhammer_eval_one]
        field_simp
        positivity
      have hbound : (n : ℝ) < ((2 * n : ℕ) : ℝ) + 1 - b := by
        push_cast
        linarith
      set P := orderNumeratorStep b (2 * n) (shiftedBinomialNumerator n 0 b)
      have hP : IsPFPolynomial P := orderNumeratorStep_isPF_strict hn hpf hdeg hc0 hb0 hbound
      have hPdeg : P.natDegree = n + 1 := orderNumeratorStep_natDegree_strict hn hdeg hbound
      have hP0 : P.coeff 0 ≠ 0 := by simp [P, hb0.ne', hc0]
      have htight : ((2 * n + 1 : ℕ) : ℝ) + 1 - ((n : ℝ) + 1 + 0) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [shiftedBinomialNumerator_succ]
      refine ⟨(orderNumeratorStep_isPF_tight (by lia) hP hPdeg hP0 (by positivity)
        htight).const_mul (by positivity), ?_⟩
      rw [natDegree_C_mul (by positivity),
        orderNumeratorStep_natDegree_tight (by lia) hP hPdeg (by positivity) htight]

/-- Sufficiency for `α = 0` and `0 ≤ b ≤ 2`, including both endpoints by coefficientwise
closure of the Pólya-frequency locus. -/
theorem isPFPolynomial_shiftedBinomialNumerator_zero {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    (n : ℕ) : IsPFPolynomial (shiftedBinomialNumerator n 0 b) := by
  have hsub : Set.Ioo (0 : ℝ) 2 ⊆ {b | IsPFPolynomial (shiftedBinomialNumerator n 0 b)} :=
    fun b hb => (isPF_natDegree_shiftedBinomialNumerator_zero hb.1 hb.2 n).1
  have h := (isClosed_isPFPolynomial (fun b => shiftedBinomialNumerator n 0 b)
    (continuous_coeff_shiftedBinomialNumerator n 0)).closure_subset_iff.mpr hsub
  rw [closure_Ioo (by norm_num)] at h
  exact h ⟨hb0, hb2⟩

/-- Identity (13) of issue #2397: for `n ≥ 1`, `K n 0 0 = X * K n 1 1`. -/
theorem shiftedBinomialNumerator_zero_zero {n : ℕ} (hn : 1 ≤ n) :
    shiftedBinomialNumerator n 0 0 = X * shiftedBinomialNumerator n 1 1 := by
  symm
  apply eq_polynomialValueEulerNumerator_of_mul_invOneSubPow
  rw [natDegree_shiftedBinomialSource, Polynomial.coe_mul, Polynomial.coe_X, mul_assoc,
    ← mk_eval_shiftedBinomialSource]
  ext m
  rcases m with _ | m
  · simp [eval_shiftedBinomialSource_asc, zero_pow (by lia : n ≠ 0)]
  · rw [PowerSeries.coeff_succ_X_mul]
    simp only [PowerSeries.coeff_mk, polynomialValueSeq_apply, eval_shiftedBinomialSource_asc]
    push_cast
    ring_nf

/-- Sufficiency for `α = b = 1`. -/
theorem isPFPolynomial_shiftedBinomialNumerator_one_one (n : ℕ) :
    IsPFPolynomial (shiftedBinomialNumerator n 1 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using IsPFPolynomial.of_C_nonneg zero_le_one
  · refine (isPFPolynomial_shiftedBinomialNumerator_zero le_rfl (by norm_num) n
      ).of_X_sub_C_mul_factor (u := 0) ?_
    rw [shiftedBinomialNumerator_zero_zero hn, C_0, sub_zero]

/-! ### Classification -/

/-- **Theorem 2 of issue #2397.**  For `-1 < α` and `0 < b`, every shifted-binomial numerator
`K n α b` is a Pólya-frequency polynomial if and only if `α = 0, b ≤ 2` or `α = b = 1`. -/
theorem forall_isPFPolynomial_shiftedBinomialNumerator_iff {α b : ℝ} (hα : -1 < α)
    (hb : 0 < b) :
    (∀ n, IsPFPolynomial (shiftedBinomialNumerator n α b)) ↔
      (α = 0 ∧ b ≤ 2) ∨ (α = 1 ∧ b = 1) := by
  refine ⟨fun h => shiftedBinomial_params_of_coeff_nonneg hα ((h 1).hasNonnegCoeffs 1)
    ((h 1).hasNonnegCoeffs 2) ((h 3).hasNonnegCoeffs 4) ((h 3).hasNonnegCoeffs 5)
    ((h 3).hasNonnegCoeffs 6), ?_⟩
  rintro (⟨rfl, hb2⟩ | ⟨rfl, rfl⟩)
  · exact isPFPolynomial_shiftedBinomialNumerator_zero hb.le hb2
  · exact isPFPolynomial_shiftedBinomialNumerator_one_one

/-- **Corollary of issue #2397**, coefficient form: under `-1 < α` and `0 < b`, all rows are
PF if and only if the coefficients of degrees `1, 2` in rank one and `4, 5, 6` in rank three
are nonnegative. -/
theorem forall_isPFPolynomial_shiftedBinomialNumerator_iff_coeff {α b : ℝ} (hα : -1 < α)
    (hb : 0 < b) :
    (∀ n, IsPFPolynomial (shiftedBinomialNumerator n α b)) ↔
      0 ≤ (shiftedBinomialNumerator 1 α b).coeff 1 ∧
        0 ≤ (shiftedBinomialNumerator 1 α b).coeff 2 ∧
          0 ≤ (shiftedBinomialNumerator 3 α b).coeff 4 ∧
            0 ≤ (shiftedBinomialNumerator 3 α b).coeff 5 ∧
              0 ≤ (shiftedBinomialNumerator 3 α b).coeff 6 := by
  refine ⟨fun h => ⟨(h 1).hasNonnegCoeffs 1, (h 1).hasNonnegCoeffs 2, (h 3).hasNonnegCoeffs 4,
    (h 3).hasNonnegCoeffs 5, (h 3).hasNonnegCoeffs 6⟩, fun ⟨h11, h12, h34, h35, h36⟩ => ?_⟩
  exact (forall_isPFPolynomial_shiftedBinomialNumerator_iff hα hb).mpr
    (shiftedBinomial_params_of_coeff_nonneg hα h11 h12 h34 h35 h36)

/-- **Corollary of issue #2397**: under `-1 < α` and `0 < b`, all rows are PF if and only if
rows one and three have nonnegative coefficients. -/
theorem forall_isPFPolynomial_shiftedBinomialNumerator_iff_nonneg {α b : ℝ} (hα : -1 < α)
    (hb : 0 < b) :
    (∀ n, IsPFPolynomial (shiftedBinomialNumerator n α b)) ↔
      HasNonnegCoeffs (shiftedBinomialNumerator 1 α b) ∧
        HasNonnegCoeffs (shiftedBinomialNumerator 3 α b) := by
  refine ⟨fun h => ⟨(h 1).hasNonnegCoeffs, (h 3).hasNonnegCoeffs⟩, fun ⟨h1, h3⟩ => ?_⟩
  exact (forall_isPFPolynomial_shiftedBinomialNumerator_iff_coeff hα hb).mpr
    ⟨h1 1, h1 2, h3 4, h3 5, h3 6⟩

end RealRooted
