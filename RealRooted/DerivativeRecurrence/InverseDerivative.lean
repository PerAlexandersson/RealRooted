module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import RealRooted.DerivativeRecurrence.Degree

/-!
# Inverse-derivative recurrences for finite positive mixtures

This module formalizes the inverse-derivative construction of RealRooted issue #2736
(Sections 2 and 3), which supplies real positive root branches of a polynomial family even
when many of its roots are nonreal.

Fix `0 < θ < 2`, `k ≥ 1`, positive weights `aⱼ` and positive parameters `λⱼ` (repeated values
allowed).  Put `A(v) = θ + (2 - θ) v²`, `h(v) = ∏ⱼ (1 + λⱼ v)`,
`T₁(v) = ∑ⱼ aⱼ λⱼ (∏_{ℓ ≠ j} (1 + λ_ℓ v))²` and, for `m ≥ 1`,
`T_{m+1} = ((m + 1) v A h' + (2m - 1) v h A' - (mθ + 1) h A) T_m - v h A T_m'`.
To avoid a junk value at `0`, the Lean sequence is **shifted by one**:
`num θ a lam n = T_{n+1}` and `derivFn θ a lam n = G_{n+1}`, where
`G_m(v) = v^{mθ+1} T_m(v) / (h(v)^{m+1} A(v)^{2m-1})`.

## Main results

* `num_natDegree_and_leadingCoeff_pos`, `num_natDegree_add_four`:
  `deg T_m = (k + 2) m + k - 4` with positive leading coefficient (only `θ < 2` is needed).
* `hasDerivAt_slice`, `exists_slice_inverse`: the slice `x = S_θ(v) = v^{-θ} - v^{2-θ}` is a
  differentiable decreasing bijection `(0, ∞) → ℝ` with a continuous inverse.
* `hasDerivAt_mixture`, `hasDerivAt_derivFn`, `iteratedDeriv_mixture_comp`,
  `exists_iteratedDeriv_mixture_eq`: for `U(v) = ∑ⱼ aⱼ / (1 + λⱼ v)`,
  `d^m/dx^m U(v(x)) = v^{mθ+1} T_m(v) / (h(v)^{m+1} A(v)^{2m-1})` for `m ≥ 1`.
* `tendsto_derivFn_nhdsGT_zero`, `tendsto_derivFn_atTop`: these derivatives tend to zero at
  both real infinities (`v → 0+` and `v → ∞`).
* `exists_interlacing_pos_roots_num_succ`, `exists_pos_roots_num`: Rolle's theorem gives at
  least `m - 1` distinct positive roots of `T_m`, and `m` positive roots of `T_{m+1}`
  interlacing any `m - 1` positive roots of `T_m`.

The parameter window `1 - θ/2 ≤ λⱼ² ≤ 2/θ` is not needed for these statements; it enters only
the boundary certificate for the exact root count, which is in `InverseDerivativeCert`.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted.InverseDerivative

variable {k : ℕ}

/-- The quadratic factor `A(v) = θ + (2 - θ) v ^ 2`. -/
def quadA (θ : ℝ) : ℝ[X] := C θ + C (2 - θ) * X ^ 2

/-- The pole product `h(v) = ∏ⱼ (1 + λⱼ v)`. -/
def poleProd (lam : Fin k → ℝ) : ℝ[X] := ∏ j, (1 + C (lam j) * X)

/-- The seed `T₁(v) = ∑ⱼ aⱼ λⱼ (∏_{ℓ ≠ j} (1 + λ_ℓ v)) ^ 2`. -/
def seed (a lam : Fin k → ℝ) : ℝ[X] :=
  ∑ j, C (a j * lam j) * (∏ l ∈ Finset.univ.erase j, (1 + C (lam l) * X)) ^ 2

/-- The inverse-derivative numerators, **shifted by one**: `num θ a lam n = T_{n+1}`, where
`T₁ = seed a lam` and, for `m ≥ 1`,
`T_{m+1} = ((m + 1) v A h' + (2m - 1) v h A' - (mθ + 1) h A) T_m - v h A T_m'`. -/
def num (θ : ℝ) (a lam : Fin k → ℝ) : ℕ → ℝ[X]
  | 0 => seed a lam
  | n + 1 =>
    (C ((n : ℝ) + 2) * X * quadA θ * derivative (poleProd lam) +
        C (2 * (n : ℝ) + 1) * X * poleProd lam * derivative (quadA θ) -
        C (((n : ℝ) + 1) * θ + 1) * poleProd lam * quadA θ) * num θ a lam n -
      X * poleProd lam * quadA θ * derivative (num θ a lam n)

/-- The Euler operator `X * D` multiplies the coefficient of `X ^ i` by `i`. -/
private lemma coeff_X_mul_derivative (p : ℝ[X]) (i : ℕ) :
    (X * derivative p).coeff i = i * p.coeff i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma natDegree_X_mul_derivative_le {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    (X * derivative p).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_X_mul_derivative, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), mul_zero]

private lemma natDegree_linear_le (c : ℝ) : (1 + C c * X).natDegree ≤ 1 := by
  compute_degree

private lemma natDegree_poleProd_le (lam : Fin k → ℝ) : (poleProd lam).natDegree ≤ k := by
  unfold poleProd
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ natDegree_linear_le (lam j)

private lemma coeff_poleProd (lam : Fin k → ℝ) : (poleProd lam).coeff k = ∏ j, lam j := by
  have h := coeff_prod_of_natDegree_le (s := Finset.univ) (fun j ↦ 1 + C (lam j) * X) 1
    fun j _ ↦ natDegree_linear_le (lam j)
  simpa [poleProd, coeff_one, coeff_C_mul_X] using h

private lemma natDegree_quadA_le (θ : ℝ) : (quadA θ).natDegree ≤ 2 := by
  unfold quadA
  compute_degree

private lemma coeff_quadA (θ : ℝ) : (quadA θ).coeff 2 = 2 - θ := by
  rw [quadA, coeff_add, coeff_C, coeff_C_mul_X_pow]
  simp

private lemma natDegree_erase_le (lam : Fin k → ℝ) (j : Fin k) :
    (∏ l ∈ Finset.univ.erase j, (1 + C (lam l) * X)).natDegree ≤ k - 1 := by
  refine (natDegree_prod_le _ _).trans ?_
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ.erase j) ↦ natDegree_linear_le (lam l)
  simpa [Finset.card_erase_of_mem] using h

private lemma coeff_erase (lam : Fin k → ℝ) (j : Fin k) :
    (∏ l ∈ Finset.univ.erase j, (1 + C (lam l) * X)).coeff (k - 1) =
      ∏ l ∈ Finset.univ.erase j, lam l := by
  have h := coeff_prod_of_natDegree_le (s := Finset.univ.erase j)
    (fun l ↦ 1 + C (lam l) * X) 1 fun l _ ↦ natDegree_linear_le (lam l)
  simpa [Finset.card_erase_of_mem, coeff_one, coeff_C_mul_X] using h

private lemma natDegree_seed_le (a lam : Fin k → ℝ) : (seed a lam).natDegree ≤ 2 * (k - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (natDegree_erase_le lam j))

private lemma coeff_seed (a lam : Fin k → ℝ) :
    (seed a lam).coeff (2 * (k - 1)) =
      ∑ j, a j * lam j * (∏ l ∈ Finset.univ.erase j, lam l) ^ 2 := by
  rw [seed, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, pow_two, two_mul,
    coeff_mul_add_of_natDegree_le (natDegree_erase_le lam j) (natDegree_erase_le lam j),
    coeff_erase, pow_two]

private lemma natDegree_poleProd_mul_quadA_le (θ : ℝ) (lam : Fin k → ℝ) :
    (poleProd lam * quadA θ).natDegree ≤ k + 2 :=
  natDegree_mul_le.trans (add_le_add (natDegree_poleProd_le lam) (natDegree_quadA_le θ))

/-- **Degree and leading coefficient** of the inverse-derivative numerators (issue #2736,
Section 2): for `k ≥ 1`, `θ < 2` and positive `aⱼ`, `λⱼ`, the polynomial
`T_{n+1} = num θ a lam n` has degree `2 (k - 1) + (k + 2) n = (k + 2)(n + 1) + k - 4` and a
positive leading coefficient. -/
theorem num_natDegree_and_leadingCoeff_pos {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    (num θ a lam n).natDegree = 2 * (k - 1) + (k + 2) * n ∧
      0 < (num θ a lam n).leadingCoeff := by
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ ↦ hlam j
  have hpos : 0 < (num θ a lam 0).coeff (2 * (k - 1)) := by
    rw [num, coeff_seed]
    refine Finset.sum_pos (fun j _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    have := Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase j) ↦ hlam l
    have := ha j
    have := hlam j
    positivity
  have hP0 : num θ a lam 0 ≠ 0 := fun h ↦ by simp [h] at hpos
  have h0 : (num θ a lam 0).natDegree = 2 * (k - 1) :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_seed_le a lam) hpos.ne'
  have hXH := natDegree_X_mul_derivative_le (natDegree_poleProd_le lam)
  have hXQ := natDegree_X_mul_derivative_le (natDegree_quadA_le θ)
  have hHQ := natDegree_poleProd_mul_quadA_le θ lam
  refine derivativeRecurrence_natDegree_eq_and_leadingCoeff_pos (P := num θ a lam)
    (A := fun _ ↦ -(X * (poleProd lam * quadA θ)))
    (B := fun n ↦ C ((n : ℝ) + 2) * (X * derivative (poleProd lam) * quadA θ) +
      C (2 * (n : ℝ) + 1) * (poleProd lam * (X * derivative (quadA θ))) -
      C (((n : ℝ) + 1) * θ + 1) * (poleProd lam * quadA θ)) (d := k + 2)
    (fun n ↦ by rw [num]; ring) (fun _ ↦ ?_) (fun _ ↦ ?_) hP0 h0 hpos (fun n ↦ ?_) n
  · rw [natDegree_neg]
    exact natDegree_mul_le.trans (by linarith [natDegree_X_le (R := ℝ)])
  · refine natDegree_sub_le_of_le (natDegree_add_le_of_degree_le ?_ ?_) ?_ |>.trans
      (max_self _).le
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add hXH
        (natDegree_quadA_le θ)))
    · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add
        (natDegree_poleProd_le lam) hXQ))
    · exact (natDegree_C_mul_le _ _).trans hHQ
  · have hAc : (-(X * (poleProd lam * quadA θ))).coeff (k + 2 + 1) =
        -((∏ j, lam j) * (2 - θ)) := by
      rw [coeff_neg, show k + 2 + 1 = 1 + (k + 2) by ring,
        coeff_mul_add_of_natDegree_le natDegree_X_le hHQ, coeff_X_one,
        coeff_mul_add_of_natDegree_le (natDegree_poleProd_le lam) (natDegree_quadA_le θ),
        coeff_poleProd, coeff_quadA, one_mul]
    have hBc : (C ((n : ℝ) + 2) * (X * derivative (poleProd lam) * quadA θ) +
        C (2 * (n : ℝ) + 1) * (poleProd lam * (X * derivative (quadA θ))) -
        C (((n : ℝ) + 1) * θ + 1) * (poleProd lam * quadA θ)).coeff (k + 2) =
        (∏ j, lam j) * (2 - θ) * ((n + 2) * k + 2 * (2 * n + 1) - ((n + 1) * θ + 1)) := by
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_mul_add_of_natDegree_le hXH (natDegree_quadA_le θ),
        coeff_mul_add_of_natDegree_le (natDegree_poleProd_le lam) hXQ,
        coeff_mul_add_of_natDegree_le (natDegree_poleProd_le lam) (natDegree_quadA_le θ),
        coeff_X_mul_derivative, coeff_X_mul_derivative, coeff_poleProd, coeff_quadA]
      push_cast
      ring
    rw [hAc, hBc]
    have hcast : ((2 * (k - 1) + (k + 2) * n : ℕ) : ℝ) = 2 * ((k : ℝ) - 1) + (k + 2) * n := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by lia : 1 ≤ k)]
      push_cast
      ring
    rw [hcast]
    have h2 : 0 < 2 - θ := by linarith
    have h3 : 0 < ((n : ℝ) + 1) * (2 - θ) + 1 := by positivity
    have := mul_pos (mul_pos hΛ h2) h3
    linear_combination this

/-- `num_natDegree_and_leadingCoeff_pos` in the indexing of issue #2736:
`deg T_m + 4 = (k + 2) m + k` for `m = n + 1`. -/
theorem num_natDegree_add_four {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : θ < 2)
    (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    (num θ a lam n).natDegree + 4 = (k + 2) * (n + 1) + k := by
  rw [(num_natDegree_and_leadingCoeff_pos hk hθ ha hlam n).1]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  ring

/-- The inverse derivatives, **shifted by one**: `derivFn θ a lam n v` is
`G_{n+1}(v) = v^{(n+1)θ + 1} T_{n+1}(v) / (h(v)^{n+2} A(v)^{2n+1})`, written with
`v^{(n+1)θ + 1} = (v^θ)^{n+1} v`. -/
def derivFn (θ : ℝ) (a lam : Fin k → ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (v ^ θ) ^ (n + 1) * v * (num θ a lam n).eval v /
    ((poleProd lam).eval v ^ (n + 2) * (quadA θ).eval v ^ (2 * n + 1))

/-- `derivFn` in real-power form: `G_{n+1}(v) = v^{(n+1)θ+1} T_{n+1}(v) / (h^{n+2} A^{2n+1})`. -/
theorem derivFn_eq_rpow {θ v : ℝ} (a lam : Fin k → ℝ) (n : ℕ) (hv : 0 < v) :
    derivFn θ a lam n v = v ^ (((n : ℝ) + 1) * θ + 1) * (num θ a lam n).eval v /
      ((poleProd lam).eval v ^ (n + 2) * (quadA θ).eval v ^ (2 * n + 1)) := by
  rw [derivFn, Real.rpow_add_one hv.ne', show ((n : ℝ) + 1) * θ = θ * ((n + 1 : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_mul_natCast hv.le]

/-- **Derivative recurrence** of the inverse derivatives (issue #2736, Section 3):
`G_{n+1}' = -(A / v^{θ+1}) G_{n+2}`, i.e. `G_{n+2} = (d/dx) G_{n+1}` for `x = S_θ(v)`. -/
theorem hasDerivAt_derivFn {θ v : ℝ} (a lam : Fin k → ℝ) (n : ℕ) (hv : 0 < v)
    (hh : (poleProd lam).eval v ≠ 0) (hA : (quadA θ).eval v ≠ 0) :
    HasDerivAt (derivFn θ a lam n)
      (-(quadA θ).eval v / (v ^ θ * v) * derivFn θ a lam (n + 1) v) v := by
  have hw := (Real.hasDerivAt_rpow_const (p := θ) (Or.inl hv.ne')).fun_pow (n + 1)
  have hnum := (hw.fun_mul (hasDerivAt_id' v)).fun_mul ((num θ a lam n).hasDerivAt v)
  have hden := (((poleProd lam).hasDerivAt v).fun_pow (n + 2)).fun_mul
    (((quadA θ).hasDerivAt v).fun_pow (2 * n + 1))
  have hden0 : (poleProd lam).eval v ^ (n + 2) * (quadA θ).eval v ^ (2 * n + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hA)
  have hw0 : v ^ θ ≠ 0 := (Real.rpow_pos_of_pos hv θ).ne'
  convert hnum.fun_div hden hden0 using 1
  · rfl
  rw [Real.rpow_sub_one hv.ne']
  simp only [derivFn, num, eval_sub, eval_add, eval_mul, eval_C, eval_X, Nat.add_sub_cancel,
    show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring]
  push_cast
  field_simp
  ring

/-- The slice `x = S_θ(v) = v^{-θ} - v^{2-θ}`. -/
def slice (θ v : ℝ) : ℝ := v ^ (-θ) - v ^ (2 - θ)

/-- The finite positive mixture `U(v) = ∑ⱼ aⱼ / (1 + λⱼ v)`. -/
def mixture (a lam : Fin k → ℝ) (v : ℝ) : ℝ := ∑ j, a j / (1 + lam j * v)

/-- The quadratic factor is positive for `0 < θ < 2`. -/
theorem eval_quadA_pos {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (v : ℝ) : 0 < (quadA θ).eval v := by
  have : 0 ≤ (2 - θ) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg v)
  simp only [quadA, eval_add, eval_C, eval_mul, eval_pow, eval_X]
  linarith

/-- The pole product is positive at positive arguments when all `λⱼ` are positive. -/
theorem eval_poleProd_pos {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) {v : ℝ} (hv : 0 < v) :
    0 < (poleProd lam).eval v := by
  rw [poleProd, eval_prod]
  refine Finset.prod_pos fun j _ ↦ ?_
  have := mul_pos (hlam j) hv
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
  linarith

/-- The derivative of the slice: `S_θ'(v) = -A(v) / v^{θ+1}`. -/
theorem hasDerivAt_slice {θ v : ℝ} (hv : 0 < v) :
    HasDerivAt (slice θ) (-(quadA θ).eval v / (v ^ θ * v)) v := by
  have h1 := Real.hasDerivAt_rpow_const (p := -θ) (Or.inl hv.ne')
  have h2 := Real.hasDerivAt_rpow_const (p := 2 - θ) (Or.inl hv.ne')
  convert h1.fun_sub h2 using 1
  · rfl
  have hw0 : v ^ θ ≠ 0 := (Real.rpow_pos_of_pos hv θ).ne'
  rw [Real.rpow_sub_one hv.ne', Real.rpow_sub_one hv.ne', Real.rpow_neg hv.le,
    Real.rpow_sub hv, Real.rpow_two]
  simp only [quadA, eval_add, eval_C, eval_mul, eval_pow, eval_X]
  field_simp
  ring

/-- Sum form of the seed: `∑ⱼ aⱼ λⱼ / (1 + λⱼ v)² = T₁(v) / h(v)²`. -/
private lemma sum_div_sq_eq_seed {lam : Fin k → ℝ} (a : Fin k → ℝ) (hlam : ∀ j, 0 < lam j)
    {v : ℝ} (hv : 0 < v) :
    ∑ j, a j * lam j / (1 + lam j * v) ^ 2 =
      (seed a lam).eval v / (poleProd lam).eval v ^ 2 := by
  have hpos : ∀ j, 0 < 1 + lam j * v := fun j ↦ by have := mul_pos (hlam j) hv; linarith
  rw [seed, eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hP : 0 < ∏ l ∈ Finset.univ.erase j, (1 + lam l * v) :=
    Finset.prod_pos fun l _ ↦ hpos l
  have hh : (poleProd lam).eval v =
      (1 + lam j * v) * ∏ l ∈ Finset.univ.erase j, (1 + lam l * v) := by
    simp only [poleProd, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X]
    exact (Finset.mul_prod_erase _ (fun l ↦ 1 + lam l * v) (Finset.mem_univ j)).symm
  simp only [hh, eval_mul, eval_C, eval_pow, eval_prod, eval_add, eval_one, eval_X]
  rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hP.ne')]

/-- **Base case** of the inverse derivatives: `U' = -(A / v^{θ+1}) G₁`, i.e. `G₁ = dU/dx`. -/
theorem hasDerivAt_mixture {θ v : ℝ} (a : Fin k → ℝ) {lam : Fin k → ℝ} (hθ : 0 < θ)
    (hθ2 : θ < 2) (hlam : ∀ j, 0 < lam j) (hv : 0 < v) :
    HasDerivAt (mixture a lam)
      (-(quadA θ).eval v / (v ^ θ * v) * derivFn θ a lam 0 v) v := by
  have hpos : ∀ j, 0 < 1 + lam j * v := fun j ↦ by have := mul_pos (hlam j) hv; linarith
  have hd : ∀ j ∈ Finset.univ, HasDerivAt (fun x ↦ a j / (1 + lam j * x))
      ((0 * (1 + lam j * v) - a j * (lam j * 1)) / (1 + lam j * v) ^ 2) v := fun j _ ↦
    (hasDerivAt_const v (a j)).fun_div (((hasDerivAt_id' v).const_mul (lam j)).const_add 1)
      (hpos j).ne'
  convert HasDerivAt.fun_sum hd using 1
  · funext y
    simp [mixture]
  have hA := (eval_quadA_pos hθ hθ2 v).ne'
  have hh := (eval_poleProd_pos hlam hv).ne'
  have hw0 : v ^ θ ≠ 0 := (Real.rpow_pos_of_pos hv θ).ne'
  have hsum : ∑ j, (0 * (1 + lam j * v) - a j * (lam j * 1)) / (1 + lam j * v) ^ 2 =
      -∑ j, a j * lam j / (1 + lam j * v) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, sum_div_sq_eq_seed a hlam hv, derivFn, num]
  field_simp
  ring

/-- For `0 < θ < 2` the slice `S_θ` is a decreasing bijection `(0, ∞) → ℝ`: it has a
continuous, strictly decreasing inverse `φ : ℝ → (0, ∞)`. -/
theorem exists_slice_inverse {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictAnti φ ∧ (∀ x, 0 < φ x) ∧
      (∀ x, slice θ (φ x) = x) ∧ ∀ v, 0 < v → φ (slice θ v) = v := by
  have hcont : ContinuousOn (slice θ) (Set.Ioi 0) := fun v hv ↦
    (hasDerivAt_slice (θ := θ) hv).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (slice θ) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun v hv ↦ ?_
    rw [interior_Ioi] at hv
    have hv' : 0 < v := hv
    rw [(hasDerivAt_slice hv').deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (eval_quadA_pos hθ hθ2 v))
      (mul_pos (Real.rpow_pos_of_pos hv' θ) hv')
  have hlim0 : Filter.Tendsto (slice θ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have h1 := tendsto_rpow_neg_nhdsGT_zero (y := -θ) (by linarith)
    have h2 : Filter.Tendsto (fun v : ℝ ↦ v ^ (2 - θ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := (Real.continuousAt_rpow_const 0 (2 - θ) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    change Filter.Tendsto (fun v : ℝ ↦ v ^ (-θ) - v ^ (2 - θ)) _ _
    simpa only [sub_eq_add_neg] using h1.atTop_add h2.neg
  have hlimT : Filter.Tendsto (slice θ) Filter.atTop Filter.atBot := by
    have h1 := tendsto_rpow_neg_atTop hθ
    have h2 := Filter.tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop (y := 2 - θ) (by linarith))
    change Filter.Tendsto (fun v : ℝ ↦ v ^ (-θ) - v ^ (2 - θ)) _ _
    simpa only [sub_eq_add_neg, Function.comp_def] using h1.add_atBot h2
  have hsurj : ∀ x, ∃ v, 0 < v ∧ slice θ v = x := by
    intro x
    obtain ⟨v₁, hv₁x, hv₁⟩ :=
      ((hlim0.eventually_gt_atTop x).and self_mem_nhdsWithin).exists
    obtain ⟨v₂, hv₂x, hv₁₂⟩ :=
      ((hlimT.eventually_lt_atBot x).and (Filter.eventually_gt_atTop v₁)).exists
    have hv₁' : (0 : ℝ) < v₁ := hv₁
    obtain ⟨v, hv, hvx⟩ := intermediate_value_Ioo' hv₁₂.le
      (hcont.mono fun u hu ↦ lt_of_lt_of_le hv₁' hu.1) ⟨hv₂x, hv₁x⟩
    exact ⟨v, hv₁'.trans hv.1, hvx⟩
  choose φ hφpos hφ using hsurj
  have hleft : ∀ v, 0 < v → φ (slice θ v) = v := fun v hv ↦
    hanti.injOn (hφpos _) hv (hφ _)
  have hφanti : StrictAnti φ := fun x y hxy ↦ by
    have h : slice θ (φ x) < slice θ (φ y) := by rw [hφ, hφ]; exact hxy
    exact (hanti.lt_iff_gt (hφpos x) (hφpos y)).mp h
  have hneg : ∀ x, ContinuousAt (fun y ↦ -φ y) x := fun x ↦ by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := Set.univ)
      (fun y _ z _ hyz ↦ neg_le_neg (hφanti.antitone hyz)) Filter.univ_mem ?_
    refine Filter.mem_of_superset (Iio_mem_nhds (neg_neg_of_pos (hφpos x))) fun y hy ↦ ?_
    have hy' : 0 < -y := neg_pos.mpr hy
    exact ⟨slice θ (-y), Set.mem_univ _, show -φ (slice θ (-y)) = y by rw [hleft _ hy', neg_neg]⟩
  refine ⟨φ, continuous_iff_continuousAt.mpr fun x ↦ by simpa using (hneg x).neg, hφanti,
    hφpos, hφ, hleft⟩

/-- **Inverse derivatives** (issue #2736, Section 3): if `φ` is a continuous positive inverse of
the slice `x = S_θ(v)`, then `d^{n+1}/dx^{n+1} U(φ x) = G_{n+1}(φ x)`, i.e.
`d^m/dx^m U(v(x)) = v^{mθ+1} T_m(v) / (h(v)^{m+1} A(v)^{2m-1})` for `m = n + 1 ≥ 1`. -/
theorem iteratedDeriv_mixture_comp {θ : ℝ} (a : Fin k → ℝ) {lam : Fin k → ℝ} (hθ : 0 < θ)
    (hθ2 : θ < 2) (hlam : ∀ j, 0 < lam j) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, slice θ (φ x) = x) (n : ℕ) :
    iteratedDeriv (n + 1) (fun x ↦ mixture a lam (φ x)) = fun x ↦ derivFn θ a lam n (φ x) := by
  have hS : ∀ x, -(quadA θ).eval (φ x) / (φ x ^ θ * φ x) ≠ 0 := fun x ↦
    div_ne_zero (neg_ne_zero.mpr (eval_quadA_pos hθ hθ2 _).ne')
      (mul_pos (Real.rpow_pos_of_pos (hpos x) θ) (hpos x)).ne'
  have hφd : ∀ x, HasDerivAt φ (-(quadA θ).eval (φ x) / (φ x ^ θ * φ x))⁻¹ x := fun x ↦
    HasDerivAt.of_local_left_inverse hφ.continuousAt (hasDerivAt_slice (hpos x)) (hS x)
      (Filter.Eventually.of_forall hinv)
  induction n with
  | zero =>
    rw [iteratedDeriv_one]
    funext x
    have h := (hasDerivAt_mixture a hθ hθ2 hlam (hpos x)).comp x (hφd x)
    rw [mul_right_comm, mul_inv_cancel₀ (hS x), one_mul] at h
    exact h.deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := (hasDerivAt_derivFn a lam n (hpos x) (eval_poleProd_pos hlam (hpos x)).ne'
      (eval_quadA_pos hθ hθ2 _).ne').comp x (hφd x)
    rw [mul_right_comm, mul_inv_cancel₀ (hS x), one_mul] at h
    exact h.deriv

/-- **Inverse derivatives along the slice** (issue #2736, Section 3): for `0 < θ < 2` and
positive `λⱼ`, the slice has a continuous positive inverse `v(x)`, and for every `m = n + 1 ≥ 1`,
`d^m/dx^m U(v(x)) = G_m(v(x))`. -/
theorem exists_iteratedDeriv_mixture_eq {θ : ℝ} (a : Fin k → ℝ) {lam : Fin k → ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hlam : ∀ j, 0 < lam j) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictAnti φ ∧ (∀ x, 0 < φ x) ∧
      (∀ x, slice θ (φ x) = x) ∧ ∀ n : ℕ,
        iteratedDeriv (n + 1) (fun x ↦ mixture a lam (φ x)) = fun x ↦ derivFn θ a lam n (φ x) := by
  obtain ⟨φ, hφ, hanti, hpos, hinv, -⟩ := exists_slice_inverse hθ hθ2
  exact ⟨φ, hφ, hanti, hpos, hinv, iteratedDeriv_mixture_comp a hθ hθ2 hlam hφ hpos hinv⟩

open Filter Topology in
/-- Rolle's theorem on a half-line: a differentiable function on `(a, ∞)` with limit `0` at
`a+` and at `+∞` has a critical point. -/
private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hfi : Tendsto f atTop (𝓝 0))
    (hf : ∀ x, a < x → HasDerivAt f (f' x) x) : ∃ c, a < c ∧ f' c = 0 := by
  have hmap : ∀ u ∈ Set.Ioo (0 : ℝ) 1, a < a + u / (1 - u) := fun u hu ↦ by
    have : 0 < u / (1 - u) := div_pos hu.1 (by linarith [hu.2])
    linarith
  have hg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ f (a + u / (1 - u)))
      (f' (a + u / (1 - u)) * (1 / (1 - u) ^ 2)) u := by
    intro u hu
    have hne : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt (fun u : ℝ ↦ a + u / (1 - u)) (1 / (1 - u) ^ 2) u := by
      have := ((hasDerivAt_id' u).fun_div ((hasDerivAt_const u (1 : ℝ)).fun_sub
        (hasDerivAt_id' u)) hne).const_add a
      convert this using 1
      field_simp
      ring
    exact (hf _ (hmap u hu)).comp u h1
  have hl0 : Tendsto (fun u ↦ f (a + u / (1 - u))) (𝓝[>] 0) (𝓝 0) := by
    refine hfa.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : ContinuousAt (fun u : ℝ ↦ a + u / (1 - u)) 0 :=
        continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (by norm_num))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu using hmap u hu
  have hl1 : Tendsto (fun u ↦ f (a + u / (1 - u))) (𝓝[<] 1) (𝓝 0) := by
    refine hfi.comp ?_
    have h1 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun u : ℝ ↦ 1 - u := continuous_const.sub continuous_id
        have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.mpr hu
    have h2 := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ))
      (continuous_id.tendsto 1)).pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h1)
    exact tendsto_atTop_add_const_left _ a (by simpa [div_eq_mul_inv] using h2)
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero' zero_lt_one hl0 hl1 hg
  refine ⟨a + c / (1 - c), hmap c hc, ?_⟩
  have hne : (1 : ℝ) - c ≠ 0 := by linarith [hc.2]
  exact (mul_eq_zero.mp hc0).resolve_right (by positivity)

open Filter Topology in
/-- The inverse derivatives vanish at `v → 0+` (that is, as `x → +∞`). -/
theorem tendsto_derivFn_nhdsGT_zero {θ : ℝ} (a lam : Fin k → ℝ) (hθ : 0 < θ) (n : ℕ) :
    Tendsto (derivFn θ a lam n) (𝓝[>] 0) (𝓝 0) := by
  have hden : (poleProd lam).eval 0 ^ (n + 2) * (quadA θ).eval 0 ^ (2 * n + 1) ≠ 0 := by
    simp [poleProd, quadA, eval_prod, hθ.ne']
  have hc : ContinuousAt (derivFn θ a lam n) 0 :=
    ((((Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)).pow (n + 1)).mul
      continuousAt_id).mul (num θ a lam n).continuousAt).div
      (((poleProd lam).continuousAt.pow _).mul ((quadA θ).continuousAt.pow _)) hden
  have h0 : derivFn θ a lam n 0 = 0 := by simp [derivFn]
  simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma natDegree_poleProd {lam : Fin k → ℝ} (hlam : ∀ j, 0 < lam j) :
    (poleProd lam).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_poleProd_le lam)
    (by rw [coeff_poleProd]; exact (Finset.prod_pos fun j _ ↦ hlam j).ne')

private lemma natDegree_quadA {θ : ℝ} (hθ2 : θ < 2) : (quadA θ).natDegree = 2 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_quadA_le θ)
    (by rw [coeff_quadA]; linarith)

open Filter Topology in
/-- The inverse derivatives vanish at `v → ∞` (that is, as `x → -∞`): `G_{n+1}(v)` decays like
`v^{-((n + 1)(2 - θ) + 1)}`. -/
theorem tendsto_derivFn_atTop {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ2 : θ < 2)
    (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    Tendsto (derivFn θ a lam n) atTop (𝓝 0) := by
  set e : ℝ := (n + 1) * (2 - θ) + 1 with he
  have he0 : 0 < e := by
    have : 0 < ((n : ℝ) + 1) * (2 - θ) := mul_pos (by positivity) (by linarith)
    linarith
  set P : ℝ[X] := X ^ (2 * n + 4) * num θ a lam n with hP
  set D : ℝ[X] := poleProd lam ^ (n + 2) * quadA θ ^ (2 * n + 1) with hD
  obtain ⟨hTdeg, hTpos⟩ := num_natDegree_and_leadingCoeff_pos (θ := θ) hk hθ2 ha hlam n
  have hT0 : num θ a lam n ≠ 0 := leadingCoeff_ne_zero.mp hTpos.ne'
  have hh0 : poleProd lam ≠ 0 := by
    intro h
    have := natDegree_poleProd hlam
    rw [h, natDegree_zero] at this
    lia
  have hA0 : quadA θ ≠ 0 := by
    intro h
    have := natDegree_quadA hθ2
    rw [h, natDegree_zero] at this
    lia
  have hdeg : P.degree = D.degree := by
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hT0),
      degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ hh0) (pow_ne_zero _ hA0)),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hT0,
      natDegree_mul (pow_ne_zero _ hh0) (pow_ne_zero _ hA0), natDegree_pow, natDegree_pow,
      natDegree_pow, natDegree_X, hTdeg, natDegree_poleProd hlam, natDegree_quadA hθ2]
    norm_cast
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simp only [Nat.zero_add, Nat.add_sub_cancel]
    ring
  have hlim := ((tendsto_rpow_neg_atTop he0).mul
    (div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P := P) (Q := D) hdeg))
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  have key : v ^ (-e) * v ^ (2 * n + 4) = (v ^ θ) ^ (n + 1) * v := by
    rw [← Real.rpow_natCast v (2 * n + 4), ← Real.rpow_add hv, ← Real.rpow_mul_natCast hv.le,
      ← Real.rpow_add_one hv.ne']
    congr 1
    rw [he]
    push_cast
    ring
  simp only [derivFn, hP, hD, eval_mul, eval_pow, eval_X, ← key]
  ring

/-- At positive arguments, `G_{n+1}` vanishes exactly at the roots of `T_{n+1}`. -/
private lemma derivFn_eq_zero_iff {θ v : ℝ} (a : Fin k → ℝ) {lam : Fin k → ℝ} (hθ : 0 < θ)
    (hθ2 : θ < 2) (hlam : ∀ j, 0 < lam j) (hv : 0 < v) (n : ℕ) :
    derivFn θ a lam n v = 0 ↔ (num θ a lam n).IsRoot v := by
  have hw := (Real.rpow_pos_of_pos hv θ).ne'
  have hh := (eval_poleProd_pos hlam hv).ne'
  have hA := (eval_quadA_pos hθ hθ2 v).ne'
  simp [derivFn, IsRoot.def, hw, hv.ne', hh, hA]

open Filter Topology in
/-- **Rolle step** (issue #2736, Section 3): if `T_{n+1}` has `n` strictly increasing positive
roots `z`, then `T_{n+2}` has `n + 1` strictly increasing positive roots `w` interlacing them,
`w i < z i < w (i + 1)`.  They are critical points of `G_{n+1}`, which vanishes at the `z i` and
at both ends of `(0, ∞)`. -/
theorem exists_interlacing_pos_roots_num_succ {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k)
    (hθ : 0 < θ) (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) {n : ℕ}
    (z : Fin n → ℝ) (hz : StrictMono z) (hzpos : ∀ i, 0 < z i)
    (hroot : ∀ i, (num θ a lam n).IsRoot (z i)) :
    ∃ w : Fin (n + 1) → ℝ, StrictMono w ∧
      (∀ j, 0 < w j ∧ (num θ a lam (n + 1)).IsRoot (w j)) ∧
      ∀ i, w i.castSucc < z i ∧ z i < w i.succ := by
  set G := derivFn θ a lam n with hGdef
  set G' : ℝ → ℝ := fun v ↦ -(quadA θ).eval v / (v ^ θ * v) * derivFn θ a lam (n + 1) v
  have hG : ∀ v, 0 < v → HasDerivAt G (G' v) v := fun v hv ↦
    hasDerivAt_derivFn a lam n hv (eval_poleProd_pos hlam hv).ne' (eval_quadA_pos hθ hθ2 v).ne'
  have hGz : ∀ i, G (z i) = 0 := fun i ↦
    (derivFn_eq_zero_iff a hθ hθ2 hlam (hzpos i) n).mpr (hroot i)
  have hGlim : ∀ i, Tendsto G (𝓝 (z i)) (𝓝 0) := fun i ↦ by
    have := (hG _ (hzpos i)).continuousAt.tendsto
    rwa [hGz] at this
  have hcrit : ∀ v, 0 < v → G' v = 0 → (num θ a lam (n + 1)).IsRoot v := fun v hv h ↦ by
    have hS : -(quadA θ).eval v / (v ^ θ * v) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (eval_quadA_pos hθ hθ2 v).ne')
        (mul_pos (Real.rpow_pos_of_pos hv θ) hv).ne'
    exact (derivFn_eq_zero_iff a hθ hθ2 hlam hv (n + 1)).mp ((mul_eq_zero.mp h).resolve_left hS)
  have hlower : ∀ j : Fin (n + 1), ∃ lo, 0 ≤ lo ∧ Tendsto G (𝓝[>] lo) (𝓝 0) ∧
      (∀ i : Fin n, i.castSucc < j → z i ≤ lo) ∧ (∀ i : Fin n, j ≤ i.castSucc → lo < z i) := by
    intro j
    rcases Nat.eq_zero_or_pos j.val with hj | hj
    · refine ⟨0, le_rfl, tendsto_derivFn_nhdsGT_zero a lam hθ n, fun i hi ↦ ?_,
        fun i _ ↦ hzpos i⟩
      rw [Fin.lt_def] at hi
      simp only [Fin.val_castSucc] at hi
      lia
    · have hjn : j.val - 1 < n := by have := j.isLt; lia
      refine ⟨z ⟨j.val - 1, hjn⟩, (hzpos _).le, (hGlim _).mono_left nhdsWithin_le_nhds,
        fun i hi ↦ hz.monotone ?_, fun i hi ↦ hz ?_⟩
      · rw [Fin.lt_def] at hi
        simp only [Fin.val_castSucc] at hi
        rw [Fin.le_def]
        simp only
        lia
      · rw [Fin.le_def] at hi
        simp only [Fin.val_castSucc] at hi
        rw [Fin.lt_def]
        simp only
        lia
  have hw : ∀ j : Fin (n + 1), ∃ w, 0 < w ∧ G' w = 0 ∧
      (∀ i : Fin n, i.castSucc < j → z i < w) ∧ (∀ i : Fin n, j ≤ i.castSucc → w < z i) := by
    intro j
    obtain ⟨lo, hlo0, hlo, hloz, hlozz⟩ := hlower j
    by_cases hjn : j.val = n
    · obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero_Ioi hlo
        (tendsto_derivFn_atTop hk hθ2 ha hlam n) fun x hx ↦ hG x (hlo0.trans_lt hx)
      refine ⟨c, hlo0.trans_lt hc, hc0, fun i hi ↦ (hloz i hi).trans_lt hc, fun i hi ↦ ?_⟩
      rw [Fin.le_def] at hi
      simp only [Fin.val_castSucc] at hi
      have := i.isLt
      lia
    · have hjn' : j.val < n := by have := j.isLt; lia
      set i₁ : Fin n := ⟨j.val, hjn'⟩
      have hji : j ≤ i₁.castSucc := by rw [Fin.le_def]; simp [i₁]
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero' (hlozz i₁ hji) hlo
        ((hGlim i₁).mono_left nhdsWithin_le_nhds) fun x hx ↦ hG x (hlo0.trans_lt hx.1)
      refine ⟨c, hlo0.trans_lt hc.1, hc0, fun i hi ↦ (hloz i hi).trans_lt hc.1,
        fun i hi ↦ hc.2.trans_le (hz.monotone ?_)⟩
      rw [Fin.le_def] at hi ⊢
      simpa [i₁] using hi
  choose w hwpos hw0 hwlo hwhi using hw
  refine ⟨w, fun j₁ j₂ h ↦ ?_, fun j ↦ ⟨hwpos j, hcrit _ (hwpos j) (hw0 j)⟩,
    fun i ↦ ⟨hwhi _ i le_rfl, hwlo _ i (Fin.castSucc_lt_succ ..)⟩⟩
  have hj : j₁.val < n := by have := j₂.isLt; rw [Fin.lt_def] at h; lia
  refine (hwhi j₁ ⟨j₁.val, hj⟩ ?_).trans (hwlo j₂ ⟨j₁.val, hj⟩ ?_)
  · rw [Fin.le_def]
    simp
  · rw [Fin.lt_def] at h ⊢
    simpa using h

/-- **At least `n` positive roots** (issue #2736, Section 3): for `k ≥ 1`, `0 < θ < 2` and
positive `aⱼ`, `λⱼ`, the numerator `T_{n+1}` has `n` distinct positive roots (Rolle's theorem
applied to the inverse derivatives). -/
theorem exists_pos_roots_num {θ : ℝ} {a lam : Fin k → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hθ2 : θ < 2) (ha : ∀ j, 0 < a j) (hlam : ∀ j, 0 < lam j) (n : ℕ) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, 0 < z i ∧ (num θ a lam n).IsRoot (z i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨z, hz, hzr⟩ := ih
    obtain ⟨w, hw, hwr, -⟩ := exists_interlacing_pos_roots_num_succ hk hθ hθ2 ha hlam z hz
      (fun i ↦ (hzr i).1) fun i ↦ (hzr i).2
    exact ⟨w, hw, hwr⟩

end RealRooted.InverseDerivative
