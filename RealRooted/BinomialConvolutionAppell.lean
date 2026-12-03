module

public import RealRooted.BinomialConvolution
public import RealRooted.FiniteFreeAdditive
import RealRooted.FiniteFreeAdditive.RootWindow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite Appell families and binomial convolution

An Appell family through degree `N` is specified by its derivative recurrence.
Binomial convolution multiplies its Appell derivative coefficient by the sum
of the two weights. In particular weights summing to one retain the Appell
normalization. Source: RealRooted #2360, Appell application (derived identities).
-/

@[expose] public section

open Polynomial Finset

namespace RealRooted

/-- Normalizing the weights divides the `n`th convolution row by the `n`th
power of their sum. -/
theorem binomialConvolution_normalized (P Q : ℕ → ℝ[X]) (a b : ℝ) (n : ℕ) :
    binomialConvolution P Q (a / (a + b)) (b / (a + b)) n =
      C (((a + b) ^ n)⁻¹) * binomialConvolution P Q a b n := by
  rw [binomialConvolution, binomialConvolution, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := mem_range_succ_iff.mp hk
  have hs : (a / (a + b)) ^ k * (b / (a + b)) ^ (n - k) =
      ((a + b) ^ n)⁻¹ * a ^ k * b ^ (n - k) := by
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hkn]
    ring
  rw [show (n.choose k : ℝ) * (a / (a + b)) ^ k * (b / (a + b)) ^ (n - k) =
      (n.choose k : ℝ) * ((a / (a + b)) ^ k * (b / (a + b)) ^ (n - k)) by ring,
    hs]
  simp only [map_mul]
  ring

/-- The Appell derivative recurrence through degree `N`, including a constant zeroth row.
Monicity is a separate hypothesis, so scalar multiples are allowed. -/
def IsAppellUpTo (N : ℕ) (P : ℕ → ℝ[X]) : Prop :=
  (P 0).derivative = 0 ∧ ∀ n < N, (P (n + 1)).derivative = C (n + 1 : ℝ) * P n

/-- Restricting the degree range of an Appell family preserves its recurrence. -/
theorem IsAppellUpTo.mono {N M : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hMN : M ≤ N) : IsAppellUpTo M P :=
  ⟨hP.1, fun n hn => hP.2 n (hn.trans_le hMN)⟩

/-- The derivative of the positive-degree convolution row of two Appell families.
The weights need not be positive for this algebraic identity. -/
theorem IsAppellUpTo.derivative_binomialConvolution {N : ℕ} {P Q : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q) (a b : ℝ) {n : ℕ}
    (hn : n < N) :
    (binomialConvolution P Q a b (n + 1)).derivative =
      C (((n : ℝ) + 1) * (a + b)) * binomialConvolution P Q a b n := by
  have hleft : ∀ k ≤ n,
      ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((n : ℝ) + 1) * n.choose k := by
    intro k _
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have hright : ∀ k ≤ n,
      ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
        ((n : ℝ) + 1) * n.choose k := by
    intro k _
    exact_mod_cast (Nat.choose_mul_succ_eq n k).symm.trans (Nat.mul_comm _ _)
  rw [binomialConvolution, derivative_sum]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  simp_rw [mul_add]
  rw [sum_add_distrib]
  conv_lhs => lhs; rw [sum_range_succ']
  conv_lhs => rhs; rw [sum_range_succ]
  simp only [hP.1, hQ.1, mul_zero, zero_mul, add_zero, Nat.sub_self]
  rw [← sum_add_distrib, binomialConvolution, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := mem_range_succ_iff.mp hk
  rw [show n + 1 - (k + 1) = n - k by lia,
    show n + 1 - k = (n - k) + 1 by lia,
    hP.2 k (hkn.trans_lt hn), hQ.2 (n - k) ((Nat.sub_le n k).trans_lt hn)]
  have hl := hleft k hkn
  have hr := hright k hkn
  rw [show n + 1 - k = (n - k) + 1 by lia] at hr
  simp only [pow_succ, map_mul, map_add, map_natCast, map_one, map_pow]
  have hlC := congrArg (C : ℝ →+* ℝ[X]) hl
  have hrC := congrArg (C : ℝ →+* ℝ[X]) hr
  simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one] at hlC hrC
  linear_combination
    (C a ^ (k + 1) * C b ^ (n - k) * P k * Q (n - k)) * hlC +
    (C a ^ k * C b ^ (n - k + 1) * P k * Q (n - k)) * hrC

/-- Weights summing to one preserve the Appell recurrence through the same degree. -/
theorem IsAppellUpTo.binomialConvolution {N : ℕ} {P Q : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q) {a b : ℝ} (hab : a + b = 1) :
    IsAppellUpTo N (binomialConvolution P Q a b) := by
  constructor
  · simp only [binomialConvolution_zero, derivative_mul, hP.1, hQ.1,
      zero_mul, mul_zero, add_zero]
  · intro n hn
    simpa only [hab, mul_one, Nat.cast_add, Nat.cast_one] using
      hP.derivative_binomialConvolution hQ a b hn

/-- Every coefficient of a finite Appell row is determined by the constant terms
of its preceding rows. -/
theorem IsAppellUpTo.coeff {N : ℕ} {P : ℕ → ℝ[X]} (hP : IsAppellUpTo N P)
    {n : ℕ} (hn : n ≤ N) {j : ℕ} (hj : j ≤ n) :
    (P n).coeff j = (n.choose j : ℝ) * (P (n - j)).coeff 0 := by
  induction n generalizing j with
  | zero =>
      have hj0 : j = 0 := by lia
      simp [hj0]
  | succ n ih =>
      cases j with
      | zero => simp
      | succ j =>
          have hder := congrArg (fun p : ℝ[X] => p.coeff j) (hP.2 n (by lia))
          rw [coeff_derivative, coeff_C_mul, ih (by lia) (by lia)] at hder
          have hchoose : ((n + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
              ((n : ℝ) + 1) * n.choose j := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
          have hjpos : (0 : ℝ) < j + 1 := by positivity
          rw [show n + 1 - (j + 1) = n - j by lia]
          nlinarith [congrArg (· * (P (n - j)).coeff 0) hchoose]

/-- Translating the variable preserves the Appell derivative recurrence. -/
theorem IsAppellUpTo.comp_X_add_C {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) (x : ℝ) :
    IsAppellUpTo N (fun n => (P n).comp (X + C x)) := by
  constructor
  · simp only [derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, hP.1, zero_comp]
  · intro n hn
    simp only [derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, hP.2 n hn, mul_comp, C_comp]

/-- Iterating the Appell recurrence recovers every lower row from a higher row. -/
theorem IsAppellUpTo.iterate_derivative {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) {n : ℕ} (hn : n ≤ N) {j : ℕ} (hj : j ≤ n) :
    (derivative^[j]) (P n) = C (n.descFactorial j : ℝ) * P (n - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by lia), derivative_C_mul]
      have he : n - j = (n - (j + 1)) + 1 := by lia
      rw [he, hP.2 _ (by lia), ← mul_assoc, ← C_mul]
      congr 2
      rw [Nat.descFactorial_succ, Nat.cast_mul, he]
      push_cast
      ring

/-- Splitting the evaluation point between two Appell rows realizes the
finite-free additive convolution, by its translation identity. -/
theorem IsAppellUpTo.eval_finiteFreeAdditiveConvolution
    {N : ℕ} {P Q : ℕ → ℝ[X]} (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q)
    (hPdeg : ∀ k ≤ N, (P k).natDegree ≤ k)
    (hQdeg : ∀ k ≤ N, (Q k).natDegree ≤ k)
    {n : ℕ} (hn : n ≤ N) (x y : ℝ) :
    (finiteFreeAdditiveConvolution n (P n) (Q n)).eval (x + y) =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (P k).eval x * (Q (n - k)).eval y := by
  have he := congrArg (fun p : ℝ[X] => p.eval 0)
    (finiteFreeAdditiveConvolution_comp_X_add_C (hPdeg n hn) (hQdeg n hn) x y)
  simp only [eval_comp, eval_add, eval_X, eval_C, zero_add] at he
  rw [← he, ← coeff_zero_eq_eval_zero,
    coeff_finiteFreeAdditiveConvolution_of_le _ _ _ (Nat.zero_le n),
    Nat.sub_zero, finiteFreeAdditiveConvolutionCoeff]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := mem_range_succ_iff.mp hk
  rw [(hP.comp_X_add_C x).coeff hn (Nat.sub_le n k),
    (hQ.comp_X_add_C y).coeff hn (Nat.sub_le n (n - k)),
    Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  simp only [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  have hfac : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  simp only [finiteFreeAdditiveConvolutionGamma, Nat.sub_sub_self hkn,
    show n - k - (n - k) = 0 by lia, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hnfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination
    ((n.choose k : ℝ) * (P k).eval x * (Q (n - k)).eval y) * hfac

/-- Rescaling roots, with the corresponding row normalization, preserves the
Appell derivative recurrence. -/
theorem IsAppellUpTo.rescale {N : ℕ} {P : ℕ → ℝ[X]}
    (hP : IsAppellUpTo N P) {a : ℝ} (ha : a ≠ 0) :
    IsAppellUpTo N (fun n => C (a ^ n) * (P n).comp (C a⁻¹ * X)) := by
  constructor
  · simp only [derivative_C_mul, derivative_comp, hP.1, zero_comp, mul_zero]
  · intro n hn
    rw [derivative_C_mul, derivative_comp, derivative_C_mul_X,
      hP.2 n hn, mul_comp, C_comp]
    simp only [pow_succ, map_mul]
    have hc : C a * C a⁻¹ = (1 : ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
    linear_combination
      (C (a ^ n) * C (n + 1 : ℝ) * (P n).comp (C a⁻¹ * X)) * hc

/-- The Appell binomial convolution is the finite-free additive convolution
of the root-rescaled top rows. This holds in every row of the finite family. -/
theorem IsAppellUpTo.binomialConvolution_eq_finiteFreeAdditive
    {N : ℕ} {P Q : ℕ → ℝ[X]} (hP : IsAppellUpTo N P) (hQ : IsAppellUpTo N Q)
    (hPdeg : ∀ k ≤ N, (P k).natDegree ≤ k)
    (hQdeg : ∀ k ≤ N, (Q k).natDegree ≤ k)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = 1)
    {n : ℕ} (hn : n ≤ N) :
    RealRooted.binomialConvolution P Q a b n = finiteFreeAdditiveConvolution n
      (C (a ^ n) * (P n).comp (C a⁻¹ * X))
      (C (b ^ n) * (Q n).comp (C b⁻¹ * X)) := by
  apply Polynomial.funext
  intro x
  have h := (hP.rescale ha).eval_finiteFreeAdditiveConvolution (hQ.rescale hb)
    (fun k hk => (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_comp, natDegree_C_mul (inv_ne_zero ha), natDegree_X, mul_one]
      exact hPdeg k hk))
    (fun k hk => (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_comp, natDegree_C_mul (inv_ne_zero hb), natDegree_X, mul_one]
      exact hQdeg k hk)) hn (a * x) (b * x)
  rw [← add_mul, hab, one_mul] at h
  simp only [eval_mul, eval_C, eval_comp, eval_X, inv_mul_cancel_left₀ ha,
    inv_mul_cancel_left₀ hb] at h
  rw [h, RealRooted.binomialConvolution, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  simp only [eval_mul, eval_C]
  ring

end RealRooted
