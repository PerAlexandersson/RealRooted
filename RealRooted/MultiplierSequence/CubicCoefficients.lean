module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# Coefficients of a cubic power

We use the cubic `1 + (1 + x)t + 2wxt² + w²x²t³` from the unpublished
A273717 short-proof report and its referee report. Its coefficients supply the
Jensen polynomial of a finite PF multiplier.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The cubic `1 + xt + t(1 + wxt)²`, with outer variable `t`. -/
def cubicKernel (w : ℝ) : ℝ[X][X] :=
  1 + C (1 + X) * X + C (C (2 * w) * X) * X ^ 2 + C (C (w ^ 2) * X ^ 2) * X ^ 3

/-- The coefficient of `t^s` in the `N`th power of the cubic kernel. -/
def cubicPowerCoeff (N : ℕ) (w : ℝ) (s : ℕ) : ℝ[X] :=
  (cubicKernel w ^ N).coeff s

/-- The factored form of the cubic kernel. -/
theorem cubicKernel_eq (w : ℝ) :
    cubicKernel w = 1 + C X * X + X * (1 + C (C w * X) * X) ^ 2 := by
  simp only [cubicKernel, map_add, map_one, map_mul, map_ofNat, map_pow]
  ring

/-- Differentiating a power gives the coefficient recurrence without division. -/
theorem cubicKernel_mul_derivative_pow (N : ℕ) (w : ℝ) :
    cubicKernel w * derivative (cubicKernel w ^ N) =
      C (N : ℝ[X]) * derivative (cubicKernel w) * cubicKernel w ^ N := by
  cases N with
  | zero => simp
  | succ N =>
      rw [derivative_pow_succ, Nat.cast_add, Nat.cast_one, pow_succ]
      simp only [map_add, map_one]
      ring

/-- The constant coefficient of a cubic power is one. -/
theorem cubicPowerCoeff_zero (N : ℕ) (w : ℝ) : cubicPowerCoeff N w 0 = 1 := by
  change constantCoeff (cubicKernel w ^ N) = 1
  rw [map_pow]
  simp [cubicKernel]

private lemma derivative_cubicKernel (w : ℝ) :
    derivative (cubicKernel w) = C (1 + X) + C (C (4 * w) * X) * X +
      C (C (3 * w ^ 2) * X ^ 2) * X ^ 2 := by
  simp only [cubicKernel, derivative_add, derivative_one, derivative_mul,
    derivative_C, derivative_X, derivative_pow, zero_mul, zero_add, mul_one,
    Nat.reduceSub, pow_one, derivative_ofNat, map_mul, map_ofNat, map_pow, C_eq_natCast]
  ring

private lemma cubicPowerCoeff_identity (N : ℕ) (w : ℝ) :
    derivative (cubicKernel w ^ N) +
        C (1 + X) * (X * derivative (cubicKernel w ^ N)) +
        C (C (2 * w) * X) * (X ^ 2 * derivative (cubicKernel w ^ N)) +
        C (C (w ^ 2) * X ^ 2) * (X ^ 3 * derivative (cubicKernel w ^ N)) =
      C (N : ℝ[X]) * (C (1 + X) * cubicKernel w ^ N +
        C (C (4 * w) * X) * (X * cubicKernel w ^ N) +
        C (C (3 * w ^ 2) * X ^ 2) * (X ^ 2 * cubicKernel w ^ N)) := by
  have h := cubicKernel_mul_derivative_pow N w
  rw [derivative_cubicKernel] at h
  calc
    _ = cubicKernel w * derivative (cubicKernel w ^ N) := by rw [cubicKernel]; ring
    _ = _ := h.trans (by ring)

/-- The linear coefficient of a cubic power. -/
theorem cubicPowerCoeff_one (N : ℕ) (w : ℝ) :
    cubicPowerCoeff N w 1 = C (N : ℝ) * (1 + X) := by
  have h := congrArg (fun p : ℝ[X][X] => p.coeff 0) (cubicPowerCoeff_identity N w)
  simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_X_pow_mul',
    coeff_derivative] at h
  norm_num at h
  change cubicPowerCoeff N w 1 = (N : ℝ[X]) * ((1 + X) * cubicPowerCoeff N w 0) at h
  rw [cubicPowerCoeff_zero] at h
  simpa only [C_eq_natCast, mul_one, mul_assoc] using h

/-- The second coefficient recurrence, including the first nonconstant step. -/
theorem cubicPowerCoeff_two (N : ℕ) (w : ℝ) :
    C (2 : ℝ) * cubicPowerCoeff N w 2 =
      C ((N : ℝ) - 1) * (1 + X) * cubicPowerCoeff N w 1 +
        C (4 * w * N) * X := by
  have h := congrArg (fun p : ℝ[X][X] => p.coeff 1) (cubicPowerCoeff_identity N w)
  simp only [coeff_add, coeff_C_mul, coeff_X_mul,
    coeff_X_pow_mul', coeff_derivative] at h
  norm_num at h
  rw [show (cubicKernel w ^ N).coeff 0 = 1 from cubicPowerCoeff_zero N w, mul_one] at h
  simp only [cubicPowerCoeff]
  simp only [map_sub, map_mul, map_ofNat, map_one, C_eq_natCast] at h ⊢
  linear_combination h

/-- The three-term coefficient recurrence of a cubic power, with denominators cleared. -/
theorem cubicPowerCoeff_recurrence (N : ℕ) (w : ℝ) (s : ℕ) :
    C ((s : ℝ) + 3) * cubicPowerCoeff N w (s + 3) =
      C ((N : ℝ) - s - 2) * (1 + X) * cubicPowerCoeff N w (s + 2) +
        C (2 * w * (2 * N - s - 1)) * X * cubicPowerCoeff N w (s + 1) +
          C (w ^ 2 * (3 * N - s)) * X ^ 2 * cubicPowerCoeff N w s := by
  have h := congrArg (fun p : ℝ[X][X] => p.coeff (s + 2))
    (cubicPowerCoeff_identity N w)
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul,
    coeff_derivative] at h
  simp only [show 2 ≤ s + 2 by lia, show 3 ≤ s + 2 ↔ 1 ≤ s by lia,
    ite_true, Nat.add_sub_cancel] at h
  have ht : (if 1 ≤ s then
      (cubicKernel w ^ N).coeff (s + 2 - 3 + 1) * ((s + 2 - 3 : ℕ) + 1 : ℝ[X]) else 0) =
      cubicPowerCoeff N w s * (s : ℝ[X]) := by
    by_cases hs : 1 ≤ s
    · rw [ite_eq_left hs, ← Nat.cast_add_one, show s + 2 - 3 + 1 = s by lia]
      rfl
    · have hs0 : s = 0 := by lia
      subst s
      simp
  rw [ht] at h
  simp only [cubicPowerCoeff] at h ⊢
  simp only [Nat.cast_add, Nat.cast_ofNat, map_add, map_mul,
    map_sub, map_ofNat, map_one, Nat.cast_one, C_eq_natCast, map_pow] at h ⊢
  linear_combination h

private def cubicDiagonal : ℝ[X] →+* ℝ[X][X] :=
  (compRingHom (C X * X)).comp (mapRingHom C)

private lemma cubicDiagonal_coeff (p : ℝ[X]) (n : ℕ) :
    (cubicDiagonal p).coeff n = C (p.coeff n) * X ^ n := by
  simp [cubicDiagonal, comp_C_mul_X_coeff]

private lemma cubicDiagonal_linear (w : ℝ) :
    cubicDiagonal (1 + C w * X) = 1 + C (C w * X) * X := by
  simp [cubicDiagonal, map_add, map_mul, mul_assoc]

private lemma cubicDiagonal_one_add_X :
    cubicDiagonal (1 + X) = 1 + C X * X := by
  simp [cubicDiagonal]

private lemma cubicKernel_pow_expansion (N p : ℕ) (w : ℝ) :
    cubicKernel w ^ N * (1 + C (C w * X) * X) ^ p =
      ∑ i ∈ Finset.range (N + 1), C (N.choose i : ℝ[X]) * X ^ i *
        cubicDiagonal ((1 + X) ^ (N - i) * (1 + C w * X) ^ (2 * i + p)) := by
  have hk : cubicKernel w =
      X * cubicDiagonal (1 + C w * X) ^ 2 + cubicDiagonal (1 + X) := by
    rw [cubicDiagonal_linear, cubicDiagonal_one_add_X, cubicKernel_eq]
    ring
  rw [hk, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [map_mul, map_pow, pow_add, mul_pow, pow_mul]
  rw [cubicDiagonal_linear]
  simp only [C_eq_natCast, map_mul]
  ring

/-- A coefficient of a cubic power after multiplication by `(1 + wxt)^p`.
The difference of the outer and inner degrees selects exactly one binomial summand. -/
theorem cubicKernel_pow_coeff_coeff (N p n k : ℕ) (w : ℝ) :
    ((cubicKernel w ^ N * (1 + C (C w * X) * X) ^ p).coeff n).coeff k =
      if k ≤ n ∧ n - k ≤ N then
        (N.choose (n - k) : ℝ) *
          ((1 + X) ^ (N - (n - k)) * (1 + C w * X) ^ (2 * (n - k) + p)).coeff k
      else 0 := by
  rw [cubicKernel_pow_expansion]
  simp only [finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    cubicDiagonal_coeff]
  by_cases hk : k ≤ n ∧ n - k ≤ N
  · rw [ite_eq_left hk, Finset.sum_eq_single (n - k)]
    · rw [ite_eq_left (by lia : n - k ≤ n)]
      simp only [show n - (n - k) = k by lia]
      simp
    · intro i _ hi
      by_cases hin : i ≤ n
      · rw [ite_eq_left hin]
        rw [← C_eq_natCast (N.choose i), coeff_C_mul, coeff_C_mul_X_pow,
          ite_eq_right (by lia : k ≠ n - i), mul_zero]
      · simp [hin]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by lia))).elim
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero ?_
    intro i hi
    by_cases hin : i ≤ n
    · rw [ite_eq_left hin]
      have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← C_eq_natCast (N.choose i), coeff_C_mul, coeff_C_mul_X_pow,
        ite_eq_right (by lia : k ≠ n - i), mul_zero]
    · simp [hin]

end RealRooted
