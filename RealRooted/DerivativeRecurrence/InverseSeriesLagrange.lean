/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.DerivativeRecurrence.InverseSeriesCoeff
import Mathlib.RingTheory.PowerSeries.Inverse
import RealRooted.PowerSeries.LagrangeGeometric
import RealRooted.Mathlib.RingTheory.Polynomial.Jacobi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Lagrange coefficient formula for the positive inverse series

This module proves the explicit coefficient formula of the positive inverse-series lemma of
RealRooted issue #2736 (Section 3).  For real `p`, let `w = invSeriesW p` be the small solution
of `w = z (1 + w)^p` and let `g_c = w / (1 + c w) = invSeriesG p c`.  Then for every `n ≥ 1`

`[zⁿ] g_c = (1/n) ∑_{j=0}^{n-1} (j + 1) (1 - c)^j binom(p n - j - 2, n - 1 - j)`,

with the generalized binomial coefficient `Ring.choose`.  For `p > 1` and `c ≤ 1` every term is
nonnegative and the term `j = 0` is positive, so `[zⁿ] g_c > 0`.

## Proof

Lagrange inversion (`PowerSeries.succ_mul_coeff_subst_of_lagrange`) applied to
`H(u) = u / (1 + c u)` and `φ(u) = (1 + u)^p` gives
`n [zⁿ] g_c = [u^{n-1}] (1 + c u)^{-2} (1 + u)^{p n}`.  With `q = (1 - c) u / (1 + u)` we have
`(1 + c u) / (1 + u) = 1 - q`, so
`(1 + c u)^{-2} (1 + u)^{p n} = (1 + u)^{p n - 2} (1 - q)^{-2}`.
Expanding `(1 - q)^{-2} = ∑_{j < K} (j + 1) q^j + q^K (K + 1 - K q) (1 - q)^{-2}` with
`K = n` and noting that `q^n` is divisible by `u^n` gives the formula, since
`q^j (1 + u)^{p n - 2} = (1 - c)^j u^j (1 + u)^{p n - j - 2}`.

The coefficient nonnegativity itself, for the full range `c ≤ p`, is
`RealRooted.InverseDerivative.coeff_invSeriesG_nonneg_iff`, proved without Lagrange inversion.

## Main results

* `natCast_mul_coeff_invSeriesG`:
  `n [zⁿ] g_c = ∑_j (j + 1) (1 - c)^j binom(p n - j - 2, n - 1 - j)`.
* `coeff_invSeriesG_eq_sum`: the formula in the issue's form, with the factor `1/n`.
* `invSeriesLagrangeTerm_pos`, `invSeriesLagrangeTerm_nonneg`: positivity of the terms.
* `coeff_invSeriesG_pos`: `[zⁿ] g_c > 0` for `n ≥ 1`, `p > 1` and `c ≤ 1`.
-/

@[expose] public section

open PowerSeries Finset

noncomputable section

namespace RealRooted.InverseDerivative

/-- `(1 + X)^r` raised to the power `k` is `(1 + X)^{k r}`. -/
private lemma binomialSeries_pow (r : ℝ) (k : ℕ) :
    binomialSeries ℝ r ^ k = binomialSeries ℝ ((k : ℝ) * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← binomialSeries_add]
    congr 1
    push_cast
    ring

/-- `(1 + X)^{-1}` is the inverse of `1 + X`. -/
private lemma one_add_X_mul_binomialSeries_neg_one :
    (1 + X) * binomialSeries ℝ (-1 : ℝ) = 1 := by
  have h := binomialSeries_add (A := ℝ) (1 : ℝ) (-1)
  have h1 : binomialSeries ℝ (1 : ℝ) = 1 + X := by
    simpa using binomialSeries_nat (A := ℝ) (R := ℝ) 1
  rw [add_neg_cancel, binomialSeries_zero, h1] at h
  exact h.symm

/-- The truncated expansion `(1 - q)^{-2} = ∑_{j < K} (j + 1) q^j + q^K (K + 1 - K q) (1 - q)^{-2}`,
in any commutative ring, for an inverse `v` of `1 - q`. -/
private lemma sq_eq_sum_add_pow_mul {R : Type*} [CommRing R] {q v : R} (h : (1 - q) * v = 1)
    (K : ℕ) :
    v ^ 2 = ∑ j ∈ range K, ((j : R) + 1) * q ^ j + q ^ K * ((K + 1) - K * q) * v ^ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih + ((K : R) + 1) * q ^ K * ((1 - q) * v + 1) * h

/-- **Lagrange inversion for `g_c`**: `n [zⁿ] g_c = [u^{n-1}] (1 + c u)^{-2} (1 + u)^{p n}`. -/
private lemma succ_mul_coeff_invSeriesG (p c : ℝ) (m : ℕ) :
    (m + 1 : ℝ) * coeff (m + 1) (invSeriesG p c) =
      coeff m ((1 + C c * X)⁻¹ ^ 2 * binomialSeries ℝ (((m + 1 : ℕ) : ℝ) * p)) := by
  set w := invSeriesW p
  have hw0 : constantCoeff w = 0 := constantCoeff_invSeriesW p
  have hs : HasSubst w := HasSubst.of_constantCoeff_zero' hw0
  have hφ : IsUnit (binomialSeries ℝ p) := isUnit_iff_constantCoeff.2 (by simp)
  have hu : (1 + C c * X) * (1 + C c * X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hsub : subst w (X * (1 + C c * X)⁻¹) = invSeriesG p c := by
    have h1 := congrArg (substAlgHom hs) hu
    rw [map_mul, map_add, map_mul, map_one, coe_substAlgHom, subst_X hs, subst_C] at h1
    rw [subst_mul hs, subst_X hs, invSeriesG]
    congr 1
    exact (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).2 (by rw [mul_comm]; exact h1)
  have hder : derivative (X * (1 + C c * X)⁻¹) = (1 + C c * X)⁻¹ ^ 2 := by
    simp only [Derivation.leibniz, derivative_inv', derivative_X, map_add, derivative_one,
      derivative_C, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    linear_combination -(1 + C c * X)⁻¹ * hu
  have h := succ_mul_coeff_subst_of_lagrange (binomialSeries ℝ p) w (X * (1 + C c * X)⁻¹) hφ
    hw0 (invSeriesW_eq p) m
  rw [hsub, hder, binomialSeries_pow] at h
  exact h

/-- The series identity behind the formula: `(1 + c u)^{-2} (1 + u)^N` is the finite sum
`∑_{j < K} (j + 1) (1 - c)^j u^j (1 + u)^{N - j - 2}` plus a multiple of `u^K`. -/
private lemma inv_sq_mul_binomialSeries (c N : ℝ) (K : ℕ) :
    ∃ R : PowerSeries ℝ, (1 + C c * X)⁻¹ ^ 2 * binomialSeries ℝ N =
      ∑ j ∈ range K, C (((j : ℝ) + 1) * (1 - c) ^ j) * X ^ j *
        binomialSeries ℝ (N - j - 2) + X ^ K * R := by
  set u := (1 + C c * X)⁻¹
  set b := binomialSeries ℝ (-1 : ℝ)
  have hu : (1 + C c * X) * u = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hb := one_add_X_mul_binomialSeries_neg_one
  set q := C (1 - c) * X * b
  set v := (1 + X) * u
  have hqv : (1 - q) * v = 1 := by
    simp only [q, v, map_sub, map_one]
    linear_combination hu - (1 - C c) * X * u * hb
  have hB : binomialSeries ℝ N = binomialSeries ℝ (N - 2) * (1 + X) ^ 2 := by
    have h2 : binomialSeries ℝ (2 : ℝ) = (1 + X) ^ 2 := by
      simpa using binomialSeries_nat (A := ℝ) (R := ℝ) 2
    rw [← h2, ← binomialSeries_add]
    congr 1
    ring
  have hterm (j : ℕ) : binomialSeries ℝ (N - 2) * ((j : PowerSeries ℝ) + 1) * q ^ j =
      C (((j : ℝ) + 1) * (1 - c) ^ j) * X ^ j * binomialSeries ℝ (N - j - 2) := by
    have hj : binomialSeries ℝ (N - j - 2) = binomialSeries ℝ (N - 2) * b ^ j := by
      rw [binomialSeries_pow, ← binomialSeries_add]
      congr 1
      ring
    rw [hj, map_mul, map_pow, map_add, map_natCast, map_one]
    ring
  refine ⟨binomialSeries ℝ (N - 2) * (C (1 - c) * b) ^ K * ((K + 1) - K * q) * v ^ 2, ?_⟩
  have hv : u ^ 2 * binomialSeries ℝ N = binomialSeries ℝ (N - 2) * v ^ 2 := by
    rw [hB]
    ring
  have hs := sq_eq_sum_add_pow_mul hqv K
  rw [hv]
  conv_lhs => rw [hs, mul_add, mul_sum]
  congr 1
  · exact sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hterm]
  · simp only [q]
    ring

/-- The `j`-th term `(j + 1) (1 - c)^j binom(p n - j - 2, n - 1 - j)` of the Lagrange coefficient
formula for `[zⁿ] g_c` (issue #2736, Section 3). -/
def invSeriesLagrangeTerm (p c : ℝ) (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1) * (1 - c) ^ j * Ring.choose (p * n - j - 2) (n - 1 - j)

/-- **Lagrange coefficient formula** (issue #2736, Section 3), multiplied by `n`: for `n ≥ 1`,
`n [zⁿ] g_c = ∑_{j < n} (j + 1) (1 - c)^j binom(p n - j - 2, n - 1 - j)`. -/
theorem natCast_mul_coeff_invSeriesG (p c : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * coeff n (invSeriesG p c) = ∑ j ∈ range n, invSeriesLagrangeTerm p c n j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  obtain ⟨R, hR⟩ := inv_sq_mul_binomialSeries c (((m + 1 : ℕ) : ℝ) * p) (m + 1)
  have h := succ_mul_coeff_invSeriesG p c m
  rw [hR, map_add, coeff_X_pow_mul', ite_eq_right (by lia), add_zero, map_sum] at h
  push_cast at h ⊢
  rw [h]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hjm, binomialSeries_coeff, smul_eq_mul,
    mul_one, invSeriesLagrangeTerm, Nat.add_sub_cancel]
  push_cast
  ring_nf

/-- **Lagrange coefficient formula** (issue #2736, Section 3): for `n ≥ 1`,
`[zⁿ] g_c = (1/n) ∑_{j=0}^{n-1} (j + 1) (1 - c)^j binom(p n - j - 2, n - 1 - j)`. -/
theorem coeff_invSeriesG_eq_sum (p c : ℝ) {n : ℕ} (hn : 0 < n) :
    coeff n (invSeriesG p c) =
      1 / n * ∑ j ∈ range n,
        ((j : ℝ) + 1) * (1 - c) ^ j * Ring.choose (p * n - j - 2) (n - 1 - j) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change _ = 1 / (n : ℝ) * ∑ j ∈ range n, invSeriesLagrangeTerm p c n j
  rw [← natCast_mul_coeff_invSeriesG p c hn, ← mul_assoc, one_div_mul_cancel hn', one_mul]

/-- For `p > 1` and `j < n`, the binomial coefficient `binom(p n - j - 2, n - 1 - j)` of the
Lagrange formula is positive. -/
theorem ring_choose_invSeriesLagrange_pos {p : ℝ} (hp : 1 < p) {n j : ℕ} (hj : j < n) :
    0 < Ring.choose (p * n - j - 2) (n - 1 - j) := by
  apply Polynomial.ring_choose_pos
  have hn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  rw [Nat.sub_sub, Nat.cast_sub (by lia)]
  push_cast
  nlinarith [mul_pos (sub_pos.2 hp) (show (0 : ℝ) < n by linarith)]

/-- For `p > 1`, `c ≤ 1` and `j < n`, the `j`-th term of the Lagrange formula is nonnegative. -/
theorem invSeriesLagrangeTerm_nonneg {p c : ℝ} (hp : 1 < p) (hc : c ≤ 1) {n j : ℕ}
    (hj : j < n) : 0 ≤ invSeriesLagrangeTerm p c n j := by
  have h := ring_choose_invSeriesLagrange_pos hp hj
  have hc' : 0 ≤ 1 - c := by linarith
  unfold invSeriesLagrangeTerm
  positivity

/-- For `p > 1`, `c < 1` and `j < n`, the `j`-th term of the Lagrange formula is positive. -/
theorem invSeriesLagrangeTerm_pos {p c : ℝ} (hp : 1 < p) (hc : c < 1) {n j : ℕ}
    (hj : j < n) : 0 < invSeriesLagrangeTerm p c n j := by
  have h := ring_choose_invSeriesLagrange_pos hp hj
  have hc' : 0 < 1 - c := by linarith
  unfold invSeriesLagrangeTerm
  positivity

/-- **Positivity of the coefficients** (issue #2736, Section 3, case `c ≤ 1`): for `p > 1`,
`c ≤ 1` and `n ≥ 1`, the Lagrange formula gives `[zⁿ] g_c > 0`. -/
theorem coeff_invSeriesG_pos {p c : ℝ} (hp : 1 < p) (hc : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    0 < coeff n (invSeriesG p c) := by
  have hsum : 0 < ∑ j ∈ range n, invSeriesLagrangeTerm p c n j := by
    refine sum_pos' (fun j hj ↦ invSeriesLagrangeTerm_nonneg hp hc (mem_range.1 hj))
      ⟨0, mem_range.2 hn, ?_⟩
    have h := ring_choose_invSeriesLagrange_pos hp hn
    simp only [invSeriesLagrangeTerm, Nat.cast_zero, zero_add, pow_zero, one_mul]
    simpa using h
  rw [← natCast_mul_coeff_invSeriesG p c hn] at hsum
  exact pos_of_mul_pos_right hsum (Nat.cast_nonneg n)

end RealRooted.InverseDerivative
