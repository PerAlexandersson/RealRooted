module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recurrence for reduced generalised hyperbolic polynomials

We define the reduced univariate polynomials by the differential recurrence in
Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation and
real-rootedness*, arXiv:2610.37931, Sections 3--4. No tree-counting identification
is assumed or formalized here.

Adapted from Google DeepMind, Formal Papers / PaperLib
(https://github.com/google-deepmind/formal-papers),
licensed under the Apache License, Version 2.0; modified for RealRooted.
Source files: `Papers/arxiv_2610_37931/ReducedHyperbolicPoly.lean` and
`Papers/arxiv_2610_37931/RealRootedness.lean`.
-/

@[expose] public section

namespace RealRooted.GeneralizedHyperbolic

open Polynomial

/-- The unique remainder $r_n \in \{0, \dots, p - 1\}$ (for $1 \le p$) satisfying
$r_n \equiv 1 - n \pmod{p}$. -/
def remR (p n : ℕ) : ℕ := if n = 0 then 1 % p else (p - (n - 1) % p) % p

/-- The unique remainder $s_n \in \{0, \dots, q - 1\}$ (for $1 \le q$) satisfying
$s_n \equiv -n \pmod{q}$. -/
def remS (q n : ℕ) : ℕ := (q - n % q) % q

/-- Natural-number ceiling division $\lceil a / b \rceil = \lfloor (a + b - 1) / b \rfloor$. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Definitional unfolding of `GeneralizedHyperbolic.remR`. -/
theorem remR_def (p n : ℕ) : remR p n = if n = 0 then 1 % p else (p - (n - 1) % p) % p := rfl

/-- Definitional unfolding of `GeneralizedHyperbolic.remS`. -/
theorem remS_def (q n : ℕ) : remS q n = (q - n % q) % q := rfl

/-- Definitional unfolding of `GeneralizedHyperbolic.ceilDiv`. -/
theorem ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := rfl

/-- Value of `remR p 0` as `1 % p`. -/
@[simp]
theorem remR_zero (p : ℕ) : remR p 0 = 1 % p := rfl

/-- Value of `remR p (n + 1)` as `(p - n % p) % p`. -/
@[simp]
theorem remR_succ (p n : ℕ) : remR p (n + 1) = (p - n % p) % p := rfl

/-- Shift relation $r_{n + 1} = s_n$ when both are taken modulo $p$. -/
theorem remR_succ_eq_remS (p n : ℕ) : remR p (n + 1) = remS p n := rfl

/-- At $n = 0$, $s_0 = 0$. -/
@[simp]
theorem remS_zero (q : ℕ) : remS q 0 = 0 := by simp [remS_def]

/-- Ceiling division of `0` by any `b` is `0`. -/
@[simp]
theorem ceilDiv_zero (b : ℕ) : ceilDiv 0 b = 0 := by
  rw [ceilDiv_def]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact Nat.div_eq_of_lt (by lia)

/-- Step recurrence for `remS`: if `0 < remS q n` and `2 ≤ q`, then
`remS q (n + 1) = remS q n - 1`. -/
theorem remS_succ_of_pos {q n : ℕ} (hq : 2 ≤ q) (hs : 0 < remS q n) :
    remS q (n + 1) = remS q n - 1 := by
  simp_rw [remS_def] at hs ⊢
  have hmod_lt : n % q < q := Nat.mod_lt n (by lia)
  have hmod_pos : 0 < n % q := by
    rcases Nat.eq_zero_or_pos (n % q) with h0 | hpos; · simp [h0] at hs
    exact hpos
  rw [Nat.mod_eq_of_lt (by lia : q - n % q < q)]
  by_cases hlast : n % q + 1 = q
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by lia : 1 < q), hlast, Nat.mod_self, Nat.sub_zero,
      Nat.mod_self]; lia
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by lia : 1 < q),
      Nat.mod_eq_of_lt (by lia : n % q + 1 < q), Nat.mod_eq_of_lt (by lia)]; lia

/-- Step recurrence for `remS`: if `remS q n = 0` and `2 ≤ q`, then
`remS q (n + 1) = q - 1`. -/
theorem remS_succ_of_zero {q n : ℕ} (hq : 2 ≤ q) (hs : remS q n = 0) :
    remS q (n + 1) = q - 1 := by
  simp_rw [remS_def] at hs ⊢
  have hmod_lt : n % q < q := Nat.mod_lt n (by lia)
  have hmod_zero : n % q = 0 := by
    by_contra hne; rw [Nat.mod_eq_of_lt (by lia : q - n % q < q)] at hs; lia
  rw [Nat.add_mod, hmod_zero, zero_add, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (by lia)]

/-- Step recurrence for `remR`: if `0 < remR p n` and `2 ≤ p`, then
`remR p (n + 1) = remR p n - 1`. -/
theorem remR_succ_of_pos {p n : ℕ} (hp : 2 ≤ p) (hr : 0 < remR p n) :
    remR p (n + 1) = remR p n - 1 := by
  rcases n with _ | n; · rw [remR_zero, Nat.mod_eq_of_lt hp, remR_succ]; simp
  exact remS_succ_of_pos hp hr

/-- Step recurrence for `remR`: if `remR p n = 0` and `2 ≤ p`, then
`remR p (n + 1) = p - 1`. -/
theorem remR_succ_of_zero {p n : ℕ} (hp : 2 ≤ p) (hr : remR p n = 0) :
    remR p (n + 1) = p - 1 := by
  rcases n with _ | n; · rw [remR_zero, Nat.mod_eq_of_lt hp] at hr; lia
  exact remS_succ_of_zero hp hr

/-- Ceiling-division identity $n + s_n = q \lceil n / q \rceil$ for $2 \le q$. -/
theorem add_remS_eq_mul_ceilDiv {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    n + remS q n = q * ceilDiv n q := by
  rw [remS_def, ceilDiv_def]
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hlt : n % q < q := Nat.mod_lt n (by lia)
  rcases Nat.eq_zero_or_pos (n % q) with h0 | hpos
  · have hn : n = q * (n / q) := by lia
    have hcd : (q * (n / q) + q - 1) / q = n / q := by
      have hrew : q * (n / q) + q - 1 = (q - 1) + q * (n / q) := by lia
      rw [hrew, Nat.add_mul_div_left _ _ (by lia : 0 < q), Nat.div_eq_of_lt (by lia), zero_add]
    rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]
    nth_rw 2 [hn]; rw [hcd, ← hn]
  · have hrem : (q - n % q) % q = q - n % q := Nat.mod_eq_of_lt (by lia)
    have hcd : (n + q - 1) / q = n / q + 1 := by
      have hrew : n + q - 1 = (n % q - 1) + q * (n / q + 1) := by
        nth_rw 1 [← hdiv]; rw [Nat.mul_add, mul_one]; lia
      rw [hrew, Nat.add_mul_div_left _ _ (by lia : 0 < q), Nat.div_eq_of_lt (by lia), zero_add]
    rw [hrem, hcd, Nat.mul_add, mul_one]; lia

/-- Ceiling-division identity $(n - 1) + r_n = p \lceil (n - 1) / p \rceil$ for $2 \le p$ and
$1 \le n$. -/
theorem add_remR_eq_mul_ceilDiv {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    n - 1 + remR p n = p * ceilDiv (n - 1) p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, remR_succ_eq_remS]
  exact add_remS_eq_mul_ceilDiv hp m

/-- Explicit value $r_0 = 1$ for $2 \le p$. -/
theorem remR_zero_of_two_le {p : ℕ} (hp : 2 ≤ p) : remR p 0 = 1 := Nat.mod_eq_of_lt hp

/-- The homogeneous degree $n - \lceil (n - 1) / p \rceil - \lceil n / q \rceil$ of
$\widehat{X}_n^{\langle p, q \rangle}(\mathsf{X}, \mathsf{Y})$. -/
def reducedDeg (p q n : ℕ) : ℕ := n - ceilDiv (n - 1) p - ceilDiv n q

/-- Definitional unfolding of `GeneralizedHyperbolic.reducedDeg`. -/
theorem reducedDeg_def (p q n : ℕ) : reducedDeg p q n = n - ceilDiv (n - 1) p - ceilDiv n q := rfl

/-- At $n = 0$, `reducedDeg p q 0 = 0`. -/
@[simp]
theorem reducedDeg_zero (p q : ℕ) : reducedDeg p q 0 = 0 := by simp [reducedDeg_def]

private lemma ceilDiv_le_succ_half {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : ceilDiv n q ≤ (n + 1) / 2 := by
  rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by lia), Nat.succ_mul]
  have hmul : ((n + 1) / 2) * 2 ≤ ((n + 1) / 2) * q := Nat.mul_le_mul_left _ hq; lia

private lemma ceilDiv_pred_le_half {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : ceilDiv (n - 1) p ≤ n / 2 := by
  rcases n with _ | m
  · simp
  · simpa [Nat.add_sub_cancel] using ceilDiv_le_succ_half hp m

private lemma add_ceilDiv_le {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    ceilDiv (n - 1) p + ceilDiv n q ≤ n := by
  have h1 := ceilDiv_pred_le_half hp n; have h2 := ceilDiv_le_succ_half hq n; lia

private lemma ceilDiv_succ_of_remS_zero {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hs : remS q n = 0) :
    ceilDiv (n + 1) q = ceilDiv n q + 1 := by
  have h1 := add_remS_eq_mul_ceilDiv hq n; have h2 := add_remS_eq_mul_ceilDiv hq (n + 1)
  rw [hs, add_zero] at h1; rw [remS_succ_of_zero hq hs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by lia : 0 < q)
    (by rw [Nat.mul_add, mul_one, ← h1, ← h2]; lia)

private lemma ceilDiv_succ_of_remS_pos {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hs : 0 < remS q n) :
    ceilDiv (n + 1) q = ceilDiv n q := by
  have h1 := add_remS_eq_mul_ceilDiv hq n; have h2 := add_remS_eq_mul_ceilDiv hq (n + 1)
  rw [remS_succ_of_pos hq hs] at h2
  exact Nat.eq_of_mul_eq_mul_left (by lia : 0 < q) (by rw [← h1, ← h2]; lia)

private lemma ceilDiv_of_remR_zero {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hr : remR p n = 0) :
    ceilDiv n p = ceilDiv (n - 1) p + 1 := by
  rcases n with _ | m
  · rw [remR_zero_of_two_le hp] at hr
    lia
  exact ceilDiv_succ_of_remS_zero hp hr

private lemma ceilDiv_of_remR_pos {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hr : 0 < remR p n) :
    ceilDiv n p = ceilDiv (n - 1) p := by
  rcases n with _ | m; · simp
  exact ceilDiv_succ_of_remS_pos hp hr

/-- When $2 \le p$, $2 \le q$, and $r_n = s_n = 0$, the degree `reducedDeg p q n` is at least
`1`. -/
theorem one_le_reducedDeg_of_remR_zero_remS_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : remS q n = 0) : 1 ≤ reducedDeg p q n := by
  have hn1 : 1 ≤ n := by
    rcases n with _ | m
    · rw [remR_zero_of_two_le hp] at hr
      lia
    · lia
  have h1 := add_remR_eq_mul_ceilDiv hp hn1; have h2 := add_remS_eq_mul_ceilDiv hq n
  rw [hr, add_zero] at h1; rw [hs, add_zero] at h2
  have ha : 2 * ceilDiv (n - 1) p ≤ n - 1 := (Nat.mul_le_mul_right _ hp).trans_eq h1.symm
  have hb : 2 * ceilDiv n q ≤ n := (Nat.mul_le_mul_right _ hq).trans_eq h2.symm
  rw [reducedDeg_def]; lia

/-- Degree step when $r_n > 0$ and $s_n > 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n + 1`. -/
theorem reducedDeg_succ_pos_pos {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 0 < remR p n) (hs : 0 < remS q n) : reducedDeg p q (n + 1) = reducedDeg p q n + 1 := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_pos hp hr,
    ceilDiv_succ_of_remS_pos hq hs]; lia

/-- Degree step when $r_n = 0$ and $s_n > 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n`. -/
theorem reducedDeg_succ_zero_pos {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : 0 < remS q n) : reducedDeg p q (n + 1) = reducedDeg p q n := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_zero hp hr,
    ceilDiv_succ_of_remS_pos hq hs]; lia

/-- Degree step when $r_n > 0$ and $s_n = 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n`. -/
theorem reducedDeg_succ_pos_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 0 < remR p n) (hs : remS q n = 0) : reducedDeg p q (n + 1) = reducedDeg p q n := by
  have hbound := add_ceilDiv_le hp hq n
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_pos hp hr,
    ceilDiv_succ_of_remS_zero hq hs]; lia

/-- Degree step when $r_n = 0$ and $s_n = 0$:
`reducedDeg p q (n + 1) = reducedDeg p q n - 1`. -/
theorem reducedDeg_succ_zero_zero {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : remR p n = 0) (hs : remS q n = 0) : reducedDeg p q (n + 1) = reducedDeg p q n - 1 := by
  have hpos := one_le_reducedDeg_of_remR_zero_remS_zero hp hq hr hs
  rw [reducedDeg_def] at hpos
  rw [reducedDeg_def, reducedDeg_def, Nat.add_sub_cancel, ceilDiv_of_remR_zero hp hr,
    ceilDiv_succ_of_remS_zero hq hs]; lia

/-- For $3 \le p$, $3 \le q$, and $3 \le n$, `reducedDeg p q n` is at least `1`. -/
theorem one_le_reducedDeg_of_ge_three {p q n : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    1 ≤ reducedDeg p q n := by
  have h1 : ceilDiv (n - 1) p ≤ (n + 1) / 3 := by
    rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by lia), Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left ((n + 1) / 3) hp; lia
  have h2 : ceilDiv n q ≤ (n + 2) / 3 := by
    rw [ceilDiv_def, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by lia), Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left ((n + 2) / 3) hq; lia
  rw [reducedDeg_def]; lia

/-- The derivative part common to the four branches of the reduced recurrence. -/
noncomputable def differentialStep (p q d s : ℕ) (f : ℝ[X]) : ℝ[X] :=
  C ((s : ℝ) + q * d) * f + (C (p : ℝ) - C (q : ℝ) * X) * f.derivative

/-- The reduced univariate generalised hyperbolic polynomial, defined by recurrence.
The degree parameter is the explicit ceiling-division expression `reducedDeg`.
The two choices of `remR` combine the four branches of the paper. -/
noncomputable def polynomial (p q : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    if remR p n = 0 then
      differentialStep p q (reducedDeg p q n) (remS q n) (polynomial p q n)
    else
      C (remR p n : ℝ) * polynomial p q n +
        X * differentialStep p q (reducedDeg p q n) (remS q n) (polynomial p q n)

@[simp] theorem polynomial_zero (p q : ℕ) : polynomial p q 0 = 1 := rfl

/-- The branch with vanishing first remainder. -/
theorem polynomial_succ_of_remR_eq_zero {p q n : ℕ} (hr : remR p n = 0) :
    polynomial p q (n + 1) =
      differentialStep p q (reducedDeg p q n) (remS q n) (polynomial p q n) := by
  simp only [polynomial, hr, ↓reduceIte]

/-- The branch with nonzero first remainder. -/
theorem polynomial_succ_of_remR_ne_zero {p q n : ℕ} (hr : remR p n ≠ 0) :
    polynomial p q (n + 1) = C (remR p n : ℝ) * polynomial p q n +
      X * differentialStep p q (reducedDeg p q n) (remS q n) (polynomial p q n) := by
  simp only [polynomial, hr, ↓reduceIte]

end RealRooted.GeneralizedHyperbolic
