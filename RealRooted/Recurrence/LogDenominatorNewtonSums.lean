module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import RealRooted.Recurrence.CubicNewtonPowers
import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import Mathlib.Tactic

/-!
# Higher derivatives of Newton sums of a linear-in-`x` denominator

Let `K` be a field of characteristic zero, let `A, B ∈ K⟦t⟧` with `A(0) = 1`, let `s ≥ 1` and
put `D(x, t) = A(t) - x t ^ s B(t)`, a power series in `t` over `K[x]` (`logDenom`).  Define the
Newton sums `C_N(x)` of `D` by `-log D(x, t) = ∑_{N ≥ 1} C_N(x) t ^ N / N`, using Mathlib's formal
logarithm `PowerSeries.logOf` (`logNewtonSum`).

The main result is the logarithmic-denominator identity (RealRooted issue #2314 / #2310, (7)):
for every `r ≥ 1` and `m ≥ 0`,
`∂_x ^ r C_{m + s r}(x) = (m + s r) (r - 1)! [t ^ m] (B(t) / D(x, t)) ^ r`
(`iterate_derivative_logNewtonSum`).  The proof differentiates the formal logarithm
coefficientwise in `x`: `∂_x (-log D) = t ^ s B / D` and `∂_x (B / D) = t ^ s (B / D) ^ 2`.
The first identity is proved by comparing `t`-derivatives, using `D (log D)' = D'`.

As a corollary we rederive the cubic case (6) of `RealRooted.Recurrence.CubicNewtonPowers`:
the recurrence-defined `cubicNewtonSum` are the Newton sums of `cubicNewtonDenom`
(`cubicNewtonSum_eq_logNewtonSum`), and `iterate_derivative_cubicNewtonSum_of_log` is
`iterate_derivative_cubicNewtonSum` obtained from the general identity.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Nat

namespace RealRooted

/-- The Newton sums `C_N` of a power series `D` with constant term one, defined by
`-log D = ∑_{N ≥ 1} C_N t ^ N / N`; that is, `C_N = N [t ^ N] (-log D)`. -/
def logNewtonSum {R : Type*} [CommRing R] [Algebra ℚ R] (D : PowerSeries R) (N : ℕ) : R :=
  (N : R) * PowerSeries.coeff N (-PowerSeries.logOf D)

variable {K : Type*} [Field K]

/-- The denominator `D(x, t) = A(t) - x t ^ s B(t)`, a power series in `t` over `K[x]`. -/
def logDenom (A B : PowerSeries K) (s : ℕ) : PowerSeries K[X] :=
  PowerSeries.map C A - PowerSeries.C X * PowerSeries.X ^ s * PowerSeries.map C B

/-- The quotient `B(t) / D(x, t)` as a power series in `t` over `K[x]`. -/
def logDenomQuotient (A B : PowerSeries K) (s : ℕ) : PowerSeries K[X] :=
  PowerSeries.map C B * PowerSeries.invOfUnit (logDenom A B s) 1

/-- The constant term of `A(t) - x t ^ s B(t)` is one when `A(0) = 1` and `s ≥ 1`. -/
theorem constantCoeff_logDenom {A B : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) : PowerSeries.constantCoeff (logDenom A B s) = 1 := by
  have hA' : PowerSeries.constantCoeff (PowerSeries.map C A) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hA, map_one]
  simp [logDenom, hA', zero_pow (show s ≠ 0 by lia)]

/-- `A(t) - x t ^ s B(t)` is invertible when `A(0) = 1` and `s ≥ 1`. -/
theorem isUnit_logDenom {A B : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) : IsUnit (logDenom A B s) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_logDenom hA hs])

/-- `logDenomQuotient` is the quotient `B / D`. -/
theorem logDenom_mul_quotient {A B : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) :
    logDenom A B s * logDenomQuotient A B s = PowerSeries.map C B := by
  rw [logDenomQuotient, mul_left_comm,
    PowerSeries.mul_invOfUnit _ _ (by simp [constantCoeff_logDenom hA hs]), mul_one]

/-! ### Coefficientwise differentiation in `x` -/

/-- Coefficientwise derivative in `x` of a power series in `t` over `K[x]`. -/
private def coeffDeriv (f : PowerSeries K[X]) : PowerSeries K[X] :=
  PowerSeries.mk fun n => derivative (PowerSeries.coeff n f)

private lemma coeff_coeffDeriv (f : PowerSeries K[X]) (n : ℕ) :
    PowerSeries.coeff n (coeffDeriv f) = derivative (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk _ _

private lemma coeffDeriv_sub (f g : PowerSeries K[X]) :
    coeffDeriv (f - g) = coeffDeriv f - coeffDeriv g := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_neg (f : PowerSeries K[X]) : coeffDeriv (-f) = -coeffDeriv f := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv]

private lemma coeffDeriv_mul (f g : PowerSeries K[X]) :
    coeffDeriv (f * g) = coeffDeriv f * g + f * coeffDeriv g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, map_add, PowerSeries.coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private lemma coeffDeriv_C (p : K[X]) :
    coeffDeriv (PowerSeries.C p) = PowerSeries.C (derivative p) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, PowerSeries.coeff_C]
  split_ifs <;> simp

private lemma coeffDeriv_X_pow (k : ℕ) : coeffDeriv (PowerSeries.X ^ k : PowerSeries K[X]) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_coeffDeriv, PowerSeries.coeff_X_pow, map_zero]
  split_ifs <;> simp

private lemma coeffDeriv_map (A : PowerSeries K) : coeffDeriv (PowerSeries.map C A) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv, PowerSeries.coeff_map]

private lemma coeffDeriv_pow (f : PowerSeries K[X]) (k : ℕ) :
    coeffDeriv (f ^ (k + 1)) = PowerSeries.C (C ((k : K) + 1)) * f ^ k * coeffDeriv f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeffDeriv_mul, ih]
    push_cast
    simp only [map_add, map_one]
    ring

/-- Coefficientwise `x`-differentiation commutes with `t`-differentiation. -/
private lemma coeffDeriv_derivative (f : PowerSeries K[X]) :
    coeffDeriv (PowerSeries.derivative f) = PowerSeries.derivative (coeffDeriv f) := by
  refine PowerSeries.ext fun n => ?_
  simp [coeff_coeffDeriv, PowerSeries.coeff_derivative, derivative_mul]

private lemma coeff_iterate_coeffDeriv (f : PowerSeries K[X]) (k n : ℕ) :
    PowerSeries.coeff n (coeffDeriv^[k] f) = derivative^[k] (PowerSeries.coeff n f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_coeffDeriv, ih]

/-- `∂_x D = -t ^ s B`. -/
private lemma coeffDeriv_logDenom (A B : PowerSeries K) (s : ℕ) :
    coeffDeriv (logDenom A B s) = -(PowerSeries.X ^ s * PowerSeries.map C B) := by
  simp only [logDenom, coeffDeriv_sub, coeffDeriv_mul, coeffDeriv_map, coeffDeriv_C,
    coeffDeriv_X_pow, derivative_X, map_one]
  ring

/-! ### The two derivative identities -/

/-- `∂_x (B / D) = t ^ s (B / D) ^ 2`. -/
private lemma coeffDeriv_quotient {A B : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]} (hG : logDenom A B s * G = PowerSeries.map C B) :
    coeffDeriv G = PowerSeries.X ^ s * G ^ 2 := by
  have h := congrArg coeffDeriv hG
  rw [coeffDeriv_mul, coeffDeriv_logDenom, coeffDeriv_map] at h
  apply (isUnit_logDenom hA hs).mul_left_cancel
  linear_combination h - PowerSeries.X ^ s * G * hG

/-- `∂_x (-log D) = t ^ s B / D`, proved by comparing `t`-derivatives. -/
private lemma coeffDeriv_neg_logOf [CharZero K] {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]} (hG : logDenom A B s * G = PowerSeries.map C B) :
    coeffDeriv (-PowerSeries.logOf (logDenom A B s)) = PowerSeries.X ^ s * G := by
  have hD1 := constantCoeff_logDenom (B := B) hA hs
  have : HasUniqueDiv K[X] := .of_module_rat K[X]
  set D := logDenom A B s
  rw [coeffDeriv_neg, neg_eq_iff_eq_neg]
  apply PowerSeries.derivative.ext
  · rw [← coeffDeriv_derivative]
    apply (isUnit_logDenom (B := B) hA hs).mul_left_cancel
    have h1 := PowerSeries.mul_derivative_logOf D hD1
    have h2 := congrArg coeffDeriv h1
    rw [coeffDeriv_mul, coeffDeriv_logDenom, coeffDeriv_derivative D, coeffDeriv_logDenom]
      at h2
    have h3 := congrArg PowerSeries.derivative hG
    simp only [map_neg, Derivation.leibniz, smul_eq_mul] at h2 h3 ⊢
    linear_combination h2 + PowerSeries.X ^ s * h3 +
      (PowerSeries.derivative (PowerSeries.X ^ s : PowerSeries K[X]) -
        PowerSeries.X ^ s * PowerSeries.derivative (PowerSeries.logOf D)) * hG +
      PowerSeries.X ^ s * G * h1
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffDeriv,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hD1]
    simp [zero_pow (show s ≠ 0 by lia)]

/-- Iterated `x`-derivatives of `t ^ s B / D`. -/
private lemma iterate_coeffDeriv_mul_quotient {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1) {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]}
    (hG : logDenom A B s * G = PowerSeries.map C B) (k : ℕ) :
    coeffDeriv^[k] (PowerSeries.X ^ s * G) =
      PowerSeries.C (C (k ! : K)) * (PowerSeries.X ^ (s * (k + 1)) * G ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, coeffDeriv_mul, coeffDeriv_C, derivative_C,
      map_zero, zero_mul, zero_add, coeffDeriv_mul, coeffDeriv_X_pow, zero_mul, zero_add,
      coeffDeriv_pow, coeffDeriv_quotient hA hs hG]
    push_cast [Nat.factorial_succ]
    simp only [map_mul, map_add, map_one, map_natCast]
    ring

/-! ### The logarithmic-denominator identity -/

/-- **Logarithmic-denominator identity** (issue #2314 / #2310, (7)).  Let `A(0) = 1`, `s ≥ 1`,
`D = A(t) - x t ^ s B(t)` and `-log D = ∑ C_N t ^ N / N`.  For `G = B / D` (any `G` with
`D G = B`), `r ≥ 1` and `m ≥ 0`,
`∂_x ^ r C_{m + s r} = (m + s r) (r - 1)! [t ^ m] G ^ r`. -/
theorem iterate_derivative_logNewtonSum [CharZero K] {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1) {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]}
    (hG : logDenom A B s * G = PowerSeries.map C B) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    derivative^[r] (logNewtonSum (logDenom A B s) (m + s * r)) =
      C (((m + s * r : ℕ) : K) * ((r - 1) ! : K)) * PowerSeries.coeff m (G ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by lia⟩
  have h := coeff_iterate_coeffDeriv (-PowerSeries.logOf (logDenom A B s)) (k + 1)
    (m + s * (k + 1))
  rw [Function.iterate_succ_apply, coeffDeriv_neg_logOf hA hs hG,
    iterate_coeffDeriv_mul_quotient hA hs hG, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul'] at h
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel] at h
  rw [logNewtonSum, iterate_derivative_natCast_mul, ← h, map_mul, mul_assoc, C_eq_natCast]
  simp

/-- The scalar factor `(m + s r) (r - 1)!` in `iterate_derivative_logNewtonSum` is nonzero, so
`[t ^ m] (B / D) ^ r` is a positive multiple of `∂_x ^ r C_{m + s r}`. -/
theorem coeff_pow_logDenom_quotient [CharZero K] {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1) {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]}
    (hG : logDenom A B s * G = PowerSeries.map C B) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    PowerSeries.coeff m (G ^ r) =
      C ((((m + s * r : ℕ) : K) * ((r - 1) ! : K))⁻¹) *
        derivative^[r] (logNewtonSum (logDenom A B s) (m + s * r)) := by
  have hκ : ((m + s * r : ℕ) : K) * ((r - 1) ! : K) ≠ 0 := by
    have : m + s * r ≠ 0 := by nlinarith
    exact mul_ne_zero (Nat.cast_ne_zero.mpr this) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [iterate_derivative_logNewtonSum hA hs hG hr m, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hκ, map_one, one_mul]

/-! ### The cubic case (6) as a corollary -/

/-- The cubic denominator `1 - a t - (b + c x) t ^ 2 - d x t ^ 3` is `A(t) - x t ^ 2 B(t)` with
`A = 1 - a t - b t ^ 2` and `B = c + d t`. -/
theorem cubicNewtonDenom_eq_logDenom (a b c d : ℝ) :
    cubicNewtonDenom a b c d =
      logDenom (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2)
        (PowerSeries.C c + PowerSeries.C d * PowerSeries.X) 2 := by
  simp only [cubicNewtonDenom, logDenom, map_sub, map_add, map_mul, map_one, map_pow,
    PowerSeries.map_C, PowerSeries.map_X]
  ring

/-- The series `∑_{n ≥ 0} C_{n+1} t ^ n` of shifted cubic Newton sums is `-D' / D`. -/
private lemma cubicNewtonDenom_mul_shift (a b c d : ℝ) :
    cubicNewtonDenom a b c d * PowerSeries.mk (fun n => cubicNewtonSum a b c d (n + 1)) =
      -PowerSeries.derivative (cubicNewtonDenom a b c d) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | _ | _ | n
  · simp [cubicNewtonDenom, sub_mul, add_mul, mul_assoc]
  · simp [cubicNewtonDenom, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, C_ofNat]
    ring
  · have e := cubicNewtonSum_succ_succ_succ a b c d 0
    simp only [Nat.zero_add, cubicNewtonSum_zero, cubicNewtonSum_one, cubicNewtonSum_two] at e
    simp [cubicNewtonDenom, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, C_ofNat, e]
    ring
  · have e := cubicNewtonSum_succ_succ_succ a b c d (n + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at e
    simp [cubicNewtonDenom, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, e]
    ring

/-- The recurrence-defined `cubicNewtonSum` are the Newton sums of `cubicNewtonDenom`:
`-log D = ∑_{n ≥ 1} C_n t ^ n / n`. -/
theorem cubicNewtonSum_eq_logNewtonSum (a b c d : ℝ) (n : ℕ) :
    cubicNewtonSum a b c d (n + 1) = logNewtonSum (cubicNewtonDenom a b c d) (n + 1) := by
  set D := cubicNewtonDenom a b c d
  have hD1 : PowerSeries.constantCoeff D = 1 := by simp [D, cubicNewtonDenom]
  have hS : PowerSeries.mk (fun n => cubicNewtonSum a b c d (n + 1)) =
      -PowerSeries.derivative (PowerSeries.logOf D) := by
    have hU : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hD1])
    apply hU.mul_left_cancel
    rw [cubicNewtonDenom_mul_shift, mul_neg, PowerSeries.mul_derivative_logOf D hD1]
  have h := congrArg (PowerSeries.coeff n) hS
  rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_derivative] at h
  rw [h, logNewtonSum, map_neg]
  push_cast
  ring

/-- **The cubic identity (6) from (7).**  For `r ≥ 1`,
`∂_x ^ r C_{m+2r} = (m + 2 r) (r - 1)! [t ^ m] ((c + d t) / D) ^ r`, obtained from the general
logarithmic-denominator identity `iterate_derivative_logNewtonSum`. -/
theorem iterate_derivative_cubicNewtonSum_of_log (a b c d : ℝ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    derivative^[r] (cubicNewtonSum a b c d (m + 2 * r)) =
      C (((m + 2 * r : ℕ) : ℝ) * ((r - 1) ! : ℝ)) *
        PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r) := by
  have hG := cubicNewtonDenom_mul_quotient a b c d
  rw [cubicNewtonDenom_eq_logDenom] at hG
  have hG' : logDenom (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2)
      (PowerSeries.C c + PowerSeries.C d * PowerSeries.X) 2 * cubicNewtonQuotient a b c d =
        PowerSeries.map C (PowerSeries.C c + PowerSeries.C d * PowerSeries.X) := by
    rw [hG]
    simp [PowerSeries.map_C, PowerSeries.map_X]
  have hA : PowerSeries.constantCoeff
      (1 - PowerSeries.C a * PowerSeries.X - PowerSeries.C b * PowerSeries.X ^ 2 :
        PowerSeries ℝ) = 1 := by
    simp
  have h := iterate_derivative_logNewtonSum hA one_le_two hG' hr m
  rw [← cubicNewtonDenom_eq_logDenom] at h
  obtain ⟨k, hk⟩ : ∃ k, m + 2 * r = k + 1 := ⟨m + 2 * r - 1, by lia⟩
  rw [← h, hk, cubicNewtonSum_eq_logNewtonSum]

end RealRooted
