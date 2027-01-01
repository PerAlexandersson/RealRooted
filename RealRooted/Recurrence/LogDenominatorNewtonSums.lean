module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import RealRooted.Recurrence.CubicNewtonPowers
import Mathlib.RingTheory.PowerSeries.Derivative
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import RealRooted.Mathlib.RingTheory.PowerSeries.CoeffDerivative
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
open PowerSeries (coeffDerivative coeff_coeffDerivative coeff_iterate_coeffDerivative
  coeffDerivative_sub coeffDerivative_neg coeffDerivative_mul coeffDerivative_C
  coeffDerivative_X_pow coeffDerivative_pow coeffDerivative_map_C coeffDerivative_derivative)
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

/-- `∂_x D = -t ^ s B`. -/
private lemma coeffDeriv_logDenom (A B : PowerSeries K) (s : ℕ) :
    coeffDerivative (logDenom A B s) = -(PowerSeries.X ^ s * PowerSeries.map C B) := by
  simp only [logDenom, coeffDerivative_sub, coeffDerivative_mul, coeffDerivative_map_C,
    coeffDerivative_C, coeffDerivative_X_pow, derivative_X, map_one]
  ring

/-! ### The two derivative identities -/

/-- `∂_x (B / D) = t ^ s (B / D) ^ 2`. -/
private lemma coeffDeriv_quotient {A B : PowerSeries K} (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]} (hG : logDenom A B s * G = PowerSeries.map C B) :
    coeffDerivative G = PowerSeries.X ^ s * G ^ 2 := by
  have h := congrArg coeffDerivative hG
  rw [coeffDerivative_mul, coeffDeriv_logDenom, coeffDerivative_map_C] at h
  apply (isUnit_logDenom hA hs).mul_left_cancel
  linear_combination h - PowerSeries.X ^ s * G * hG

/-- `∂_x (-log D) = t ^ s B / D`, proved by comparing `t`-derivatives. -/
private lemma coeffDeriv_neg_logOf [CharZero K] {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1)
    {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]} (hG : logDenom A B s * G = PowerSeries.map C B) :
    coeffDerivative (-PowerSeries.logOf (logDenom A B s)) = PowerSeries.X ^ s * G := by
  have hD1 := constantCoeff_logDenom (B := B) hA hs
  have : HasUniqueDiv K[X] := .of_module_rat K[X]
  set D := logDenom A B s
  rw [coeffDerivative_neg, neg_eq_iff_eq_neg]
  apply PowerSeries.derivative.ext
  · rw [← coeffDerivative_derivative]
    apply (isUnit_logDenom (B := B) hA hs).mul_left_cancel
    have h1 := PowerSeries.mul_derivative_logOf D hD1
    have h2 := congrArg coeffDerivative h1
    rw [coeffDerivative_mul, coeffDeriv_logDenom, coeffDerivative_derivative D, coeffDeriv_logDenom]
      at h2
    have h3 := congrArg PowerSeries.derivative hG
    simp only [map_neg, Derivation.leibniz, smul_eq_mul] at h2 h3 ⊢
    linear_combination h2 + PowerSeries.X ^ s * h3 +
      (PowerSeries.derivative (PowerSeries.X ^ s : PowerSeries K[X]) -
        PowerSeries.X ^ s * PowerSeries.derivative (PowerSeries.logOf D)) * hG +
      PowerSeries.X ^ s * G * h1
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coeffDerivative,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hD1]
    simp [zero_pow (show s ≠ 0 by lia)]

/-- Iterated `x`-derivatives of `t ^ s B / D`. -/
private lemma iterate_coeffDeriv_mul_quotient {A B : PowerSeries K}
    (hA : PowerSeries.constantCoeff A = 1) {s : ℕ} (hs : 1 ≤ s) {G : PowerSeries K[X]}
    (hG : logDenom A B s * G = PowerSeries.map C B) (k : ℕ) :
    coeffDerivative^[k] (PowerSeries.X ^ s * G) =
      PowerSeries.C (C (k ! : K)) * (PowerSeries.X ^ (s * (k + 1)) * G ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, coeffDerivative_mul, coeffDerivative_C, derivative_C,
      map_zero, zero_mul, zero_add, coeffDerivative_mul, coeffDerivative_X_pow, zero_mul, zero_add,
      coeffDerivative_pow, coeffDeriv_quotient hA hs hG]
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
  have h := coeff_iterate_coeffDerivative (-PowerSeries.logOf (logDenom A B s)) (k + 1)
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
  rcases n with _ | _ | _ | n <;>
    simp [cubicNewtonDenom, sub_mul, add_mul, mul_assoc, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X, C_ofNat, cubicNewtonSum_succ_succ_succ, Nat.add_assoc] <;>
    ring

/-- The recurrence-defined `cubicNewtonSum` are the Newton sums of `cubicNewtonDenom`:
`-log D = ∑_{n ≥ 1} C_n t ^ n / n`. -/
theorem cubicNewtonSum_eq_logNewtonSum (a b c d : ℝ) (n : ℕ) :
    cubicNewtonSum a b c d (n + 1) = logNewtonSum (cubicNewtonDenom a b c d) (n + 1) := by
  set D := cubicNewtonDenom a b c d
  have hD1 : PowerSeries.constantCoeff D = 1 := by simp [D, cubicNewtonDenom]
  have hS : PowerSeries.mk (fun n => cubicNewtonSum a b c d (n + 1)) =
      -PowerSeries.derivative (PowerSeries.logOf D) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hD1]) : IsUnit D).mul_left_cancel (by
      rw [cubicNewtonDenom_mul_shift, mul_neg, PowerSeries.mul_derivative_logOf D hD1])
  have h := congrArg (PowerSeries.coeff n) hS
  rw [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_derivative] at h
  simp [h, logNewtonSum, mul_comm]

/-- **The cubic identity (6) from (7).**  For `r ≥ 1`,
`∂_x ^ r C_{m+2r} = (m + 2 r) (r - 1)! [t ^ m] ((c + d t) / D) ^ r`, obtained from the general
logarithmic-denominator identity `iterate_derivative_logNewtonSum`. -/
theorem iterate_derivative_cubicNewtonSum_of_log (a b c d : ℝ) {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    derivative^[r] (cubicNewtonSum a b c d (m + 2 * r)) =
      C (((m + 2 * r : ℕ) : ℝ) * ((r - 1) ! : ℝ)) *
        PowerSeries.coeff m (cubicNewtonQuotient a b c d ^ r) := by
  obtain ⟨k, hk⟩ : ∃ k, m + 2 * r = k + 1 := ⟨m + 2 * r - 1, by lia⟩
  rw [hk, cubicNewtonSum_eq_logNewtonSum, cubicNewtonDenom_eq_logDenom, ← hk]
  refine iterate_derivative_logNewtonSum (by simp) one_le_two ?_ hr m
  rw [← cubicNewtonDenom_eq_logDenom, cubicNewtonDenom_mul_quotient]
  simp [PowerSeries.map_C, PowerSeries.map_X]

end RealRooted
