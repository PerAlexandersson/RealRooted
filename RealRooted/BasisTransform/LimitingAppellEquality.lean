module

public import RealRooted.BasisTransform.LimitingAppell
public import RealRooted.BasisTransform.LimitingAppellMoments
public import RealRooted.Mathlib.RingTheory.PowerSeries.NewtonSums
import RealRooted.Mathlib.RingTheory.PowerSeries.LogarithmMul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Equality rigidity for limiting Appell coefficients

The second Newton moment vanishes precisely at equality in the sharp second
coefficient bound. The shifted Hankel matrix then has a zero first column,
so every higher Newton moment vanishes. The formal logarithm is linear,
which determines every coefficient by the exponential recurrence.

This proves the equality classification in
[RealRooted issue #2181](https://github.com/PerAlexandersson/RealRooted/issues/2181).
-/

public section

open Polynomial Matrix

namespace RealRooted.LimitingAppell

/-- Equality in the second coefficient bound makes every Newton moment of
index at least two vanish. -/
theorem moment_eq_zero_of_coeff_two_eq_half_square
    {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits)
    (heq : d 2 = d 1 ^ 2 / 2) (k : ℕ) :
    limitingAppellMoment d (k + 2) = 0 := by
  have hm : limitingAppellMoment d 2 = 0 := by
    rw [limitingAppellMoment_two, heq]
    ring
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i j => limitingAppellMoment d (i.val + j.val + 2)
  have hM : M.PosSemidef := posSemidef_limitingAppellMoment hd hs (k + 1) 1
  have hq : star (Pi.single (0 : Fin (k + 1)) (1 : ℝ)) ⬝ᵥ
      M *ᵥ Pi.single 0 1 = 0 := by
    rw [star_trivial, single_dotProduct, one_mul, Matrix.mulVec_single_one]
    exact hm
  have hz := congrFun (hM.dotProduct_mulVec_zero_iff.mp hq) ⟨k, by lia⟩
  rw [Matrix.mulVec_single_one] at hz
  exact hz

/-- At equality, the formal logarithm of the coefficient series is linear. -/
theorem logOf_eq_C_mul_X_of_coeff_two_eq_half_square
    {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits)
    (heq : d 2 = d 1 ^ 2 / 2) :
    PowerSeries.logOf (PowerSeries.mk d) = PowerSeries.C (d 1) * PowerSeries.X := by
  ext k
  cases k with
  | zero =>
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero] using
      PowerSeries.constantCoeff_logOf (f := PowerSeries.mk d) (by simpa using hd)
  | succ k =>
    have hlog := limitingAppellMoment_eq_signed_coeff_logOf hd hs
      (Nat.succ_pos k)
    cases k with
    | zero =>
      simpa using hlog.symm
    | succ k =>
      have hz := moment_eq_zero_of_coeff_two_eq_half_square hd hs heq k
      change limitingAppellMoment d (k + 2) = _ at hlog
      rw [hz] at hlog
      have hfactor : (-1 : ℝ) ^ (k + 2 + 1) * (k + 2 : ℕ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
      have hc := (mul_eq_zero.mp hlog.symm).resolve_left hfactor
      simpa using hc

/-- Equality in the second coefficient bound forces exponential data at
every index. -/
theorem coeff_eq_pow_div_factorial_of_coeff_two_eq_half_square
    {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits)
    (heq : d 2 = d 1 ^ 2 / 2) (j : ℕ) :
    d j = d 1 ^ j / (j.factorial : ℝ) := by
  have hlog := logOf_eq_C_mul_X_of_coeff_two_eq_half_square hd hs heq
  have hderiv := PowerSeries.mul_derivative_logOf (PowerSeries.mk d) (by simpa using hd)
  rw [hlog] at hderiv
  have hrec (n : ℕ) : d (n + 1) * (n + 1 : ℕ) = d n * d 1 := by
    have h := congrArg (PowerSeries.coeff n) hderiv
    simpa [PowerSeries.coeff_derivative, PowerSeries.derivative_C,
      PowerSeries.derivative_X, PowerSeries.coeff_mul_C] using h.symm
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    have h := hrec j
    rw [ih] at h
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    push_cast at h
    push_cast
    field_simp at h ⊢
    linear_combination h

/-- The second coefficient attains its bound exactly for exponential data. -/
theorem coeff_two_eq_half_square_iff_coeff_eq_pow_div_factorial
    {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    d 2 = d 1 ^ 2 / 2 ↔ ∀ j, d j = d 1 ^ j / (j.factorial : ℝ) := by
  exact ⟨fun h => coeff_eq_pow_div_factorial_of_coeff_two_eq_half_square hd hs h,
    coeff_two_eq_half_square_of_eq_pow_div_factorial⟩

/-- Equality in the second coefficient bound characterizes the Gaussian
limiting Appell family in every degree. -/
theorem coeff_two_eq_half_square_iff_forall_polynomial_eq
    {d : ℕ → ℝ} (hd : d 0 = 1)
    (hs : ∀ N, (limitingAppellPolynomial d N).Splits) :
    d 2 = d 1 ^ 2 / 2 ↔ ∀ N, limitingAppellPolynomial d N =
      limitingAppellPolynomial (fun j => d 1 ^ j / (j.factorial : ℝ)) N := by
  rw [forall_polynomial_eq_iff_coeff_eq_pow_div_factorial]
  exact coeff_two_eq_half_square_iff_coeff_eq_pow_div_factorial hd hs

/-- Equality rigidity for the even differential coefficients of a monic
basis transform preserving polynomials with nonpositive roots. -/
theorem appellCoefficient_eq_pow_div_factorial_of_coeff_two_eq_half_square
    {P : ℕ → ℝ[X]} (hdeg : ∀ n, (P n).natDegree = n)
    (hmonic : ∀ n, (P n).Monic)
    (hpres : ∀ p : ℝ[X], p.Splits →
      (∀ r ∈ p.roots, r ≤ 0) → (basisTransform P p).Splits)
    (heq : (appellCoefficient P 4).coeff 2 = (appellCoefficient P 2).coeff 1 ^ 2 / 2)
    (j : ℕ) :
    (appellCoefficient P (2 * j)).coeff j =
      (appellCoefficient P 2).coeff 1 ^ j / (j.factorial : ℝ) := by
  exact coeff_eq_pow_div_factorial_of_coeff_two_eq_half_square
    (d := fun k => (appellCoefficient P (2 * k)).coeff k)
    (coeff_zero_appellCoefficient_zero_eq_one hdeg hmonic hpres)
    (limitingAppellPolynomial_splits_of_basisTransform hdeg hmonic hpres) heq j

end RealRooted.LimitingAppell
