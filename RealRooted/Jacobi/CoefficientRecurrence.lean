module

public import RealRooted.Jacobi.CoefficientFamily
import RealRooted.Jacobi.CoefficientODE

/-!
# Three-term recognition for the Jacobi coefficient family

We derive a denominator-cleared three-term recurrence from the derivative recurrence and
second-order equation. It gives model recognition, including the off-diagonal family with
parameters `(1, 2)`, from two initial rows.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Denominator in the denominator-cleared Jacobi three-term recurrence. -/
@[expose]
def jacobiCoefficientLagDen (n : ℕ) (a b : ℝ) : ℝ :=
  2 * (n + a + 2) * (n + a + b + 2) * (2 * n + a + b + 2)

/-- Constant part of the middle-row multiplier in the Jacobi three-term recurrence. -/
@[expose]
def jacobiCoefficientLagConstant (n : ℕ) (a b : ℝ) : ℝ :=
  (2 * n + a + b + 3) *
    ((2 * n + a + b + 2) * (2 * n + a + b + 4) + a ^ 2 - b ^ 2)

/-- Linear part of the middle-row multiplier in the Jacobi three-term recurrence. -/
@[expose]
def jacobiCoefficientLagX (n : ℕ) (a b : ℝ) : ℝ :=
  (2 * n + a + b + 3) *
    ((2 * n + a + b + 2) * (2 * n + a + b + 4) - a ^ 2 + b ^ 2)

/-- Scalar multiplying `(1-X)^2` in the Jacobi three-term recurrence. -/
@[expose]
def jacobiCoefficientLagWeight (n : ℕ) (a b : ℝ) : ℝ :=
  2 * (n + 1) * (n + b + 1) * (2 * n + a + b + 4)

/-- A first-order differential step with the common quadratic derivative multiplier. -/
private def quadraticDerivativeStep (r v u : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (C r + C v * X) * p + C u * X * (1 - X) * p.derivative

/-- The unnormalized first-order Jacobi step, used only in the operator certificate. -/
private def jacobiRowStep (n : ℕ) (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  quadraticDerivativeStep (jacobiCoefficientRecurrenceDen n a b)
    (jacobiCoefficientXWeight n a b) (jacobiCoefficientDerivativeWeight n a b) p

/-- The three-term denominator is positive throughout the positive Jacobi parameter range. -/
theorem jacobiCoefficientLagDen_pos (n : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) : 0 < jacobiCoefficientLagDen n a b := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold jacobiCoefficientLagDen
  exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)

/-- Product-rule certificate eliminating the second derivative in two consecutive steps. -/
private lemma jacobiRowStep_certificate (n : ℕ) (a b : ℝ) (p : ℝ[X]) :
    C (2 * jacobiCoefficientDerivativeWeight n a b) *
        jacobiRowStep (n + 1) a b (jacobiRowStep n a b p) -
      (C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
        jacobiRowStep n a b p +
      C (jacobiCoefficientLagWeight n a b * jacobiCoefficientRecurrenceDen n a b) *
        (1 - X) ^ 2 * p =
      C (2 * (jacobiCoefficientDerivativeWeight n a b) ^ 2 *
        jacobiCoefficientDerivativeWeight (n + 1) a b) * X * (1 - X) *
        jacobiCoefficientOperator n a b p := by
  simp only [jacobiRowStep, quadraticDerivativeStep, jacobiCoefficientOperator,
    derivative_add, derivative_mul, derivative_C, derivative_X, derivative_sub,
    derivative_one, zero_add, zero_mul, zero_sub, mul_one]
  apply Polynomial.funext
  intro z
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_neg, eval_one,
    jacobiCoefficientXWeight, jacobiCoefficientRecurrenceDen, jacobiCoefficientDerivativeWeight,
    jacobiCoefficientLagConstant, jacobiCoefficientLagX, jacobiCoefficientLagWeight,
    Nat.cast_add, Nat.cast_one]
  ring

/-- The first three rows satisfy the three-term identity, including the singular
first-order denominator case `a+b=-1`. -/
private lemma jacobi_three_term_zero {a b : ℝ} (ha : -1 < a) :
    C (2 * (a + 2) * (a + b + 2) ^ 2) * jacobiCoefficientPolynomial 2 a b =
      (C ((a + b + 3) * ((a + b + 2) * (a + b + 4) + a ^ 2 - b ^ 2)) +
        C ((a + b + 3) * ((a + b + 2) * (a + b + 4) - a ^ 2 + b ^ 2)) * X) *
        jacobiCoefficientPolynomial 1 a b -
      C (2 * (b + 1) * (a + b + 4)) * (1 - X) ^ 2 := by
  have ha₁ : a + 1 ≠ 0 := by linarith
  have ha₂ : a + 2 ≠ 0 := by linarith
  apply Polynomial.funext
  intro z
  norm_num [jacobiCoefficientPolynomial, Finset.sum_range_succ, jacobiCoefficient,
    Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_left, smeval_mul,
    smeval_X, smeval_comp, smeval_sub, smeval_one]
  rw [show a + 2 - 1 = a + 1 by ring]
  field_simp [ha₁, ha₂]
  ring

/-- The Jacobi coefficient family satisfies its denominator-cleared three-term recurrence
whenever the first-order recurrence denominator at this rank is nonzero. -/
private theorem jacobi_three_term_of_den_ne_zero (n : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hden : jacobiCoefficientRecurrenceDen n a b ≠ 0) :
    C (jacobiCoefficientLagDen n a b) * jacobiCoefficientPolynomial (n + 2) a b =
      (C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
        jacobiCoefficientPolynomial (n + 1) a b -
      C (jacobiCoefficientLagWeight n a b) * (1 - X) ^ 2 *
        jacobiCoefficientPolynomial n a b := by
  let p := jacobiCoefficientPolynomial n a b
  let q := jacobiCoefficientPolynomial (n + 1) a b
  let r := jacobiCoefficientPolynomial (n + 2) a b
  have hstep : jacobiRowStep n a b p = C (jacobiCoefficientRecurrenceDen n a b) * q :=
    (jacobiCoefficientPolynomial_derivative_recurrence n ha hb).symm
  have hnext : jacobiRowStep (n + 1) a b q =
      C (jacobiCoefficientRecurrenceDen (n + 1) a b) * r := by
    simpa only [jacobiRowStep, quadraticDerivativeStep, q, r, Nat.add_assoc] using
      (jacobiCoefficientPolynomial_derivative_recurrence (n + 1) ha hb).symm
  have hcert := jacobiRowStep_certificate n a b p
  rw [jacobiCoefficientOperator_jacobiCoefficientPolynomial n ha, mul_zero, hstep] at hcert
  have hcomm (s : ℝ) : jacobiRowStep (n + 1) a b (C s * q) =
      C s * jacobiRowStep (n + 1) a b q := by
    simp only [jacobiRowStep, quadraticDerivativeStep, derivative_mul, derivative_C,
      zero_mul, zero_add]
    ring
  rw [hcomm, hnext] at hcert
  simp only [map_mul] at hcert
  have hfactor : jacobiCoefficientLagDen n a b =
      2 * jacobiCoefficientDerivativeWeight n a b *
        jacobiCoefficientRecurrenceDen (n + 1) a b := by
    simp only [jacobiCoefficientLagDen, jacobiCoefficientDerivativeWeight,
      jacobiCoefficientRecurrenceDen, Nat.cast_add, Nat.cast_one]
    ring
  apply mul_left_cancel₀ (show (C (jacobiCoefficientRecurrenceDen n a b) : ℝ[X]) ≠ 0
    from C_ne_zero.mpr hden)
  rw [hfactor]
  simp only [map_mul]
  change C (jacobiCoefficientRecurrenceDen n a b) *
      (C (2 : ℝ) * C (jacobiCoefficientDerivativeWeight n a b) *
        C (jacobiCoefficientRecurrenceDen (n + 1) a b) * r) = _
  linear_combination hcert

/-- The Jacobi coefficient family satisfies its denominator-cleared three-term recurrence
throughout the full positive Jacobi parameter range, including the rank-zero exception
in the first-order recurrence. -/
theorem jacobiCoefficientPolynomial_three_term (n : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    C (jacobiCoefficientLagDen n a b) * jacobiCoefficientPolynomial (n + 2) a b =
      (C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
        jacobiCoefficientPolynomial (n + 1) a b -
      C (jacobiCoefficientLagWeight n a b) * (1 - X) ^ 2 *
        jacobiCoefficientPolynomial n a b := by
  cases n with
  | zero =>
      simpa only [jacobiCoefficientLagDen, jacobiCoefficientLagConstant,
        jacobiCoefficientLagX, jacobiCoefficientLagWeight, jacobiCoefficientPolynomial_zero,
        Nat.cast_zero, mul_zero, zero_add, one_mul, mul_one, pow_two, mul_assoc] using
        jacobi_three_term_zero (b := b) ha
  | succ n =>
      apply jacobi_three_term_of_den_ne_zero (n + 1) ha hb
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      unfold jacobiCoefficientRecurrenceDen
      simp only [Nat.cast_add, Nat.cast_one]
      exact (mul_pos (by linarith) (by linarith)).ne'

/-- Two seeds and the denominator-cleared three-term recurrence recognize the Jacobi family
throughout the full positive parameter range. -/
theorem eq_jacobiCoefficientPolynomial_of_three_term (P : ℕ → ℝ[X]) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b)
    (hzero : P 0 = jacobiCoefficientPolynomial 0 a b)
    (hone : P 1 = jacobiCoefficientPolynomial 1 a b)
    (hrec : ∀ n, C (jacobiCoefficientLagDen n a b) * P (n + 2) =
      (C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
        P (n + 1) - C (jacobiCoefficientLagWeight n a b) * (1 - X) ^ 2 * P n) :
    ∀ n, P n = jacobiCoefficientPolynomial n a b := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more n ih ih' =>
      have h := hrec n
      rw [ih, ih', ← jacobiCoefficientPolynomial_three_term n ha hb] at h
      exact mul_left_cancel₀ (C_ne_zero.mpr (jacobiCoefficientLagDen_pos n ha hb).ne') h

/-- Recognition from a three-term recurrence after arbitrary nonzero row scalings.
This transports the model identity itself, rather than only its root properties. -/
theorem eq_C_mul_jacobiCoefficientPolynomial_of_three_term
    (P : ℕ → ℝ[X]) (s : ℕ → ℝ) (hs : ∀ n, s n ≠ 0) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b)
    (hzero : P 0 = C (s 0) * jacobiCoefficientPolynomial 0 a b)
    (hone : P 1 = C (s 1) * jacobiCoefficientPolynomial 1 a b)
    (hrec : ∀ n, C (jacobiCoefficientLagDen n a b) * P (n + 2) =
      C (s (n + 2) / s (n + 1)) *
        (C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
        P (n + 1) - C (s (n + 2) / s n * jacobiCoefficientLagWeight n a b) *
        (1 - X) ^ 2 * P n) :
    ∀ n, P n = C (s n) * jacobiCoefficientPolynomial n a b := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more n ih ih' =>
      apply mul_left_cancel₀ (C_ne_zero.mpr (jacobiCoefficientLagDen_pos n ha hb).ne')
      rw [hrec, ih, ih', mul_left_comm _ (C (s (n + 2))),
        jacobiCoefficientPolynomial_three_term n ha hb]
      apply Polynomial.funext
      intro z
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      field_simp [hs]

end RealRooted
