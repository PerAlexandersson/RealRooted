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

/-- Five scalar identities certify elimination of the second derivative in two steps. -/
private lemma quadraticDerivativeStep_certificate
    (r v u r' v' u' t z w c d e : ℝ) (p : ℝ[X])
    (h₀ : 2 * u * r' * r - t * r + w * r = 0)
    (h₁ : 2 * u * (r' * v + v' * r + u' * v) - t * v - z * r - 2 * w * r =
      -(2 * u ^ 2 * u' * e))
    (h₂ : 2 * u * (v' * v - u' * v) - z * v + w * r = 2 * u ^ 2 * u' * e)
    (h₃ : 2 * u * (u * r' + u' * r + u' * u) - t * u = 2 * u ^ 2 * u' * c)
    (h₄ : 2 * u * (u * v' + u' * v - 2 * u' * u) - z * u = 2 * u ^ 2 * u' * d) :
    C (2 * u) * quadraticDerivativeStep r' v' u' (quadraticDerivativeStep r v u p) -
      (C t + C z * X) * quadraticDerivativeStep r v u p + C (w * r) * (1 - X) ^ 2 * p =
      C (2 * u ^ 2 * u') * X * (1 - X) *
        (X * (1 - X) * p.derivative.derivative +
          (C c + C d * X) * p.derivative - C e * p) := by
  have h₀' := congrArg (C : ℝ → ℝ[X]) h₀
  have h₁' := congrArg (C : ℝ → ℝ[X]) h₁
  have h₂' := congrArg (C : ℝ → ℝ[X]) h₂
  have h₃' := congrArg (C : ℝ → ℝ[X]) h₃
  have h₄' := congrArg (C : ℝ → ℝ[X]) h₄
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero]
    at h₀' h₁' h₂' h₃' h₄'
  unfold quadraticDerivativeStep
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_sub, derivative_one, zero_add, zero_mul, zero_sub, mul_one,
    map_mul, map_pow, map_ofNat]
  linear_combination p * h₀' + X * p * h₁' + X ^ 2 * p * h₂' +
    X * (1 - X) * p.derivative * h₃' + X ^ 2 * (1 - X) * p.derivative * h₄'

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
  unfold jacobiRowStep jacobiCoefficientOperator
  apply quadraticDerivativeStep_certificate <;>
    simp only [jacobiCoefficientXWeight, jacobiCoefficientRecurrenceDen,
      jacobiCoefficientDerivativeWeight, jacobiCoefficientLagConstant, jacobiCoefficientLagX,
      jacobiCoefficientLagWeight, Nat.cast_add, Nat.cast_one] <;> ring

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
  have h₁ := jacobiCoefficientPolynomial_coeff_succ 1 0 (b := b) ha
  have h₂ := jacobiCoefficientPolynomial_coeff_succ 2 0 (b := b) ha
  have h₃ := jacobiCoefficientPolynomial_coeff_succ 2 1 (b := b) ha
  norm_num only [jacobiCoefficientPolynomial_coeff_zero, Nat.cast_zero, Nat.cast_one,
    zero_add, add_zero, one_mul, mul_one, sub_zero, Nat.reduceAdd, Nat.cast_ofNat] at h₁ h₂ h₃
  have hc₁ : (jacobiCoefficientPolynomial 1 a b).coeff 1 = (b + 1) / (a + 1) := by
    apply (eq_div_iff ha₁).mpr
    linear_combination h₁
  have hc₂ : (jacobiCoefficientPolynomial 2 a b).coeff 1 = 2 * (b + 2) / (a + 1) := by
    apply (eq_div_iff ha₁).mpr
    linear_combination h₂
  have hc₃ : (jacobiCoefficientPolynomial 2 a b).coeff 2 =
      (b + 1) * (b + 2) / ((a + 1) * (a + 2)) := by
    rw [hc₂] at h₃
    field_simp [ha₁] at h₃
    apply (eq_div_iff (mul_ne_zero ha₁ ha₂)).mpr
    linear_combination h₃
  let d := 2 * (a + 2) * (a + b + 2) ^ 2
  let t := (a + b + 3) * ((a + b + 2) * (a + b + 4) + a ^ 2 - b ^ 2)
  let z := (a + b + 3) * ((a + b + 2) * (a + b + 4) - a ^ 2 + b ^ 2)
  let w := 2 * (b + 1) * (a + b + 4)
  change C d * jacobiCoefficientPolynomial 2 a b =
    (C t + C z * X) * jacobiCoefficientPolynomial 1 a b - C w * (1 - X) ^ 2
  have hform (p : ℝ[X]) : (C t + C z * X) * p - C w * (1 - X) ^ 2 =
      C t * p + C z * (X * p) - C w + C (2 * w) * X - C w * X ^ 2 := by
    simp only [map_mul, map_ofNat]
    ring
  rw [hform]
  ext k
  rcases k with _ | _ | _ | k
  · simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_C_zero, coeff_X_mul_zero,
      jacobiCoefficientPolynomial_coeff_zero, coeff_X_zero, coeff_X_pow, mul_one, mul_zero]
    norm_num
    dsimp [d, t, w]
    ring
  · simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_C_succ, coeff_X_mul,
      jacobiCoefficientPolynomial_coeff_zero, hc₁, hc₂, coeff_X_pow]
    norm_num
    dsimp [d, t, z, w]
    field_simp [ha₁]
    ring
  · have hzero : (jacobiCoefficientPolynomial 1 a b).coeff 2 = 0 := by
      simp [coeff_jacobiCoefficientPolynomial]
    simp only [coeff_C_mul, coeff_add, coeff_sub, coeff_C_succ, coeff_X_mul,
      hc₁, hc₃, hzero, coeff_X, coeff_X_pow]
    norm_num
    dsimp [d, z, w]
    field_simp [ha₁, ha₂]
    ring
  · simp [coeff_C_mul, coeff_jacobiCoefficientPolynomial,
      show ¬ k + 3 ≤ 2 by lia, show ¬ k + 3 ≤ 1 by lia, show ¬ k + 2 ≤ 1 by lia]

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
      have h := hrec n
      rw [ih, ih'] at h
      have hs₀ : (C (s (n + 2) / s n) * C (s n) : ℝ[X]) = C (s (n + 2)) := by
        rw [← map_mul, div_mul_cancel₀ _ (hs n)]
      have hs₁ : (C (s (n + 2) / s (n + 1)) * C (s (n + 1)) : ℝ[X]) =
          C (s (n + 2)) := by
        rw [← map_mul, div_mul_cancel₀ _ (hs (n + 1))]
      apply mul_left_cancel₀ (C_ne_zero.mpr (jacobiCoefficientLagDen_pos n ha hb).ne')
      calc
        _ = _ := h
        _ = C (s (n + 2)) *
            ((C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
              jacobiCoefficientPolynomial (n + 1) a b -
            C (jacobiCoefficientLagWeight n a b) * (1 - X) ^ 2 *
              jacobiCoefficientPolynomial n a b) := by
          simp only [map_mul]
          linear_combination
            ((C (jacobiCoefficientLagConstant n a b) + C (jacobiCoefficientLagX n a b) * X) *
              jacobiCoefficientPolynomial (n + 1) a b) * hs₁ -
            (C (jacobiCoefficientLagWeight n a b) * (1 - X) ^ 2 *
              jacobiCoefficientPolynomial n a b) * hs₀
        _ = _ := by
          rw [← jacobiCoefficientPolynomial_three_term n ha hb]
          ring

end RealRooted
