module

public import RealRooted.EulerOperator
import RealRooted.Mathlib.Algebra.Polynomial.Derivative

/-!
# Two-parameter quadratic Lah polynomials

We define the rows in RealRooted #2684 without division, identify their forced
factor and positive linear coefficient, and prove the exact normalized recurrence.
The source is the unpublished proof in RealRooted #2065, comments 7303709226
and 7304914414 (December 1, 2026). These algebraic identities hold before any
root-location or asymptotic assertion is made.
-/

@[expose] public section

open Polynomial Finset

noncomputable section

namespace RealRooted.QuadraticLah

/-- The two-parameter Lah rows for the operator `X + c n² + d θ²`. -/
def polynomial (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * polynomial c d n + C (c * (n : ℝ) ^ 2) * polynomial c d n +
      C d * theta (theta (polynomial c d n))

/-- The reduced row `P(n+1) / X`, defined by its polynomial recurrence. -/
def reducedPolynomial (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * reducedPolynomial c d n +
      C (c * ((n : ℝ) + 1) ^ 2) * reducedPolynomial c d n +
      C d * thetaPlusOne (thetaPlusOne (reducedPolynomial c d n))

/-- The positive linear coefficient of `P(n+1)`. -/
def normalizingCoeff (c d : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (c * ((j : ℝ) + 1) ^ 2 + d)

/-- The normalized row `Q_n = P_n / (X [X]P_n)` for positive `n`.
The value at zero is set to `1`. -/
def normalizedPolynomial (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C (normalizingCoeff c d n)⁻¹ * reducedPolynomial c d n

/-- The defining coefficient recurrence, including the zero coefficient. -/
theorem coeff_polynomial_succ (c d : ℝ) (n k : ℕ) :
    (polynomial c d (n + 1)).coeff k =
      (if k = 0 then 0 else (polynomial c d n).coeff (k - 1)) +
        (c * (n : ℝ) ^ 2 + d * (k : ℝ) ^ 2) * (polynomial c d n).coeff k := by
  rw [polynomial]
  cases k <;> simp only [coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
    coeff_theta, Nat.cast_zero, Nat.cast_add, Nat.cast_one, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] <;> ring

/-- Positive-index rows have the exact factor `X`. -/
theorem polynomial_succ (c d : ℝ) (n : ℕ) :
    polynomial c d (n + 1) = X * reducedPolynomial c d n := by
  induction n with
  | zero => simp [polynomial, reducedPolynomial, theta]
  | succ n ih =>
      ext k
      cases k with
      | zero => simp only [coeff_polynomial_succ, ih, coeff_X_mul_zero, ↓reduceIte,
          mul_zero, add_zero]
      | succ k =>
          simp only [coeff_polynomial_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, ih, reducedPolynomial,
            coeff_X_mul, coeff_add, coeff_C_mul, coeff_thetaPlusOne, Nat.cast_add,
            Nat.cast_one]
          cases k <;> simp [coeff_X_mul] <;> ring

private theorem monic_and_natDegree_polynomial (c d : ℝ) (n : ℕ) :
    (polynomial c d n).Monic ∧ (polynomial c d n).natDegree = n := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
      let p := polynomial c d n
      let r := C d * theta (theta p)
      have hr : r.natDegree ≤ p.natDegree :=
        (natDegree_C_mul_le _ _).trans
          ((natDegree_theta_le _).trans (natDegree_theta_le _))
      have h := natDegree_and_leadingCoeff_quadratic_derivative_add_linear_mul_add
        p r 0 0 (c * (n : ℝ) ^ 2) 1 hr (by
          simp only [zero_mul, zero_add, one_mul, p, ih.1.leadingCoeff, ne_eq,
            one_ne_zero, not_false_eq_true])
      have heq : polynomial c d (n + 1) =
          (C 0 * X + C 0 * X ^ 2) * p.derivative +
            (C (c * (n : ℝ) ^ 2) + C 1 * X) * p + r := by
        simp only [polynomial, p, r, C_0, zero_mul, zero_add, C_1, one_mul]
        ring
      rw [heq]
      refine ⟨?_, ?_⟩
      · change _ = 1
        simpa only [zero_mul, zero_add, one_mul, p, ih.1.leadingCoeff] using h.2
      · simpa only [p, ih.2] using h.1

/-- Every two-parameter Lah row is monic, with no positivity assumption. -/
theorem monic_polynomial (c d : ℝ) (n : ℕ) : (polynomial c d n).Monic :=
  (monic_and_natDegree_polynomial c d n).1

/-- The row has degree exactly its index. -/
theorem natDegree_polynomial (c d : ℝ) (n : ℕ) :
    (polynomial c d n).natDegree = n := (monic_and_natDegree_polynomial c d n).2

/-- Removing the forced factor lowers the degree by exactly one. -/
theorem natDegree_reducedPolynomial (c d : ℝ) (n : ℕ) :
    (reducedPolynomial c d n).natDegree = n := by
  have hr : reducedPolynomial c d n ≠ 0 := by
    intro hz
    have hp : polynomial c d (n + 1) = 0 := by rw [polynomial_succ, hz, mul_zero]
    exact (monic_polynomial c d (n + 1)).ne_zero hp
  have h := natDegree_polynomial c d (n + 1)
  rw [polynomial_succ, natDegree_mul X_ne_zero hr, natDegree_X] at h
  lia

/-- Monic division by `X` agrees with the recurrence-defined reduced row. -/
theorem polynomial_divByMonic_X (c d : ℝ) (n : ℕ) :
    polynomial c d (n + 1) /ₘ X = reducedPolynomial c d n := by
  rw [polynomial_succ, mul_divByMonic_cancel_left _ monic_X]

/-- The normalization factors satisfy the same scalar recurrence as the linear coefficient. -/
theorem normalizingCoeff_succ (c d : ℝ) (n : ℕ) :
    normalizingCoeff c d (n + 1) =
      normalizingCoeff c d n * (c * ((n : ℝ) + 1) ^ 2 + d) := by
  simp only [normalizingCoeff, prod_range_succ]

/-- The constant coefficient of the reduced row is the normalizing product. -/
theorem coeff_zero_reducedPolynomial (c d : ℝ) (n : ℕ) :
    (reducedPolynomial c d n).coeff 0 = normalizingCoeff c d n := by
  induction n with
  | zero => simp [reducedPolynomial, normalizingCoeff]
  | succ n ih =>
      simp only [reducedPolynomial, coeff_add, coeff_C_mul, coeff_X_mul_zero,
        coeff_thetaPlusOne, Nat.cast_zero, zero_add, one_mul, ih, normalizingCoeff_succ]
      ring

/-- The linear coefficient is the prescribed product, with no division ambiguity. -/
theorem coeff_one_polynomial (c d : ℝ) (n : ℕ) :
    (polynomial c d (n + 1)).coeff 1 = normalizingCoeff c d n := by
  rw [polynomial_succ, coeff_X_mul, coeff_zero_reducedPolynomial]

/-- All normalization factors are strictly positive for positive parameters. -/
theorem normalizingCoeff_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    0 < normalizingCoeff c d n := by
  exact prod_pos fun j _ => add_pos_of_nonneg_of_pos (by positivity) hd

/-- The normalized row has constant coefficient one. -/
theorem coeff_zero_normalizedPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (n : ℕ) : (normalizedPolynomial c d n).coeff 0 = 1 := by
  cases n with
  | zero => simp [normalizedPolynomial]
  | succ n =>
      simp only [normalizedPolynomial, coeff_C_mul, coeff_zero_reducedPolynomial]
      exact inv_mul_cancel₀ (normalizingCoeff_pos hc hd n).ne'

/-- The normalized row has degree `n - 1` for every positive row index. -/
theorem natDegree_normalizedPolynomial {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedPolynomial c d n).natDegree = n - 1 := by
  cases n with
  | zero => simp [normalizedPolynomial]
  | succ n =>
      rw [normalizedPolynomial,
        natDegree_C_mul (inv_ne_zero (normalizingCoeff_pos hc hd n).ne'),
        natDegree_reducedPolynomial]
      rfl

/-- Multiplication recovers the original polynomial from its normalized row. -/
theorem polynomial_eq_X_mul_normalizedPolynomial {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    polynomial c d (n + 1) =
      C ((polynomial c d (n + 1)).coeff 1) * X * normalizedPolynomial c d (n + 1) := by
  rw [coeff_one_polynomial, polynomial_succ, normalizedPolynomial]
  have ha := (normalizingCoeff_pos hc hd n).ne'
  calc
    X * reducedPolynomial c d n =
        (C (normalizingCoeff c d n) * C (normalizingCoeff c d n)⁻¹) *
          (X * reducedPolynomial c d n) := by
            rw [← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    _ = _ := by ring

/-- The normalized row is exactly the monic quotient scaled by the linear coefficient. -/
theorem normalizedPolynomial_eq_divByMonic {c d : ℝ} (n : ℕ) :
    normalizedPolynomial c d (n + 1) =
      C ((polynomial c d (n + 1)).coeff 1)⁻¹ * (polynomial c d (n + 1) /ₘ X) := by
  rw [polynomial_divByMonic_X, coeff_one_polynomial, normalizedPolynomial]

/-- The reduced recurrence in ordinary derivatives. -/
theorem reducedPolynomial_succ (c d : ℝ) (n : ℕ) :
    reducedPolynomial c d (n + 1) =
      C (c * ((n : ℝ) + 1) ^ 2 + d) * reducedPolynomial c d n +
        X * reducedPolynomial c d n +
        C d * (X ^ 2 * (reducedPolynomial c d n).derivative.derivative +
          3 * X * (reducedPolynomial c d n).derivative) := by
  simp only [reducedPolynomial, thetaPlusOne, theta, derivative_add, derivative_mul,
    derivative_X, one_mul, C_add]
  ring

/-- Normalization converts the recurrence to an identity without denominators. -/
theorem normalizedPolynomial_succ_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (n : ℕ) (hn : 1 ≤ n) :
    C (c * (n : ℝ) ^ 2 + d) * normalizedPolynomial c d (n + 1) =
      C (c * (n : ℝ) ^ 2 + d) * normalizedPolynomial c d n +
        X * normalizedPolynomial c d n +
        C d * (X ^ 2 * (normalizedPolynomial c d n).derivative.derivative +
          3 * X * (normalizedPolynomial c d n).derivative) := by
  cases n with
  | zero => lia
  | succ n =>
      have hb : c * ((n : ℝ) + 1) ^ 2 + d ≠ 0 := by positivity
      have hscale :
          C (c * ((n : ℝ) + 1) ^ 2 + d) *
            C (normalizingCoeff c d (n + 1))⁻¹ = C (normalizingCoeff c d n)⁻¹ := by
        rw [normalizingCoeff_succ, ← C_mul, mul_inv_rev]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      simp only [normalizedPolynomial, Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, hscale, reducedPolynomial_succ]
      simp only [derivative_mul, derivative_C, zero_mul, zero_add]
      ring

/-- At a root the normalized recurrence has exactly the curvature form used for interlacing. -/
theorem eval_normalizedPolynomial_succ_of_isRoot {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) (r : ℝ)
    (hr : (normalizedPolynomial c d n).IsRoot r)
    (hr' : (normalizedPolynomial c d n).derivative.eval r ≠ 0) :
    (normalizedPolynomial c d (n + 1)).eval r =
      d * r / (c * (n : ℝ) ^ 2 + d) * (normalizedPolynomial c d n).derivative.eval r *
        (3 + r * (normalizedPolynomial c d n).derivative.derivative.eval r /
          (normalizedPolynomial c d n).derivative.eval r) := by
  have h := congrArg (fun p : ℝ[X] => p.eval r)
    (normalizedPolynomial_succ_mul hc hd n hn)
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, hr.eq_zero, mul_zero,
    add_zero, zero_add, eval_ofNat] at h
  have hb : c * (n : ℝ) ^ 2 + d ≠ 0 := by positivity
  field_simp
  linear_combination h

end RealRooted.QuadraticLah
