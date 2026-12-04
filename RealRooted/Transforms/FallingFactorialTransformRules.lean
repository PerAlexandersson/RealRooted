module

public import RealRooted.Transforms.FallingFactorialTransform
import RealRooted.Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Operator identities for weighted falling-factorial transforms

These are the three change-of-basis rules in the unpublished manuscript
*A123382: a short proof*. Multiplication by `s X` becomes `F ↦ X F(X-1)`;
the Euler derivative becomes `F ↦ X F-X F(X-1)`; and multiplication by
`1-s X`, with the order increased, becomes ordinary multiplication.
-/

public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The transform of a constant is its rising-factorial rescaling. -/
theorem fallingFactorialTransform_C (α s : ℝ) (n : ℕ) (a : ℝ) :
    fallingFactorialTransform α s n (C a) = C ((ascPochhammer ℝ n).eval α * a) := by
  change fallingFactorialTransform α s n (monomial 0 a) = _
  rw [fallingFactorialTransform_monomial]
  simp [fallingFactorialPolynomial]

private theorem falling_shift (k : ℕ) :
    X * (fallingFactorialPolynomial k).comp (X - 1) =
      fallingFactorialPolynomial (k + 1) := by
  induction k with
  | zero => simp [fallingFactorialPolynomial]
  | succ k ih =>
      rw [fallingFactorialPolynomial_succ_mul, mul_comp, sub_comp, X_comp, C_comp]
      calc
        X * ((X - 1 - C (k : ℝ)) *
            (fallingFactorialPolynomial k).comp (X - 1)) =
            (X - C ((k + 1 : ℕ) : ℝ)) *
              (X * (fallingFactorialPolynomial k).comp (X - 1)) := by
                simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
                ring
        _ = fallingFactorialPolynomial (k + 1 + 1) := by
          rw [ih, ← fallingFactorialPolynomial_succ_mul]

private theorem falling_euler (k : ℕ) :
    C (k : ℝ) * fallingFactorialPolynomial k =
      X * fallingFactorialPolynomial k -
        X * (fallingFactorialPolynomial k).comp (X - 1) := by
  rw [falling_shift, fallingFactorialPolynomial_succ_mul]
  ring

/-- The Euler derivative on coefficients becomes `F ↦ X F-X F(X-1)`. -/
theorem fallingFactorialTransform_X_mul_derivative (α s : ℝ) (n : ℕ) (p : ℝ[X]) :
    fallingFactorialTransform α s n (X * p.derivative) =
      X * fallingFactorialTransform α s n p -
        X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [derivative_add, mul_add, fallingFactorialTransform_add, add_comp, hp, hq]
      ring
  | monomial k a =>
      cases k with
      | zero =>
          change fallingFactorialTransform α s n (X * (C a).derivative) =
            X * fallingFactorialTransform α s n (C a) -
              X * (fallingFactorialTransform α s n (C a)).comp (X - 1)
          rw [derivative_C, mul_zero, fallingFactorialTransform_C]
          simp [fallingFactorialTransform]
      | succ k =>
          rw [derivative_monomial, X_mul_monomial]
          simp only [Nat.add_sub_cancel, fallingFactorialTransform_monomial,
            mul_comp, C_comp, map_mul]
          have hf := congrArg
            (fun q : ℝ[X] =>
              C ((ascPochhammer ℝ (n - (k + 1))).eval α * (s⁻¹) ^ (k + 1) * a) * q)
            (falling_euler (k + 1))
          simp only [map_mul] at hf
          linear_combination hf

/-- Multiplication by `s X` raises the order and becomes the backward shift operator. -/
theorem fallingFactorialTransform_smul_X {s : ℝ} (hs : s ≠ 0) (α : ℝ)
    (n : ℕ) (p : ℝ[X]) :
    fallingFactorialTransform α s (n + 1) (C s * (X * p)) =
      X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [mul_add, fallingFactorialTransform_add, add_comp, hp, hq]
  | monomial k a =>
      rw [X_mul_monomial, C_mul_monomial]
      simp only [fallingFactorialTransform_monomial, Nat.add_sub_add_right,
        mul_comp, C_comp, mul_left_comm X, falling_shift, pow_succ]
      congr 1
      congr 1
      field_simp

/-- Increasing the order inserts the factor `α+n-k` in coefficient degree `k`. -/
theorem fallingFactorialTransform_succ (α s : ℝ) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    fallingFactorialTransform α s (n + 1) p =
      (C (α + n) - X) * fallingFactorialTransform α s n p +
        X * (fallingFactorialTransform α s n p).comp (X - 1) := by
  have hw : diagonalOperator
      (fun k => (ascPochhammer ℝ (n + 1 - k)).eval α * (s⁻¹) ^ k) p =
      C (α + n) * diagonalOperator
        (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k) p -
      diagonalOperator (fun k => (ascPochhammer ℝ (n - k)).eval α * (s⁻¹) ^ k)
        (X * p.derivative) := by
    ext k
    simp only [coeff_diagonalOperator, coeff_sub, coeff_C_mul, coeff_X_mul_derivative]
    by_cases hk : k ≤ n
    · rw [show n + 1 - k = (n - k) + 1 by lia, ascPochhammer_succ_eval,
        Nat.cast_sub hk]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (Nat.lt_of_not_ge hk))]
      ring
  have h := congrArg (basisTransform fallingFactorialPolynomial) hw
  rw [show ∀ q r : ℝ[X], basisTransform fallingFactorialPolynomial (q - r) =
      basisTransform fallingFactorialPolynomial q - basisTransform fallingFactorialPolynomial r
      from fun q r => (basisTransformₗ fallingFactorialPolynomial).map_sub q r,
    ← smul_eq_C_mul, basisTransform_smul] at h
  change fallingFactorialTransform α s (n + 1) p =
    C (α + n) * fallingFactorialTransform α s n p -
      fallingFactorialTransform α s n (X * p.derivative) at h
  rw [fallingFactorialTransform_X_mul_derivative] at h
  rw [h]
  ring

/-- Multiplication by `1-s X` raises the order and becomes ordinary multiplication. -/
theorem fallingFactorialTransform_one_sub_smul_X {s : ℝ} (hs : s ≠ 0) (α : ℝ)
    {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    fallingFactorialTransform α s (n + 1) ((1 - C s * X) * p) =
      (C (α + n) - X) * fallingFactorialTransform α s n p := by
  have hsub : (1 - C s * X) * p = p + C (-1) * (C s * (X * p)) := by
    simp only [map_neg, map_one]
    ring
  rw [hsub, fallingFactorialTransform_add, fallingFactorialTransform_C_mul,
    fallingFactorialTransform_smul_X hs, fallingFactorialTransform_succ α s hp]
  simp only [map_neg, map_one]
  ring

end RealRooted
