module

public import RealRooted.BinomialConvolution
public import RealRooted.DerivativeProduct.ProductPower
import RealRooted.DerivativeProduct.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Parameter addition for canonical derivative rows

The binomial Leibniz rule proves parameter addition for the recurrence
`P (n + 1) = X * P n + w / θ * (P n)'`. The polynomial `w` is arbitrary;
quadratic and sign restrictions are unnecessary for this algebraic identity.
The canonical rows are the existing derivative-product powers of `X`.
Source: unpublished manuscript, RealRooted #2360, parameter-addition argument.
-/

public section

open Polynomial Finset

namespace RealRooted

/-- Pascal's identity splits the successor convolution into its two shifts. -/
theorem binomialConvolution_succ (P Q : ℕ → ℝ[X]) (a b : ℝ) (n : ℕ) :
    binomialConvolution P Q a b (n + 1) =
      ∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) *
        (C a * P (k + 1) * Q (n - k) + C b * P k * Q (n - k + 1)) := by
  calc
    _ = ∑ k ∈ range (n + 2), ((n + 1).choose k : ℝ[X]) *
        (C (a ^ k * b ^ (n + 1 - k)) * P k * Q (n + 1 - k)) := by
      simp only [binomialConvolution, map_mul, map_natCast, mul_assoc]
    _ = (∑ k ∈ range (n + 1), (n.choose k : ℝ[X]) *
        (C (a ^ k * b ^ (n + 1 - k)) * P k * Q (n + 1 - k))) +
        ∑ k ∈ range (n + 1), (n.choose k : ℝ[X]) *
          (C (a ^ (k + 1) * b ^ (n - k)) * P (k + 1) * Q (n - k)) :=
      Finset.sum_choose_succ_mul (fun i j => C (a ^ i * b ^ j) * P i * Q j) n
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k hk
      have hk : k ≤ n := mem_range_succ_iff.mp hk
      rw [show n + 1 - k = n - k + 1 by lia]
      simp only [pow_succ, map_mul, map_natCast]
      ring

/-- Matching the two differential coefficients makes weighted convolution
satisfy the same first-order recurrence, with the added linear coefficient. -/
theorem binomialConvolution_succ_derivative {P Q : ℕ → ℝ[X]} (w : ℝ[X])
    (r s a b c : ℝ)
    (hP : ∀ n, P (n + 1) = X * P n + C r * w * (P n).derivative)
    (hQ : ∀ n, Q (n + 1) = X * Q n + C s * w * (Q n).derivative)
    (ha : a * r = c) (hb : b * s = c) (n : ℕ) :
    binomialConvolution P Q a b (n + 1) =
      C (a + b) * X * binomialConvolution P Q a b n +
        C c * w * (binomialConvolution P Q a b n).derivative := by
  rw [binomialConvolution_succ]
  simp only [binomialConvolution, derivative_sum, mul_sum]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [hP, hQ]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_add]
  have har : C a * C r = (C c : ℝ[X]) := by rw [← C_mul, ha]
  have hbs : C b * C s = (C c : ℝ[X]) := by rw [← C_mul, hb]
  linear_combination
    (C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) * w * (P k).derivative * Q (n - k)) * har +
    (C ((n.choose k : ℝ) * a ^ k * b ^ (n - k)) * w * P k * (Q (n - k)).derivative) * hbs

/-- Parameter addition for canonical derivative recurrences, for arbitrary
polynomial `w`. The normalization weights are `θ / (θ + η)` and `η / (θ + η)`. -/
theorem binomialConvolution_parameter_addition (w : ℝ[X]) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (P Q R : ℕ → ℝ[X])
    (hP0 : P 0 = 1) (hQ0 : Q 0 = 1) (hR0 : R 0 = 1)
    (hP : ∀ n, P (n + 1) = X * P n + C θ⁻¹ * w * (P n).derivative)
    (hQ : ∀ n, Q (n + 1) = X * Q n + C η⁻¹ * w * (Q n).derivative)
    (hR : ∀ n, R (n + 1) = X * R n + C (θ + η)⁻¹ * w * (R n).derivative)
    (n : ℕ) :
    binomialConvolution P Q (θ / (θ + η)) (η / (θ + η)) n = R n := by
  have ht : θ + η ≠ 0 := (add_pos hθ hη).ne'
  have ha : θ / (θ + η) * θ⁻¹ = (θ + η)⁻¹ := by field_simp
  have hb : η / (θ + η) * η⁻¹ = (θ + η)⁻¹ := by field_simp
  have hab : θ / (θ + η) + η / (θ + η) = 1 := by rw [← add_div, div_self ht]
  induction n with
  | zero => simp [hP0, hQ0, hR0]
  | succ n ih =>
      rw [binomialConvolution_succ_derivative w θ⁻¹ η⁻¹ _ _ _ hP hQ ha hb,
        hab, C_1, one_mul, ih, hR]

/-- Parameter addition uses the existing derivative-product powers of `X`;
only coefficients zero and one of the derivative products affect these rows. -/
theorem binomialConvolution_derivProductPow (w : ℝ[X]) {θ η : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (c d e : ℕ → ℝ)
    (hc0 : c 0 = 1) (hd0 : d 0 = 1) (he0 : e 0 = 1)
    (hc1 : c 1 = θ⁻¹) (hd1 : d 1 = η⁻¹) (he1 : e 1 = (θ + η)⁻¹) (n : ℕ) :
    binomialConvolution (derivProductPow w c X) (derivProductPow w d X)
      (θ / (θ + η)) (η / (θ + η)) n = derivProductPow w e X n := by
  apply binomialConvolution_parameter_addition w hθ hη
    _ _ _ derivProductPow_zero derivProductPow_zero derivProductPow_zero
  · intro k
    rw [derivProductPow_succ, derivProduct_X_left hc0, hc1]
  · intro k
    rw [derivProductPow_succ, derivProduct_X_left hd0, hd1]
  · intro k
    rw [derivProductPow_succ, derivProduct_X_left he0, he1]

end RealRooted
