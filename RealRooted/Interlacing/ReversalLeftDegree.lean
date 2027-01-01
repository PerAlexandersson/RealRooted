module

public import RealRooted.Interlacing.Reversal

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- Reflection identification for a second-order derivative recurrence when
the readily available degree bound is on the left-hand (model) rows. -/
theorem eq_reflect_of_secondOrderDerivativeRecurrence_of_left_degree
    {P R A₂ A₁ A₀ B₂ B₁ B₀ : ℕ → ℝ[X]} {D₀ : ℕ}
    (hP : ∀ n, P (n + 1) =
      A₂ n * derivative (derivative (P n)) + A₁ n * derivative (P n) + A₀ n * P n)
    (hR : ∀ n, R (n + 1) =
      B₂ n * derivative (derivative (R n)) + B₁ n * derivative (R n) + B₀ n * R n)
    (hA₂ : ∀ n, (A₂ n).natDegree ≤ 3) (hA₁ : ∀ n, (A₁ n).natDegree ≤ 2)
    (hA₀ : ∀ n, (A₀ n).natDegree ≤ 1)
    (hB₂ : ∀ n, B₂ n = X ^ 2 * reflect 3 (A₂ n))
    (hB₁ : ∀ n, B₁ n =
      -(X * (C (2 * ((D₀ + n : ℕ) : ℝ) - 2) * reflect 3 (A₂ n) +
        reflect 2 (A₁ n))))
    (hB₀ : ∀ n, B₀ n =
      C (((D₀ + n : ℕ) : ℝ) * (((D₀ + n : ℕ) : ℝ) - 1)) * reflect 3 (A₂ n) +
        C ((D₀ + n : ℕ) : ℝ) * reflect 2 (A₁ n) + reflect 1 (A₀ n))
    (hPdeg : ∀ n, (P n).natDegree ≤ D₀ + n)
    (h0 : P 0 = reflect D₀ (R 0)) :
    ∀ n, P n = reflect (D₀ + n) (R n) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have hr : (R n).natDegree ≤ D₀ + n := by
      rw [show R n = reflect (D₀ + n) (P n) by rw [ih, reflect_reflect]]
      exact natDegree_reflect_le.trans (max_le le_rfl (hPdeg n))
    rw [hP, ih, reflect_secondOrderDerivative_step (hA₂ n) (hA₁ n) (hA₀ n) hr, hR, hB₂, hB₁,
      hB₀]
    rfl

end RealRooted
