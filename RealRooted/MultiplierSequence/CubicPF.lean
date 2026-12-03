module

public import RealRooted.MultiplierSequence.CubicCoefficients
public import RealRooted.Recurrence.CubicTransition
public import RealRooted.PFPolynomial
import RealRooted.Basic.ProperPosition
import RealRooted.Recurrence.PFTripleMatrix
import Mathlib.Tactic

/-!
# Pólya-frequency coefficients of a cubic power

The scaled PF triple theorem proves the coefficient rows of
`(1 + xt + t(1 + wxt)²)^N` are PF through degree `N`. The extra coordinate
also supplies the odd-parity Jensen polynomial. Source: the unpublished
A273717 short-proof report, with the referee's parameters `(w,a,a,wa,b)`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace RealRooted

/-- The coefficient sequence of a cubic power, preceded by zero. -/
def cubicShift (N : ℕ) (w : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | s + 1 => cubicPowerCoeff N w s

/-- The shifted cubic coefficient recurrence. -/
theorem cubicShift_recurrence (N s : ℕ) (w : ℝ) :
    cubicShift N w (s + 2) =
      C (((N : ℝ) - s) / (s + 1)) * (1 + X) * cubicShift N w (s + 1) +
        C (2 * w * (2 * N - s + 1) / (s + 1)) * X * cubicShift N w s +
          C (w ^ 2 * (3 * N - s + 2) / (s + 1)) * X ^ 2 * cubicShift N w (s - 1) := by
  match s with
  | 0 => simp [cubicShift, cubicPowerCoeff_one, cubicPowerCoeff_zero]
  | 1 =>
      have h := cubicPowerCoeff_two N w
      ext k
      have hc := congrArg (fun p : ℝ[X] => p.coeff k) h
      simp only [cubicShift, cubicPowerCoeff_zero,
        mul_assoc, coeff_add, coeff_C_mul] at hc ⊢
      norm_num at hc ⊢
      linear_combination (1 / 2 : ℝ) * hc
  | s + 2 =>
      ext k
      have h := congrArg (fun p : ℝ[X] => p.coeff k)
        (cubicPowerCoeff_recurrence N w s)
      rw [show s + 2 - 1 = s + 1 by lia]
      simp only [cubicShift, Nat.cast_add, Nat.cast_ofNat,
        mul_assoc, coeff_add, coeff_C_mul] at h ⊢
      have hs : (s : ℝ) + 2 + 1 ≠ 0 := by positivity
      field_simp
      linear_combination h

/-- For positive `w`, the cubic power has an ordered PF coefficient triple
at every step through `N`. Zero coordinates and `N = 0` are included. -/
theorem cubicShift_isOrderedPFTriple (N : ℕ) {w : ℝ} (hw : 0 < w)
    (s : ℕ) (hs : s ≤ N + 1) :
    IsOrderedPFTriple (cubicShift N w s)
      (cubicShift N w s + C w * (X * cubicShift N w (s - 1)))
      (cubicShift N w (s + 1)) := by
  induction s with
  | zero =>
      simp only [cubicShift, Nat.zero_sub, cubicPowerCoeff_zero, mul_zero, add_zero]
      exact ⟨IsPFPolynomial.zero, IsPFPolynomial.zero, IsPFPolynomial.one,
        interl_zero_left 0, interl_zero_left 1, interl_zero_left 1⟩
  | succ s ih =>
      have hsN : s ≤ N := by lia
      have hsn : (s : ℝ) ≤ N := by exact_mod_cast hsN
      let a : ℝ := ((N : ℝ) - s) / (s + 1)
      let b : ℝ := w * (3 * N - s + 2) / (s + 1)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hsn) (by positivity)
      have hb : 0 ≤ b := div_nonneg (mul_nonneg hw.le (by linarith)) (by positivity)
      have hstep := PreservesScaledPFTriple.of_nonneg hw ha ha hb
        (le_refl (a * w)) _ _ _ (ih (by lia))
      have heq : C (a * w) * (X * cubicShift N w s) +
          C b * (X * (cubicShift N w s + C w * (X * cubicShift N w (s - 1)))) +
          (C a + C a * X) * cubicShift N w (s + 1) = cubicShift N w (s + 2) := by
        rw [cubicShift_recurrence]
        have h₁ : a * w + b = 2 * w * (2 * N - s + 1) / (s + 1) := by
          dsimp [a, b]
          ring
        have h₂ : b * w = w ^ 2 * (3 * N - s + 2) / (s + 1) := by
          dsimp [b]
          ring
        rw [← h₁, ← h₂]
        simp only [map_add, map_mul]
        ring
      rw [heq] at hstep
      simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using hstep

/-- The coefficients of a nonnegative cubic power are PF through the `N`th row. -/
theorem cubicPowerCoeff_isPFPolynomial (N : ℕ) {w : ℝ} (hw : 0 < w)
    (s : ℕ) (hs : s ≤ N) : IsPFPolynomial (cubicPowerCoeff N w s) := by
  exact (cubicShift_isOrderedPFTriple N hw (s + 1) (by lia)).1

/-- The odd-parity sum of two consecutive cubic-power coefficients is PF. -/
theorem cubicPowerCoeff_add_isPFPolynomial (N : ℕ) {w : ℝ} (hw : 0 < w)
    (s : ℕ) (hs : s ≤ N) :
    IsPFPolynomial (cubicShift N w (s + 1) + C w * (X * cubicShift N w s)) := by
  simpa only [Nat.add_sub_cancel] using
    (cubicShift_isOrderedPFTriple N hw (s + 1) (by lia)).2.1

end RealRooted
