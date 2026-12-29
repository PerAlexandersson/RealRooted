module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import RealRooted.Recurrence.PFTripleMatrix

/-!
# Ordered Pólya-frequency triples with a varying scale

For `P (n + 3) = (a n + b n Y) P (n + 2) + e n Y P (n + 1) + d n Y² P n` with `Y = X - r`, the rows
`P (n + 1)`, `P (n + 1) + κ n Y P n` and `P (n + 2)` form an ordered Pólya-frequency triple in
`Y` whenever `a n κ (n + 1) κ n + d n ≤ e n κ n`.  Each step is the matrix step
`PreservesScaledPFTriple.of_nonneg` at the scale `κ (n + 1)`.  Compared with
`isOrderedPFTriple_of_recurrence_scaled`, the scale may depend on the row, the recurrence is
centred at an arbitrary point `r`, and the first three rows are general up to the displayed
identities (`splits_of_recurrence_varying_scale`).

Ported from real-rooted-oeis-proofs (`ProofsOeis/Tactic/RowOrderedTriple.lean`).
-/

public section

open Polynomial

namespace RealRooted

/-- Three-term lag recurrences whose older coefficients vanish to orders one and two at `r`
have real-rooted rows.  The scale `κ` may depend on the row.  The first rows are arbitrary up to
the displayed identities, which determine `a₀, b₀, a₁, b₁, e₁`. -/
theorem splits_of_recurrence_varying_scale {P : ℕ → ℝ[X]} {r p a₀ b₀ a₁ b₁ e₁ : ℝ}
    {a b e d κ : ℕ → ℝ}
    (hrec : ∀ n, P (n + 3) = (C (a n) + C (b n) * (X - C r)) * P (n + 2) +
      C (e n) * (X - C r) * P (n + 1) + C (d n) * (X - C r) ^ 2 * P n)
    (h0 : P 0 = C p) (h1 : P 1 = (C a₀ + C b₀ * (X - C r)) * C p)
    (h2 : P 2 = (C a₁ + C b₁ * (X - C r)) * P 1 + C e₁ * (X - C r) * C p)
    (hp : 0 ≤ p) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (he₁ : a₁ * κ 0 ≤ e₁) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 ≤ d n)
    (hκ : ∀ n, 0 < κ n) (hq : ∀ n, a n * κ (n + 1) * κ n + d n ≤ e n * κ n) (n : ℕ) :
    (P n).Splits := by
  let Q : ℕ → ℝ[X] := fun n => (P n).comp (X + C r)
  have hrec' (n) : Q (n + 3) = (C (a n) + C (b n) * X) * Q (n + 2) +
      C (e n) * X * Q (n + 1) + C (d n) * X ^ 2 * Q n := by
    simp only [Q, hrec, add_comp, mul_comp, C_comp, sub_comp, X_comp, pow_comp,
      add_sub_cancel_right]
  have h0' : Q 0 = C p := by simp only [Q, h0, C_comp]
  have h1' : Q 1 = (C a₀ + C b₀ * X) * C p := by
    simp only [Q, h1, add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
  have h2' : Q 2 = (C a₁ + C b₁ * X) * Q 1 + C e₁ * X * Q 0 := by
    simp only [Q, h0, h2, add_comp, mul_comp, C_comp, sub_comp, X_comp, add_sub_cancel_right]
  have start : IsOrderedPFTriple (0 : ℝ[X]) 0 (Q 0) := by
    rw [h0']
    exact ⟨IsPFPolynomial.zero, IsPFPolynomial.zero, IsPFPolynomial.of_C_nonneg hp,
      interl_zero_left _, interl_zero_left _, interl_zero_left _⟩
  have first : IsOrderedPFTriple (Q 0) (Q 0) (Q 1) := by
    have h := PreservesScaledPFTriple.of_nonneg (l := 1) (c := a₀) (d := 0) one_pos ha₀ hb₀
      le_rfl (by simp) _ _ _ start
    convert h using 1
    · simp
    · rw [h1', h0']
      simp
  have second : IsOrderedPFTriple (Q 1) (Q 1 + C (κ 0) * (X * Q 0)) (Q 2) := by
    have h := PreservesScaledPFTriple.of_nonneg (l := κ 0) (c := e₁) (d := 0) (hκ 0) ha₁ hb₁
      le_rfl he₁ _ _ _ first
    convert h using 1
    rw [h2']
    simp only [C_0]
    ring
  have all (n) :
      IsOrderedPFTriple (Q (n + 1)) (Q (n + 1) + C (κ n) * (X * Q n)) (Q (n + 2)) := by
    induction n with
    | zero => exact second
    | succ n ih =>
      have hk := hκ n
      have h := PreservesScaledPFTriple.of_nonneg (l := κ (n + 1)) (c := e n - d n / κ n)
        (d := d n / κ n) (hκ (n + 1)) (ha n) (hb n) (div_nonneg (hd n) hk.le)
        (by
          rw [le_sub_iff_add_le, ← sub_nonneg]
          have := hq n
          have : 0 ≤ (e n * κ n - (a n * κ (n + 1) * κ n + d n)) / κ n :=
            div_nonneg (by linarith) hk.le
          convert this using 1
          field_simp) _ _ _ ih
      convert h using 1
      rw [show n + 1 + 2 = n + 3 from rfl, hrec', C_sub]
      have hc : (C (d n / κ n) * C (κ n) : ℝ[X]) = C (d n) := by
        rw [← C_mul, div_mul_cancel₀ _ hk.ne']
      linear_combination (-(X ^ 2 * Q n)) * hc
  have hQ : (Q n).Splits := by
    rcases n with _ | n
    · exact first.1.splits
    · exact (all n).1.splits
  have : P n = (Q n).comp (X - C r) := by
    simp only [Q, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [this]
  exact hQ.comp_X_sub_C r

end RealRooted
