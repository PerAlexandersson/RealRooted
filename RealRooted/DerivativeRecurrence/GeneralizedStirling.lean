module

public import RealRooted.DerivativeRecurrence.RealEulerLag
import RealRooted.OperatorMatrix.Directed

/-!
# Generalized Stirling rows

The step `p ↦ (X + a) p + X p'` is the Euler shift `a + X D` conjugated by `exp X`.  For `a ≥ 0` it
preserves the Pólya frequency cone, and so does every product of such steps.

The generalized Stirling numbers `S r s n k` of Blasiak, Penson and Solomon are the coefficients in
the normal ordering `(X ^ r D ^ s) ^ n = X ^ ((r - s) n) ∑ k, S r s n k * X ^ k D ^ k` for `r ≥ s`.
Applied to `exp X`, this gives for the row polynomials, divided by `X ^ s`, the recurrence in
`generalizedStirlingPolynomial` with `d = r - s`: row `n + 1` is the product of the steps with
`a = d (n + 1) + 1, ..., d (n + 1) + s` applied to row `n`.  Hence all these rows have only real
roots.  Row `n` here belongs to rank `n + 1` of the Stirling numbers.

## Reference

* P. Blasiak, K. A. Penson, A. I. Solomon, *The general boson normal ordering problem*,
  Phys. Lett. A 309 (2003), 198--205.
-/

@[expose] public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The Stirling step `p ↦ (X + a) p + X p'`. -/
def stirlingStep (a : ℝ) (p : ℝ[X]) : ℝ[X] :=
  eulerShift a p + X * p

/-- The Stirling step in terms of the derivative. -/
theorem stirlingStep_eq (a : ℝ) (p : ℝ[X]) :
    stirlingStep a p = (C a + X) * p + X * p.derivative := by
  simp only [stirlingStep, eulerShift]
  ring

/-- A product of two Stirling steps as a second-order differential operator. -/
theorem stirlingStep_stirlingStep (a b : ℝ) (p : ℝ[X]) :
    stirlingStep a (stirlingStep b p) =
      (C (a * b) + C (a + b + 1) * X + X ^ 2) * p +
        (C (a + b + 1) * X + 2 * X ^ 2) * p.derivative + X ^ 2 * p.derivative.derivative := by
  simp only [stirlingStep_eq, derivative_add, derivative_mul, derivative_C, derivative_X, C_mul,
    C_add, C_1]
  ring

/-- A PF polynomial precedes its Stirling step. -/
theorem IsPFPolynomial.interl_stirlingStep {p : ℝ[X]} (hp : IsPFPolynomial p) {a : ℝ}
    (ha : 0 ≤ a) : Interl p (stirlingStep a p) :=
  interl_add_right_of_common_left_of_nonneg (hp.interl_eulerShift ha)
    ((interl_iff_interl_X_mul hp hp).mp hp.interl_self)
    (hp.eulerShift_of_nonneg ha).hasNonnegCoeffs hp.X_mul.hasNonnegCoeffs

/-- The Stirling step with a nonnegative parameter preserves the PF cone. -/
theorem IsPFPolynomial.stirlingStep {p : ℝ[X]} (hp : IsPFPolynomial p) {a : ℝ} (ha : 0 ≤ a) :
    IsPFPolynomial (stirlingStep a p) := by
  refine .of_nonnegCoeffs_eq_zero_or_splits
    ((hp.eulerShift_of_nonneg ha).hasNonnegCoeffs.add hp.X_mul.hasNonnegCoeffs) ?_
  rcases hp.interl_stirlingStep ha with rfl | h | h
  · left
    simp [stirlingStep_eq]
  · exact .inl h
  · exact .inr h.2.1.2

/-- Every product of Stirling steps with nonnegative parameters preserves the PF cone. -/
theorem IsPFPolynomial.foldr_stirlingStep {p : ℝ[X]} (hp : IsPFPolynomial p) {l : List ℝ}
    (hl : ∀ a ∈ l, 0 ≤ a) : IsPFPolynomial (l.foldr RealRooted.stirlingStep p) := by
  induction l with
  | nil => exact hp
  | cons a l ih =>
      exact (ih fun b hb => hl b (List.mem_cons_of_mem a hb)).stirlingStep (hl a List.mem_cons_self)

/-- The generalized Stirling row polynomials with parameters `r = d + s` and `s`. -/
def generalizedStirlingPolynomial (d s : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
      ((List.range s).map fun j : ℕ => (d : ℝ) * (n + 1) + (j + 1)).foldr stirlingStep
        (generalizedStirlingPolynomial d s n)

/-- Every generalized Stirling row polynomial is a PF polynomial. -/
theorem generalizedStirlingPolynomial_isPFPolynomial (d s n : ℕ) :
    IsPFPolynomial (generalizedStirlingPolynomial d s n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
      refine ih.foldr_stirlingStep fun a ha => ?_
      obtain ⟨j, -, hj⟩ := List.mem_map.mp ha
      have hd : (0 : ℝ) ≤ d := d.cast_nonneg
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [← hj]
      positivity

/-- Every generalized Stirling row polynomial has only real roots. -/
theorem generalizedStirlingPolynomial_splits (d s n : ℕ) :
    (generalizedStirlingPolynomial d s n).Splits :=
  (generalizedStirlingPolynomial_isPFPolynomial d s n).splits

end RealRooted
