module

public import RealRooted.AffineFamily
public import RealRooted.EulerOperator
import RealRooted.WagnerRightSum
import RealRooted.Derivative.Interlacing
import RealRooted.Derivative.Algebra
import RealRooted.WagnerX.AffineFactors
import RealRooted.WagnerX.NonnegativeRoots
import RealRooted.Linear

/-!
# Euler-operator family lemmas

Pointwise lifts of the proved `theta + 1`, polar-theta, and iterate APIs in
`RealRooted.EulerOperator`.
-/

public section

open Polynomial

namespace RealRooted

/-- Positive Euler-lag induction for a polynomial sequence.

If consecutive terms begin in proper position and
`P (n + 2) = (X * P (n + 1))' + c n * X * P n` with `c n > 0`, then
nonnegative coefficients and positive leading coefficients propagate proper
position through the whole sequence. -/
theorem strictInterl_positive_euler_lag_sequence
    {P : Nat → ℝ[X]} {c : Nat → ℝ}
    (hbase : StrictInterl (P 0) (P 1))
    (hnonneg : ∀ n, HasNonnegCoeffs (P n))
    (hpos : ∀ n, HasPosLeadingCoeff (P n))
    (hc : ∀ n, 0 < c n)
    (hrec : ∀ n,
      P (n + 2) = (X * P (n + 1)).derivative + C (c n) * (X * P n)) :
    ∀ n, StrictInterl (P n) (P (n + 1)) := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih =>
    have hne : P (n + 1) ≠ 0 := (hpos (n + 1)).ne_zero
    have hX := isRealRooted_X_mul hne ih.2.1.2
    have hXp : HasPosLeadingCoeff (X * P (n + 1)) := (hpos (n + 1)).X_mul
    have hd : (X * P (n + 1)).natDegree = 1 + (P (n + 1)).natDegree := by
      rw [natDegree_mul X_ne_zero hne, natDegree_X]
    have hsum : StrictInterl (P (n + 2)) (X * P (n + 1)) := by
      rw [hrec n]
      exact StrictInterl.add_of_right_of_posLeadingCoeff
        (interlaces_derivative_of_pos_natDegree hX.1 hX.2 hXp (by lia)).toStrictInterl
        ((ih.mul_common_factor isRealRooted_X.1 isRealRooted_X.2).C_mul_left (hc n).ne')
        (hXp.derivative (by lia)) (hasPosLeadingCoeff_C_mul (hc n) (hpos n).X_mul)
    exact strictInterl_of_strictInterl_X_mul_of_nonneg hsum (hnonneg (n + 1)) (hnonneg (n + 2))

namespace Tactic

/-- The Euler operator preserves coefficientwise nonnegativity pointwise. -/
theorem theta_sequence_nonneg
    {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, HasNonnegCoeffs (P i)) :
    ∀ i : Nat, HasNonnegCoeffs (theta (P i)) := fun i =>
  RealRooted.HasNonnegCoeffs.theta (hP i)

/-- The operator `theta + 1` preserves coefficientwise nonnegativity
pointwise. -/
theorem thetaPlusOne_sequence_nonneg
    {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, HasNonnegCoeffs (P i)) :
    ∀ i : Nat, HasNonnegCoeffs (thetaPlusOne (P i)) := fun i =>
  RealRooted.HasNonnegCoeffs.thetaPlusOne (hP i)

/-- The Euler operator preserves the PF cone pointwise. -/
theorem theta_sequence_pf
    {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, IsPFPolynomial (P i)) :
    ∀ i : Nat, IsPFPolynomial (theta (P i)) := fun i =>
  RealRooted.theta_preserves_pf (hP i)

/-- The polar-theta operator preserves coefficientwise nonnegativity pointwise
under the corresponding degree bounds. -/
theorem polarTheta_sequence_nonneg
    {N : Nat → Nat} {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, HasNonnegCoeffs (P i))
    (hdeg : ∀ i : Nat, (P i).natDegree ≤ N i) :
    ∀ i : Nat, HasNonnegCoeffs (polarTheta (N i) (P i)) := fun i =>
  RealRooted.HasNonnegCoeffs.polarTheta (hP i) (hdeg i)

/-- The operator `theta + 1` preserves the PF cone pointwise. -/
theorem thetaPlusOne_sequence_pf
    {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, IsPFPolynomial (P i)) :
    ∀ i : Nat, IsPFPolynomial (thetaPlusOne (P i)) := fun i =>
  RealRooted.thetaPlusOne_preserves_pf (hP i)

/-- The polar-theta operator preserves the PF cone pointwise under the
corresponding degree bounds. -/
theorem polarTheta_sequence_pf
    {N : Nat → Nat} {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, IsPFPolynomial (P i))
    (hdeg : ∀ i : Nat, (P i).natDegree ≤ N i) :
    ∀ i : Nat, IsPFPolynomial (polarTheta (N i) (P i)) := fun i =>
  RealRooted.polarTheta_preserves_pf (hP i) (hdeg i)

/-- Pointwise iterates of `theta + 1` preserve the PF cone. -/
theorem iterateThetaPlusOne_sequence_pf
    {l : Nat → Nat} {P : Nat → ℝ[X]}
    (hP : ∀ i : Nat, IsPFPolynomial (P i)) :
    ∀ i : Nat, IsPFPolynomial (iterateThetaPlusOne (l i) (P i)) := fun i =>
  RealRooted.iterateThetaPlusOne_preserves_pf (l i) (hP i)

/-- The operator `theta + 1` preserves interlacing pointwise. -/
theorem thetaPlusOne_sequence_interl
    {P Q : Nat → ℝ[X]} (hPQ : ∀ i : Nat, Interl (P i) (Q i)) :
    ∀ i : Nat, Interl (thetaPlusOne (P i)) (thetaPlusOne (Q i)) := fun i =>
  (hPQ i).thetaPlusOne

/-- Pointwise iterates of `theta + 1` preserve interlacing. -/
theorem iterateThetaPlusOne_sequence_interl
    {l : Nat → Nat} {P Q : Nat → ℝ[X]} (hPQ : ∀ i : Nat, Interl (P i) (Q i)) :
    ∀ i : Nat,
      Interl (iterateThetaPlusOne (l i) (P i)) (iterateThetaPlusOne (l i) (Q i)) :=
    fun i =>
  (hPQ i).iterateThetaPlusOne (l i)

end Tactic
end RealRooted

