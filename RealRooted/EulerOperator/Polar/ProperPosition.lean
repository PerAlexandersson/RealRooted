module

import RealRooted.EulerOperator.Polar
import RealRooted.ReciprocalShift.ProperPosition
public import RealRooted.EulerOperator
import RealRooted.ObreschkoffConverse.Derivative
import RealRooted.WagnerX.NonnegativeRoots

/-!
# Interlacing for the polar-theta operator

The polar-theta operator is reciprocal-shift conjugate to differentiation.
This module combines that identity with the reciprocal-shift interlacing
swap and derivative preservation.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The polar-theta operator preserves weak interlacing on the bounded
degree PF cone. -/
theorem Interl.polarTheta {N : ℕ} {p q : ℝ[X]}
    (hp : IsPFPolynomial p) (hq : IsPFPolynomial q)
    (hpd : p.natDegree ≤ N) (hqd : q.natDegree ≤ N) (hpq : Interl p q) :
    Interl (polarTheta N p) (polarTheta N q) := by
  rcases hpq with hpzero | hqzero | hpq
  · exact Or.inl (by simp [hpzero, RealRooted.polarTheta, RealRooted.theta])
  · exact Or.inr (Or.inl (by simp [hqzero, RealRooted.polarTheta, RealRooted.theta]))
  · have hsd {r : ℝ[X]} (hr : r.natDegree ≤ N) : (reciprocalShift N r).natDegree ≤ N := by
      unfold reciprocalShift
      exact (Polynomial.natDegree_reflect_le).trans (max_le le_rfl hr)
    have hdd {r : ℝ[X]} (hr : r.natDegree ≤ N) :
        (reciprocalShift N r).derivative.natDegree ≤ N - 1 :=
      (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hsd hr) 1)
    rw [polarTheta_eq_reciprocalShift_derivative_reciprocalShift N p hpd,
      polarTheta_eq_reciprocalShift_derivative_reciprocalShift N q hqd]
    rcases Interl.derivative
        (reciprocalShift_reverses_strictInterl hp hq hpd hqd hpq).toInterl with hz | hz | hS
    · exact Or.inr (Or.inl (by rw [hz]; simp [reciprocalShift]))
    · exact Or.inl (by rw [hz]; simp [reciprocalShift])
    · exact (reciprocalShift_reverses_strictInterl
        (IsPFPolynomial.reciprocalShift hq hqd).derivative
        (IsPFPolynomial.reciprocalShift hp hpd).derivative (hdd hqd) (hdd hpd) hS).toInterl

/-- A degree-bounded PF polynomial is weakly preceded by its polar-theta image: reflect the
Euler comparison `Interl q (theta q)` through the reciprocal shift. -/
theorem IsPFPolynomial.interl_polarTheta_self {N : ℕ} {q : ℝ[X]} (hq : IsPFPolynomial q)
    (hqN : q.natDegree ≤ N) : Interl (polarTheta N q) q := by
  have hr := hq.reciprocalShift hqN
  have hrN : (RealRooted.reciprocalShift N q).natDegree ≤ N :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hqN)
  rw [polarTheta_eq_reciprocalShift_theta_reciprocalShift N q hqN]
  simpa only [RealRooted.reciprocalShift, Polynomial.reflect_reflect] using
    reciprocalShift_reverses_interl hr (theta_preserves_pf hr) hrN
      ((natDegree_theta_le _).trans hrN)
      (interl_mul_X_of_interl hr.derivative_interl_self hr.hasNonnegCoeffs.derivative
        hr.hasNonnegCoeffs)

end RealRooted
