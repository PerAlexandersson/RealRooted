module

public import RealRooted.DegreeDropReversal
public import RealRooted.EulerOperator
import RealRooted.Mathlib.Algebra.Polynomial.Reverse
import RealRooted.Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Polar theta and split polynomials

The polar theta operator preserves ordinary real splitness within a finite
degree box.  This is weaker in hypotheses than PF preservation and is useful
for transformed polynomial families.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted

/-- The polar-theta operator is conjugate to the Euler operator by a
degree-padded reciprocal shift. -/
theorem polarTheta_eq_reciprocalShift_theta_reciprocalShift
    (N : ℕ) (p : ℝ[X]) (hdeg : p.natDegree ≤ N) :
    polarTheta N p = reciprocalShift N (theta (reciprocalShift N p)) := by
  ext k
  rw [coeff_polarTheta, coeff_reciprocalShift, coeff_theta,
    coeff_reciprocalShift, Polynomial.revAt_invol]
  by_cases hk : k ≤ N
  · simp_all
  · have hNk : N < k := lt_of_not_ge hk
    rw [Polynomial.revAt_eq_self_of_lt hNk]
    have hpk : p.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hNk)
    simp_all

/-- The reciprocal shift preserves ordinary splitness in a finite degree box. -/
theorem reciprocalShift_splits {D : ℕ} {p : ℝ[X]}
    (hp : p.Splits) (hdeg : p.natDegree ≤ D) :
    (reciprocalShift D p).Splits := by
  rw [reciprocalShift_eq_X_pow_mul_reverse hdeg]
  exact Polynomial.Splits.X_pow_mul_reverse hp _

/-- The polar theta operator preserves ordinary splitness in a finite degree
box. -/
theorem polarTheta_splits_of_splits {N : ℕ} {p : ℝ[X]}
    (hp : p.Splits) (hdeg : p.natDegree ≤ N) :
    (polarTheta N p).Splits := by
  rw [polarTheta_eq_reciprocalShift_derivative_reciprocalShift N p hdeg]
  refine reciprocalShift_splits (reciprocalShift_splits hp hdeg).derivative
    ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right ?_ 1))
  unfold reciprocalShift
  exact natDegree_reflect_le.trans (max_le le_rfl hdeg)

end RealRooted
