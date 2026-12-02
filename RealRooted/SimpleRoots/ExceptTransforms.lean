module

public import RealRooted.SimpleRoots
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Simple roots away from the origin under elementary transformations

Nonzero scalar multiplication and variable reflection preserve simplicity
away from zero. These transformations reduce same-sign Schur kernels to PF
kernels without restricting the signs of the left input's coefficients.
-/

public section

open Polynomial

namespace RealRooted

/-- Nonzero scalar multiplication preserves simplicity away from an
exceptional point. -/
theorem HasSimpleRootsExcept.C_mul {p : ℝ[X]} {a c : ℝ}
    (hp : HasSimpleRootsExcept p a) (hc : c ≠ 0) :
    HasSimpleRootsExcept (C c * p) a := by
  intro r hr hroot
  rw [rootMultiplicity_C_mul hc]
  apply hp r hr
  simpa only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc, false_or] using hroot

/-- Negation preserves simplicity away from an exceptional point. -/
theorem HasSimpleRootsExcept.neg {p : ℝ[X]} {a : ℝ}
    (hp : HasSimpleRootsExcept p a) : HasSimpleRootsExcept (-p) a := by
  simpa only [map_neg, map_one, neg_one_mul] using hp.C_mul (c := -1) (by norm_num)

/-- Variable reflection preserves simplicity away from the origin. -/
theorem HasSimpleRootsExcept.comp_neg_X {p : ℝ[X]}
    (hp : HasSimpleRootsExcept p 0) : HasSimpleRootsExcept (p.comp (-X)) 0 := by
  intro r hr hroot
  have heq : (-X : ℝ[X]) = C (-1) * X + C 0 := by simp
  rw [heq, rootMultiplicity_comp_C_mul_X_add_C _ _ _ _
    (isUnit_iff_ne_zero.mpr (by norm_num))]
  simp only [neg_one_mul, add_zero]
  apply hp (-r) (neg_ne_zero.mpr hr)
  simpa only [IsRoot.def, eval_comp, eval_neg, eval_X] using hroot

end RealRooted
