/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SchurDeterminantNormalization
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real radial Schur minors

We retain the real coefficients of the polynomial determinants, rather than
normalizing their leading coefficients. This is the real-polynomial interface
for the RightPositive chain of RealRooted issue #2708.
-/

@[expose] public noncomputable section

namespace Polynomial

/-- The real coefficient polynomial of the order-`k` radial Schur minor,
with the original coefficient scale retained. -/
def realRadialSchurMinor (p : ℂ[X]) (k : ℕ) : ℝ[X] :=
  lsum (fun i => (monomial i).comp Complex.reLm)
    (radialSchurMinor p.coeff p.natDegree k)

/-- Real descent takes the real part of each radial-minor coefficient. -/
theorem coeff_realRadialSchurMinor (p : ℂ[X]) (k i : ℕ) :
    (realRadialSchurMinor p k).coeff i =
      ((radialSchurMinor p.coeff p.natDegree k).coeff i).re := by
  classical
  simp +contextual [realRadialSchurMinor, lsum_apply, sum_def, Finsupp.single_apply]

/-- Evaluating the real radial minor agrees with taking the real part after
complex evaluation at a real squared radius. -/
theorem eval_realRadialSchurMinor (p : ℂ[X]) (k : ℕ) (r : ℝ) :
    (realRadialSchurMinor p k).eval r =
      ((radialSchurMinor p.coeff p.natDegree k).eval (r : ℂ)).re := by
  conv_rhs => rw [eval_eq_sum]
  simp [realRadialSchurMinor, lsum_apply, sum_def, eval_finsetSum, Complex.mul_re,
    ← Complex.ofReal_pow]

end Polynomial
