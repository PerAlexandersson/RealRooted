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
import Mathlib.Algebra.Polynomial.Inductions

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
  have he (q : ℂ[X]) :
      (lsum (fun j => (monomial j).comp Complex.reLm) q : ℝ[X]).coeff i =
        (q.coeff i).re := by
    induction q using Polynomial.induction_on' with
    | add q r ihq ihr =>
      simp only [map_add, coeff_add, Complex.add_re, ihq, ihr]
    | monomial j a =>
      by_cases hij : j = i
      · subst j
        simp [lsum_apply]
      · simp [lsum_apply, Ne.symm hij]
  exact he _

/-- Evaluating the real radial minor agrees with taking the real part after
complex evaluation at a real squared radius. -/
theorem eval_realRadialSchurMinor (p : ℂ[X]) (k : ℕ) (r : ℝ) :
    (realRadialSchurMinor p k).eval r =
      ((radialSchurMinor p.coeff p.natDegree k).eval (r : ℂ)).re := by
  have he (q : ℂ[X]) :
      (lsum (fun j => (monomial j).comp Complex.reLm) q : ℝ[X]).eval r =
        (q.eval (r : ℂ)).re := by
    induction q using Polynomial.induction_on' with
    | add q s ihq ihs =>
      simp only [map_add, eval_add, Complex.add_re, ihq, ihs]
    | monomial j a =>
      simp [lsum_apply, eval_monomial, Complex.mul_re, ← Complex.ofReal_pow]
  exact he _

end Polynomial
