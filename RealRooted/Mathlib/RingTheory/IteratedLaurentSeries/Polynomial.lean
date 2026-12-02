/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.Mathlib.RingTheory.IteratedLaurentSeries
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Polynomial parameters in an ordered Laurent constant term

Taking the ordered constant term of each coefficient produces a polynomial.
Evaluation at a constant alphabet commutes with extraction, including after a
coefficient-field embedding. This justifies polynomial alphabet substitutions
without substituting in an arbitrary Laurent series. The application is the
polynomiality step preceding Liu--Zhang, arXiv:2609.15201v3, Theorem 5.6.
-/

@[expose] public section

noncomputable section

namespace IteratedLaurentSeries

variable {R S σ : Type*} [Field R] [Field S]

/-- Extract the ordered Laurent constant term of every polynomial coefficient. -/
def constantTermPolynomial (n : ℕ)
    (P : MvPolynomial σ (IteratedLaurentSeries R n)) : MvPolynomial σ R :=
  AddMonoidAlgebra.map (constantTerm n) P

/-- Polynomial coefficients are extracted using the fixed Laurent order. -/
@[simp] theorem coeff_constantTermPolynomial (n : ℕ)
    (P : MvPolynomial σ (IteratedLaurentSeries R n)) (d : σ →₀ ℕ) :
    (constantTermPolynomial n P).coeff d = constantTerm n (P.coeff d) := rfl

/-- Coefficientwise constant extraction preserves addition. -/
@[simp] theorem constantTermPolynomial_add (n : ℕ)
    (P Q : MvPolynomial σ (IteratedLaurentSeries R n)) :
    constantTermPolynomial n (P + Q) =
      constantTermPolynomial n P + constantTermPolynomial n Q :=
  AddMonoidAlgebra.map_add _ _ _

/-- Coefficientwise constant extraction on one polynomial monomial. -/
@[simp] theorem constantTermPolynomial_monomial (n : ℕ) (d : σ →₀ ℕ)
    (a : IteratedLaurentSeries R n) :
    constantTermPolynomial n (MvPolynomial.monomial d a) =
      MvPolynomial.monomial d (constantTerm n a) :=
  AddMonoidAlgebra.map_single _ _ _

/-- Evaluation at a constant alphabet commutes with the ordered constant term,
even after embedding the coefficient field. -/
theorem constantTerm_eval₂ (f : R →+* S) (n : ℕ)
    (P : MvPolynomial σ (IteratedLaurentSeries R n)) (x : σ → S) :
    constantTerm n (P.eval₂ (map f n) (fun i => C n (x i))) =
      (constantTermPolynomial n P).eval₂ f x := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [constantTermPolynomial_monomial, MvPolynomial.eval₂_monomial,
      MvPolynomial.eval₂_monomial]
    have hprod : d.prod (fun i e => C n (x i) ^ e) =
        C n (d.prod fun i e => x i ^ e) := by
      simp only [map_finsuppProd, map_pow]
    rw [hprod, constantTerm_mul_C, constantTerm_map]
  | add P Q hP hQ =>
    rw [constantTermPolynomial_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add,
      map_add, hP, hQ]

/-- Identifying or permuting polynomial parameters commutes with ordered extraction. -/
theorem constantTermPolynomial_rename {τ : Type*} (f : σ → τ) (n : ℕ)
    (P : MvPolynomial σ (IteratedLaurentSeries R n)) :
    constantTermPolynomial n (MvPolynomial.rename f P) =
      MvPolynomial.rename f (constantTermPolynomial n P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.rename_monomial, constantTermPolynomial_monomial,
      constantTermPolynomial_monomial, MvPolynomial.rename_monomial]
  | add P Q hP hQ =>
    rw [map_add, constantTermPolynomial_add, constantTermPolynomial_add, map_add, hP, hQ]

end IteratedLaurentSeries
