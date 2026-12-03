/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
import RealRooted.ConjugateProduct.Resultant
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rational universal conjugate product

Section 2 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
We represent `ℚ[a,R,b]` as `ℚ[X][X][X]`, in that order. The outer variable
is the imaginary coordinate, so contraction in that variable gives the substitution
`y = b²`. A quadratic algebra represents the formal imaginary unit without
introducing irrational coefficients.
-/

@[expose] public noncomputable section

namespace Polynomial.UniversalConjugateProduct

/-- The rational polynomial ring in the real coordinate, squared radius, and
imaginary coordinate, in that order. -/
abbrev Coordinates := ℚ[X][X][X]

/-- The quadratic algebra obtained by adjoining a formal square root of `-1`. -/
abbrev GaussianCoordinates := QuadraticAlgebra Coordinates (-1) 0

/-- Simultaneous real specialization of the three coordinates. -/
def evaluation (a R b : ℝ) : Coordinates →+* ℝ :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (algebraMap ℚ ℝ) a) R) b

/-- Complex specialization of the Gaussian coordinate algebra. -/
def complexEvaluation (a R b : ℝ) : GaussianCoordinates →+* ℂ where
  toFun z := (evaluation a R b z.re : ℂ) + (evaluation a R b z.im : ℂ) * Complex.I
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    map_add, Complex.ofReal_add]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      map_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul,
      one_mul, zero_mul, add_zero]
    ring_nf
    simp only [Complex.I_sq, mul_neg, mul_one, sub_eq_add_neg]

/-- The parameter `a + bi` in the Gaussian coordinate algebra. -/
def parameter : GaussianCoordinates := ⟨C (C X), X⟩

/-- The squared-radius coordinate as a real Gaussian element. -/
def radius : GaussianCoordinates := ⟨C X, 0⟩

/-- Specialization of a rational parameter polynomial at `a + bi`. -/
def parameterHom : ℚ[X] →+* GaussianCoordinates :=
  eval₂RingHom (algebraMap ℚ GaussianCoordinates) parameter

/-- The fixed-degree resultant before taking its real part. -/
def resultantValue (P : ℚ[X][X]) : GaussianCoordinates :=
  resultant (P.map parameterHom)
    (((P.map parameterHom).map (starRingEnd GaussianCoordinates)).comp (C radius * X)
      |>.reflect P.natDegree) P.natDegree P.natDegree

/-- The universal rational polynomial `M(a,b,R)`, with `b` as its outer variable. -/
def polynomial (P : ℚ[X][X]) : Coordinates := (resultantValue P).re

/-- The complex polynomial obtained by specializing the rational parameter family. -/
def specialization (P : ℚ[X][X]) (z : ℂ) : ℂ[X] :=
  P.map (eval₂RingHom (algebraMap ℚ ℂ) z)

private theorem complexEvaluation_parameter (a R b : ℝ) :
    complexEvaluation a R b parameter = (a : ℂ) + b * Complex.I := by
  simp [complexEvaluation, parameter, evaluation]

private theorem complexEvaluation_radius (a R b : ℝ) :
    complexEvaluation a R b radius = (R : ℂ) := by
  simp [complexEvaluation, radius, evaluation]

private theorem complexEvaluation_star (a R b : ℝ) (z : GaussianCoordinates) :
    complexEvaluation a R b (star z) = star (complexEvaluation a R b z) := by
  simp [complexEvaluation, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]

private theorem complexEvaluation_parameterHom (a R b : ℝ) :
    (complexEvaluation a R b).comp parameterHom =
      eval₂RingHom (algebraMap ℚ ℂ) ((a : ℂ) + b * Complex.I) := by
  apply Polynomial.ringHom_ext
  · intro q
    simp [parameterHom]
  · simpa [parameterHom] using complexEvaluation_parameter a R b

private theorem map_specialization (P : ℚ[X][X]) (a R b : ℝ) :
    (P.map parameterHom).map (complexEvaluation a R b) =
      specialization P ((a : ℂ) + b * Complex.I) := by
  rw [map_map, complexEvaluation_parameterHom, specialization]

/-- Specializing the Gaussian resultant recovers the conjugate-product polynomial,
including at zero radius and at degree drops of the reciprocal polynomial. -/
theorem complexEvaluation_resultantValue {P : ℚ[X][X]} (hP : P.Monic) (a R b : ℝ) :
    complexEvaluation a R b (resultantValue P) =
      (specialization P ((a : ℂ) + b * Complex.I)).conjugateProduct.eval (R : ℂ) := by
  let f := specialization P ((a : ℂ) + b * Complex.I)
  have hf : f.Monic := hP.map _
  have hd : f.natDegree = P.natDegree := hP.natDegree_map _
  have hcomm : (complexEvaluation a R b).comp (starRingEnd GaussianCoordinates) =
      (starRingEnd ℂ).comp (complexEvaluation a R b) := by
    ext z
    exact complexEvaluation_star a R b z
  have hstar :
      ((P.map parameterHom).map (starRingEnd GaussianCoordinates)).map
        (complexEvaluation a R b) = f.map (starRingEnd ℂ) := by
    rw [map_map, hcomm, ← map_map, map_specialization]
  rw [resultantValue, ← resultant_map_map, ← reflect_map, map_comp,
    Polynomial.map_mul, map_C, map_X, complexEvaluation_radius, hstar, map_specialization]
  rw [← hd]
  exact resultant_reciprocalConjugate hf (R : ℂ)

/-- Real specialization of the rational universal polynomial agrees with the real
part of the conjugate-product evaluation. -/
theorem evaluation_polynomial {P : ℚ[X][X]} (hP : P.Monic) (a R b : ℝ) :
    evaluation a R b (polynomial P) =
      ((specialization P ((a : ℂ) + b * Complex.I)).conjugateProduct.eval (R : ℂ)).re := by
  have h := congrArg Complex.re (complexEvaluation_resultantValue hP a R b)
  simpa only [polynomial, complexEvaluation, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] using h


private theorem conjugateProduct_conjugate (f : ℂ[X]) :
    (f.map (starRingEnd ℂ)).conjugateProduct = f.conjugateProduct := by
  have hr := (IsAlgClosed.splits f).roots_map_of_injective (starRingEnd ℂ).injective
  have hproducts : (f.map (starRingEnd ℂ)).conjugateProducts =
      f.conjugateProducts.map (starRingEnd ℂ) := by
    simp only [conjugateProducts, hr, SProd.sprod, Multiset.product, Multiset.map_bind,
      Multiset.bind_map, Multiset.map_map,
      Function.comp_def, starRingEnd_apply, star_mul, star_star, mul_comm]
  unfold conjugateProduct
  rw [hproducts, map_conj_conjugateProducts]

private theorem specialization_conjugate (P : ℚ[X][X]) (z : ℂ) :
    specialization P (star z) = (specialization P z).map (starRingEnd ℂ) := by
  rw [specialization, specialization, map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

private theorem ext_evaluation {p q : Coordinates}
    (h : ∀ a R b : ℝ, evaluation a R b p = evaluation a R b q) : p = q := by
  ext i j k
  have hb (a R : ℝ) :
      p.map (eval₂RingHom (eval₂RingHom (algebraMap ℚ ℝ) a) R) =
        q.map (eval₂RingHom (eval₂RingHom (algebraMap ℚ ℝ) a) R) := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro b _
    simpa only [evaluation, coe_eval₂RingHom, eval_map, Set.mem_ofPred_eq] using h a R b
  have hR (a : ℝ) :
      (p.coeff i).map (eval₂RingHom (algebraMap ℚ ℝ) a) =
        (q.coeff i).map (eval₂RingHom (algebraMap ℚ ℝ) a) := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro R _
    simpa only [coeff_map, coe_eval₂RingHom, eval_map, Set.mem_ofPred_eq] using
      congrArg (fun f : ℝ[X] => f.coeff i) (hb a R)
  have ha : ((p.coeff i).coeff j).map (algebraMap ℚ ℝ) =
      ((q.coeff i).coeff j).map (algebraMap ℚ ℝ) := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro a _
    simpa only [coeff_map, coe_eval₂RingHom, eval_map, Set.mem_ofPred_eq] using
      congrArg (fun f : ℝ[X] => f.coeff j) (hR a)
  apply (algebraMap ℚ ℝ).injective
  simpa only [coeff_map] using congrArg (fun f : ℝ[X] => f.coeff k) ha

/-- The universal rational polynomial is even in the imaginary coordinate. -/
theorem polynomial_comp_neg_X {P : ℚ[X][X]} (hP : P.Monic) :
    (polynomial P).comp (-X) = polynomial P := by
  apply ext_evaluation
  intro a R b
  have he : evaluation a R b ((polynomial P).comp (-X)) =
      evaluation a R (-b) (polynomial P) := by
    simp [evaluation, eval₂_comp]
  rw [he, evaluation_polynomial hP, evaluation_polynomial hP]
  have hz : (a : ℂ) + (-b) * Complex.I = star ((a : ℂ) + b * Complex.I) := by simp
  rw [Complex.ofReal_neg, hz, specialization_conjugate, conjugateProduct_conjugate]

/-- Odd powers of the imaginary coordinate have zero coefficients. -/
theorem polynomial_coeff_eq_zero_of_odd {P : ℚ[X][X]} (hP : P.Monic) {n : ℕ}
    (hn : Odd n) : (polynomial P).coeff n = 0 := by
  have he : (polynomial P).comp (C (-1) * X) = polynomial P := by
    simpa only [map_neg, map_one, neg_one_mul] using polynomial_comp_neg_X hP
  have hc := congrArg (fun p : Coordinates => p.coeff n) he
  rw [comp_C_mul_X_coeff, hn.neg_one_pow, mul_neg_one] at hc
  have ht : (2 : ℚ[X][X]) * (polynomial P).coeff n = 0 := by
    linear_combination -hc
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- The rational polynomial in `a,R,y` obtained by replacing `b²` with `y`. -/
def squaredImaginaryPolynomial (P : ℚ[X][X]) : Coordinates :=
  (polynomial P).contract 2

/-- Substituting `b²` in the contracted polynomial recovers the universal polynomial. -/
theorem expand_squaredImaginaryPolynomial {P : ℚ[X][X]} (hP : P.Monic) :
    expand ℚ[X][X] 2 (squaredImaginaryPolynomial P) = polynomial P := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  rw [coeff_expand (by decide : 0 < 2)]
  split_ifs with hn
  · rw [squaredImaginaryPolynomial, coeff_contract (by decide : 2 ≠ 0),
      Nat.div_mul_cancel hn]
  · exact (polynomial_coeff_eq_zero_of_odd hP
      (Nat.not_even_iff_odd.mp (fun h => hn h.two_dvd))).symm

/-- Specialization after `y = b²` has exactly the original conjugate-product value. -/
theorem evaluation_squaredImaginaryPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    (a R b : ℝ) :
    evaluation a R (b ^ 2) (squaredImaginaryPolynomial P) =
      evaluation a R b (polynomial P) := by
  rw [← expand_squaredImaginaryPolynomial hP]
  simp only [evaluation, coe_eval₂RingHom, ← eval_map, map_expand, expand_eval]

end Polynomial.UniversalConjugateProduct
