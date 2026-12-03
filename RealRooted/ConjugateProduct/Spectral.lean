/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import RealRooted.ConjugateProduct.Multiplicity
public import RealRooted.ConjugateProduct.Hermite
import RealRooted.ConjugateProduct.HermiteRootCounts
public import RealRooted.ConjugateProduct.Trace
public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith

/-!
# The combined conjugate-product spectral certificate

Sections 3 and 4 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
We descend the conjugate product to real coefficients, then express its largest
repeated real root using weighted Hermite signatures. The family theorem applies
in particular to the specializations of every fixed monic rational pencil of
positive characteristic degree.
-/

@[expose] public noncomputable section

namespace Polynomial

/-- The real-coefficient version of the conjugate-product polynomial. -/
def realConjugateProduct (f : ℂ[X]) : ℝ[X] :=
  lsum (fun i => (monomial i).comp Complex.reLm) f.conjugateProduct

/-- Descent to the reals takes the real part of each conjugate-product coefficient. -/
theorem coeff_realConjugateProduct (f : ℂ[X]) (i : ℕ) :
    f.realConjugateProduct.coeff i = (f.conjugateProduct.coeff i).re := by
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

/-- Mapping the real-coefficient conjugate product back to the complexes recovers
exactly the root-multiset conjugate product. -/
theorem map_realConjugateProduct (f : ℂ[X]) :
    f.realConjugateProduct.map Complex.ofRealHom = f.conjugateProduct := by
  ext i
  rw [coeff_map, coeff_realConjugateProduct]
  apply Complex.ext
  · rfl
  · exact (conjugateProduct_coeff_im f i).symm

/-- The real conjugate product is monic, also when the input is constant. -/
theorem monic_realConjugateProduct (f : ℂ[X]) : f.realConjugateProduct.Monic := by
  apply monic_of_injective (f := Complex.ofRealHom) Complex.ofRealHom.injective
  rw [map_realConjugateProduct]
  exact monic_conjugateProduct f

/-- The real conjugate product has the squared characteristic degree. -/
theorem natDegree_realConjugateProduct (f : ℂ[X]) :
    f.realConjugateProduct.natDegree = f.natDegree ^ 2 := by
  rw [← (monic_realConjugateProduct f).natDegree_map Complex.ofRealHom,
    map_realConjugateProduct, natDegree_conjugateProduct]

/-- Real evaluation of the descended conjugate product agrees with complex evaluation. -/
theorem eval_realConjugateProduct (f : ℂ[X]) (R : ℝ) :
    (↑(f.realConjugateProduct.eval R) : ℂ) = f.conjugateProduct.eval (R : ℂ) := by
  change Complex.ofRealHom (f.realConjugateProduct.eval R) =
    f.conjugateProduct.eval (Complex.ofRealHom R)
  rw [← eval_map_apply, map_realConjugateProduct]

/-- The evaluation comparison also holds for the derivative. -/
theorem eval_derivative_realConjugateProduct (f : ℂ[X]) (R : ℝ) :
    (↑(f.realConjugateProduct.derivative.eval R) : ℂ) =
      f.conjugateProduct.derivative.eval (R : ℂ) := by
  change Complex.ofRealHom (f.realConjugateProduct.derivative.eval R) =
    f.conjugateProduct.derivative.eval (Complex.ofRealHom R)
  rw [← eval_map_apply, ← derivative_map, map_realConjugateProduct]

/-- Failure of unique simple dominance is exactly a repeated real product root
whose two endpoint Hermite signatures sum to one. -/
theorem not_hasUniqueSimpleDominantRoot_iff_signatures {f : ℂ[X]} (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ R : ℝ, f.realConjugateProduct.eval R = 0 ∧
        f.realConjugateProduct.derivative.eval R = 0 ∧
        Matrix.signature (weightedHermiteMatrix f.realConjugateProduct 1) +
          Matrix.signature (weightedHermiteMatrix f.realConjugateProduct (X - C R)) = 1 := by
  have hm := monic_realConjugateProduct f
  have hdeg : f.realConjugateProduct.natDegree ≠ 0 := by
    rw [natDegree_realConjugateProduct]
    exact pow_ne_zero 2 hd
  have he (R : ℝ) : f.realConjugateProduct.eval R = 0 ↔
      f.conjugateProduct.eval (R : ℂ) = 0 := by
    rw [← eval_realConjugateProduct, Complex.ofReal_eq_zero]
  have he' (R : ℝ) : f.realConjugateProduct.derivative.eval R = 0 ↔
      f.conjugateProduct.derivative.eval (R : ℂ) = 0 := by
    rw [← eval_derivative_realConjugateProduct, Complex.ofReal_eq_zero]
  rw [not_hasUniqueSimpleDominantRoot_iff_exists hd]
  constructor
  · rintro ⟨R, hR, hdR, hmax⟩
    have hr : f.realConjugateProduct.IsRoot R := (he R).mpr hR
    refine ⟨R, hr, (he' R).mpr hdR, ?_⟩
    apply (signatures_eq_one_iff_isGreatest hm hdeg hr).mpr
    exact ⟨hr, fun r hroot => hmax r ((he r).mp hroot)⟩
  · rintro ⟨R, hR, hdR, hsig⟩
    have hmax := (signatures_eq_one_iff_isGreatest hm hdeg hR).mp hsig
    exact ⟨R, (he R).mp hR, (he' R).mp hdR, fun r hr => hmax.2 ((he r).mpr hr)⟩

/-- For any positive-degree family, the real-algebraic spectral formula is
satisfiable exactly when a nonreal specialization fails unique simple dominance.
This includes every fixed monic rational polynomial family in the issue. -/
theorem exists_nonreal_not_hasUniqueSimpleDominantRoot_iff (F : ℂ → ℂ[X])
    (hdeg : ∀ x : ℂ, x.im ≠ 0 → (F x).natDegree ≠ 0) :
    (∃ x : ℂ, x.im ≠ 0 ∧ ¬(F x).HasUniqueSimpleDominantRoot) ↔
      ∃ a b R : ℝ, b ≠ 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.eval R = 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.derivative.eval R = 0 ∧
        Matrix.signature (weightedHermiteMatrix
          (F (a + b * Complex.I)).realConjugateProduct 1) +
          Matrix.signature (weightedHermiteMatrix
            (F (a + b * Complex.I)).realConjugateProduct (X - C R)) = 1 := by
  constructor
  · rintro ⟨x, hx, hf⟩
    have hd : (F (x.re + x.im * Complex.I)).natDegree ≠ 0 :=
      (Complex.re_add_im x).symm ▸ hdeg x hx
    have hf' : ¬(F (x.re + x.im * Complex.I)).HasUniqueSimpleDominantRoot :=
      (Complex.re_add_im x).symm ▸ hf
    obtain ⟨R, hR, hdR, hsig⟩ := (not_hasUniqueSimpleDominantRoot_iff_signatures hd).mp hf'
    exact ⟨x.re, x.im, R, hx, hR, hdR, hsig⟩
  · rintro ⟨a, b, R, hb, hR, hdR, hsig⟩
    have hx : (a + b * Complex.I : ℂ).im ≠ 0 := by simpa using hb
    exact ⟨a + b * Complex.I, hx,
      (not_hasUniqueSimpleDominantRoot_iff_signatures (hdeg _ hx)).mpr ⟨R, hR, hdR, hsig⟩⟩

/-- The combined spectral certificate expressed with multiplication traces in
the quotient algebra. -/
theorem not_hasUniqueSimpleDominantRoot_iff_traceSignatures {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ R : ℝ, f.realConjugateProduct.eval R = 0 ∧
        f.realConjugateProduct.derivative.eval R = 0 ∧
        Matrix.signature (traceHermiteMatrix f.realConjugateProduct 1) +
          Matrix.signature (traceHermiteMatrix f.realConjugateProduct (X - C R)) = 1 := by
  simp_rw [traceHermiteMatrix_eq_weightedHermiteMatrix (monic_realConjugateProduct f)]
  exact not_hasUniqueSimpleDominantRoot_iff_signatures hd

/-- The nonreal-specialization formula with the trace-defined weighted Hermite
matrices is equivalent to failure of unique simple dominance in the family. -/
theorem exists_nonreal_spectral_trace_iff (F : ℂ → ℂ[X])
    (hdeg : ∀ x : ℂ, x.im ≠ 0 → (F x).natDegree ≠ 0) :
    (∃ x : ℂ, x.im ≠ 0 ∧ ¬(F x).HasUniqueSimpleDominantRoot) ↔
      ∃ a b R : ℝ, b ≠ 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.eval R = 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.derivative.eval R = 0 ∧
        Matrix.signature (traceHermiteMatrix
          (F (a + b * Complex.I)).realConjugateProduct 1) +
          Matrix.signature (traceHermiteMatrix
            (F (a + b * Complex.I)).realConjugateProduct (X - C R)) = 1 := by
  have he (x : ℂ) (g : ℝ[X]) : traceHermiteMatrix (F x).realConjugateProduct g =
      weightedHermiteMatrix (F x).realConjugateProduct g :=
    traceHermiteMatrix_eq_weightedHermiteMatrix (monic_realConjugateProduct _) _
  simp_rw [he]
  exact exists_nonreal_not_hasUniqueSimpleDominantRoot_iff F hdeg

end Polynomial
