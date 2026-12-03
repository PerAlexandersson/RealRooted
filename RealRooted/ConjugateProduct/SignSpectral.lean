/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.SignCompilation
public import RealRooted.ConjugateProduct.SignPatterns
public import RealRooted.ConjugateProduct.Spectral
public import RealRooted.ConjugateProduct.Hermite
public import RealRooted.ConjugateProduct.Multiplicity
public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import RealRooted.ConjugateProduct.HermiteRootCounts
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The spectral certificate in coefficient signs

Sections 3 and 4 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
All Hermite signatures are replaced by coefficient signs of characteristic
polynomials. Singular matrices, repeated polynomial roots and zero coefficients
are included without additional hypotheses.
-/

public section

namespace Polynomial

/-- Coefficient signs of the characteristic polynomial compute every weighted
Hermite signature, even for a singular matrix or a zero weight. -/
theorem weightedHermiteMatrix_signature_eq_coefficientSignature (p g : ℝ[X]) :
    Matrix.signature (weightedHermiteMatrix p g) =
      (weightedHermiteMatrix p g).charpoly.coefficientSignature :=
  (weightedHermiteMatrix_isHermitian p g).signature_eq_signVariations

/-- The coefficient-sign endpoint count, without requiring the endpoint to be
a root. Repeated roots are counted once. -/
theorem two_mul_card_roots_gt_eq_coefficientSignatures {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) (R : ℝ) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      (weightedHermiteMatrix p ((X - C R) ^ 2)).charpoly.coefficientSignature +
        (weightedHermiteMatrix p (X - C R)).charpoly.coefficientSignature := by
  simpa only [weightedHermiteMatrix_signature_eq_coefficientSignature] using
    two_mul_card_roots_gt_eq_signatures hp hd R

/-- At a root, twice the distinct-root count to its right is the sum of two
characteristic coefficient signatures minus one. -/
theorem two_mul_card_roots_gt_eq_coefficientSignatures_sub_one {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree ≠ 0) {R : ℝ} (hR : p.IsRoot R) :
    2 * ((p.roots.toFinset.filter fun r => R < r).card : ℤ) =
      (weightedHermiteMatrix p 1).charpoly.coefficientSignature +
        (weightedHermiteMatrix p (X - C R)).charpoly.coefficientSignature - 1 := by
  simpa only [weightedHermiteMatrix_signature_eq_coefficientSignature] using
    two_mul_card_roots_gt_eq_signatures_sub_one hp hd hR

/-- Failure of unique simple dominance is characterized entirely by the
conjugate-product equations and coefficient signs of two characteristic polynomials. -/
theorem not_hasUniqueSimpleDominantRoot_iff_coefficientSignatures {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ R : ℝ, f.realConjugateProduct.eval R = 0 ∧
        f.realConjugateProduct.derivative.eval R = 0 ∧
        (weightedHermiteMatrix f.realConjugateProduct 1).charpoly.coefficientSignature +
          (weightedHermiteMatrix f.realConjugateProduct (X - C R)).charpoly.coefficientSignature =
            1 := by
  simpa only [weightedHermiteMatrix_signature_eq_coefficientSignature] using
    not_hasUniqueSimpleDominantRoot_iff_signatures hd

/-- The nonreal spectral query compiled into coefficient signs. The conclusion
is valid for every positive-degree family, including monic rational pencils. -/
theorem exists_nonreal_spectral_coefficients_iff (F : ℂ → ℂ[X])
    (hdeg : ∀ x : ℂ, x.im ≠ 0 → (F x).natDegree ≠ 0) :
    (∃ x : ℂ, x.im ≠ 0 ∧ ¬(F x).HasUniqueSimpleDominantRoot) ↔
      ∃ a b R : ℝ, b ≠ 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.eval R = 0 ∧
        (F (a + b * Complex.I)).realConjugateProduct.derivative.eval R = 0 ∧
        (weightedHermiteMatrix
          (F (a + b * Complex.I)).realConjugateProduct 1).charpoly.coefficientSignature +
          (weightedHermiteMatrix
            (F (a + b * Complex.I)).realConjugateProduct (X - C R)).charpoly.coefficientSignature =
              1 := by
  simpa only [weightedHermiteMatrix_signature_eq_coefficientSignature] using
    exists_nonreal_not_hasUniqueSimpleDominantRoot_iff F hdeg

/-- The spectral certificate as a finite disjunction of finite conjunctions
of polynomial comparisons. All sign words have the fixed squared-degree bound;
zero coefficients and singular Hermite matrices require no exceptional branch. -/
theorem not_hasUniqueSimpleDominantRoot_iff_signPatterns {f : ℂ[X]}
    (hd : f.natDegree ≠ 0) :
    ¬f.HasUniqueSimpleDominantRoot ↔
      ∃ R : ℝ, f.realConjugateProduct.eval R = 0 ∧
        f.realConjugateProduct.derivative.eval R = 0 ∧
        ∃ s ∈ signatureSumSignPatterns (f.natDegree ^ 2) 1,
          (weightedHermiteMatrix f.realConjugateProduct 1).charpoly.HasCoefficientSigns s.1 ∧
          (weightedHermiteMatrix
            f.realConjugateProduct (X - C R)).charpoly.HasCoefficientSigns s.2 := by
  rw [not_hasUniqueSimpleDominantRoot_iff_coefficientSignatures hd]
  apply exists_congr
  intro R
  rw [coefficientSignatures_add_eq_iff_signPatterns (n := f.natDegree ^ 2)
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_realConjugateProduct, le_refl])
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_realConjugateProduct, le_refl])]

end Polynomial
