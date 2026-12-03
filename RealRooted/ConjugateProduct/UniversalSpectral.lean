/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Universal
public import RealRooted.ConjugateProduct.Spectral
public import RealRooted.ConjugateProduct.Multiplicity
public import RealRooted.ConjugateProduct.Hermite
public import TauCeti.LinearAlgebra.Matrix.Signature
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Real.Sqrt

/-!
# The universal spectral query in squared imaginary coordinates

Section 2 and the combined spectral formula of
https://github.com/PerAlexandersson/RealRooted/issues/2708.
The rational universal polynomial specializes to the real conjugate product as a
polynomial in the radius, so both radius derivatives and weighted Hermite signatures
are preserved. The nonreal guard becomes `y > 0` after replacing `b²` by `y`.
-/

@[expose] public noncomputable section

namespace Polynomial.UniversalConjugateProduct

/-- Specialize the two parameter coordinates while retaining the radius variable. -/
def radialEvaluation (a b : ℝ) : Coordinates →+* ℝ[X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (C.comp (algebraMap ℚ ℝ)) (C a)) X) (C b)

/-- Evaluation in the retained radius agrees with simultaneous specialization. -/
theorem eval_radialEvaluation (p : Coordinates) (a b R : ℝ) :
    (radialEvaluation a b p).eval R = evaluation a R b p := by
  have he : (evalRingHom R).comp (radialEvaluation a b) = evaluation a R b := by
    ext <;> simp [radialEvaluation, evaluation]
  exact DFunLike.congr_fun he p

/-- The universal polynomial specializes to the entire real conjugate product,
so the identity also controls derivatives and coefficient-defined matrices. -/
theorem radialEvaluation_polynomial {P : ℚ[X][X]} (hP : P.Monic) (a b : ℝ) :
    radialEvaluation a b (polynomial P) =
      (specialization P ((a : ℂ) + b * Complex.I)).realConjugateProduct := by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro R _
  change (radialEvaluation a b (polynomial P)).eval R = _
  rw [eval_radialEvaluation, evaluation_polynomial hP]
  exact (congrArg Complex.re (eval_realConjugateProduct _ R)).symm

/-- Radial specialization after the substitution `y = b²` is an identity of polynomials. -/
theorem radialEvaluation_squaredImaginaryPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    (a b : ℝ) :
    radialEvaluation a (b ^ 2) (squaredImaginaryPolynomial P) =
      (specialization P ((a : ℂ) + b * Complex.I)).realConjugateProduct := by
  rw [← radialEvaluation_polynomial hP a b]
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro R _
  simp only [Set.mem_ofPred_eq, eval_radialEvaluation,
    evaluation_squaredImaginaryPolynomial hP]

/-- The squared-imaginary specialization is monic for every positive `y`. -/
theorem monic_radialEvaluation_squaredImaginaryPolynomial {P : ℚ[X][X]} (hP : P.Monic)
    {y : ℝ} (hy : 0 ≤ y) (a : ℝ) :
    (radialEvaluation a y (squaredImaginaryPolynomial P)).Monic := by
  rw [← Real.sq_sqrt hy, radialEvaluation_squaredImaginaryPolynomial hP]
  exact monic_realConjugateProduct _

/-- At every nonnegative squared-imaginary coordinate, the radial degree is `d²`. -/
theorem natDegree_radialEvaluation_squaredImaginaryPolynomial {P : ℚ[X][X]}
    (hP : P.Monic) {y : ℝ} (hy : 0 ≤ y) (a : ℝ) :
    (radialEvaluation a y (squaredImaginaryPolynomial P)).natDegree = P.natDegree ^ 2 := by
  rw [← Real.sq_sqrt hy, radialEvaluation_squaredImaginaryPolynomial hP,
    natDegree_realConjugateProduct]
  exact congrArg (· ^ 2) (hP.natDegree_map _)

/-- Any predicate on the specialized radial polynomial admits the exact change
from a nonzero imaginary coordinate to a positive squared-imaginary coordinate. -/
theorem exists_evaluation_iff_exists_squaredImaginary {P : ℚ[X][X]} (hP : P.Monic)
    (Q : ℝ → ℝ[X] → Prop) :
    (∃ a b : ℝ, b ≠ 0 ∧ Q a (radialEvaluation a b (polynomial P))) ↔
      ∃ a y : ℝ, 0 < y ∧ Q a (radialEvaluation a y (squaredImaginaryPolynomial P)) := by
  constructor
  · rintro ⟨a, b, hb, hQ⟩
    refine ⟨a, b ^ 2, sq_pos_of_ne_zero hb, ?_⟩
    rwa [radialEvaluation_squaredImaginaryPolynomial hP, ← radialEvaluation_polynomial hP]
  · rintro ⟨a, y, hy, hQ⟩
    refine ⟨a, Real.sqrt y, (Real.sqrt_pos.mpr hy).ne', ?_⟩
    rwa [radialEvaluation_polynomial hP,
      ← radialEvaluation_squaredImaginaryPolynomial hP, Real.sq_sqrt hy.le]

/-- The rational universal spectral query in `a,y,R`, with `y > 0`, is equivalent
to failure of unique simple dominance at some nonreal parameter. Repeated dominant
roots and singular weighted Hermite matrices are included. -/
theorem exists_nonreal_iff_squaredImaginary_signatures {P : ℚ[X][X]} (hP : P.Monic)
    (hd : P.natDegree ≠ 0) :
    (∃ z : ℂ, z.im ≠ 0 ∧ ¬(specialization P z).HasUniqueSimpleDominantRoot) ↔
      ∃ a y R : ℝ, 0 < y ∧
        (radialEvaluation a y (squaredImaginaryPolynomial P)).eval R = 0 ∧
        (radialEvaluation a y (squaredImaginaryPolynomial P)).derivative.eval R = 0 ∧
        Matrix.signature (weightedHermiteMatrix
          (radialEvaluation a y (squaredImaginaryPolynomial P)) 1) +
          Matrix.signature (weightedHermiteMatrix
            (radialEvaluation a y (squaredImaginaryPolynomial P)) (X - C R)) = 1 := by
  have hdeg (z : ℂ) (_ : z.im ≠ 0) : (specialization P z).natDegree ≠ 0 := by
    rwa [specialization, hP.natDegree_map]
  let Q : ℝ[X] → Prop := fun m => ∃ R : ℝ,
    m.eval R = 0 ∧ m.derivative.eval R = 0 ∧
      Matrix.signature (weightedHermiteMatrix m 1) +
        Matrix.signature (weightedHermiteMatrix m (X - C R)) = 1
  have hf : (∃ z : ℂ, z.im ≠ 0 ∧ ¬(specialization P z).HasUniqueSimpleDominantRoot) ↔
      ∃ a b : ℝ, b ≠ 0 ∧
        Q (specialization P ((a : ℂ) + b * Complex.I)).realConjugateProduct := by
    simpa only [Q, exists_and_left, and_assoc] using
      exists_nonreal_not_hasUniqueSimpleDominantRoot_iff (specialization P) hdeg
  have he := exists_evaluation_iff_exists_squaredImaginary hP (fun _ m => Q m)
  simp only [radialEvaluation_polynomial hP] at he
  simpa only [Q, exists_and_left, and_assoc] using hf.trans he

end Polynomial.UniversalConjugateProduct
