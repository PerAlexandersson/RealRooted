/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

import RealRooted.Mathlib.RingTheory.Polynomial.Resultant.Basic
public import RealRooted.ConjugateProduct.Universal
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith

/-!
# Discriminant specialization and the exceptional parameters

For the monic support polynomial `Q(x,t)`, Polytool's discriminant branch uses
`Δ(x) = Res_t(Q(x,t), ∂_t Q(x,t))`. Monicity prevents a degree drop at every specialization.
The code's resultant differs from the standard discriminant by the sign
`(-1)^(d(d-1)/2)`. A repeated boundary root, and indeed any repeated root,
can occur only at a zero of either polynomial. Multiplying `Δ` by the positive
common denominator used by the compiler does not change this zero locus.

These are unconditional algebraic parts of the fallback. Combining them with
first-order Schur rows still requires the first-order boundary theorem, tracked
in https://github.com/PerAlexandersson/RealRooted/issues/2708.
-/

public section

namespace Polynomial

/-- The standard parameter discriminant specializes to the exact characteristic
discriminant, with no unspecified scale. -/
theorem discr_specialization {Q : ℚ[X][X]} (hQ : Q.Monic) (x : ℂ) :
    (UniversalConjugateProduct.specialization Q x).discr =
      Q.discr.eval₂ (algebraMap ℚ ℂ) x := by
  exact hQ.discr_map (eval₂RingHom (algebraMap ℚ ℂ) x)

/-- The parameter resultant used by `bivariate::discriminant_in_x` specializes
without a scale or a degree drop. -/
theorem resultant_derivative_specialization {Q : ℚ[X][X]} (hQ : Q.Monic) (x : ℂ) :
    (UniversalConjugateProduct.specialization Q x).resultant
        (UniversalConjugateProduct.specialization Q x).derivative =
      (Q.resultant Q.derivative).eval₂ (algebraMap ℚ ℂ) x := by
  have he := resultant_map_map Q Q.derivative Q.natDegree (Q.natDegree - 1)
    (eval₂RingHom (algebraMap ℚ ℂ) x)
  unfold UniversalConjugateProduct.specialization
  rw [natDegree_derivative, hQ.natDegree_map, derivative_map]
  simpa only [natDegree_derivative, coe_eval₂RingHom] using he

/-- The resultant and standard discriminant have exactly the same exceptional
parameter set; the degree-dependent sign cannot introduce or remove a zero. -/
theorem resultant_derivative_specialization_eq_zero_iff
    {Q : ℚ[X][X]} (hQ : Q.Monic) (x : ℂ) :
    (Q.resultant Q.derivative).eval₂ (algebraMap ℚ ℂ) x = 0 ↔
      Q.discr.eval₂ (algebraMap ℚ ℂ) x = 0 := by
  rw [natDegree_derivative, hQ.resultant_deriv]
  simp only [eval₂_mul, eval₂_pow, eval₂_neg, eval₂_one,
    mul_eq_zero, pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)), false_or]

/-- Away from the parameter discriminant every specialized root is simple,
including roots on the dominant circle. -/
theorem rootMultiplicity_specialization_eq_one_of_discr_ne_zero
    {Q : ℚ[X][X]} (hQ : Q.Monic) (hd : Q.natDegree ≠ 0) {x z : ℂ}
    (hΔ : Q.discr.eval₂ (algebraMap ℚ ℂ) x ≠ 0)
    (hz : (UniversalConjugateProduct.specialization Q x).IsRoot z) :
    (UniversalConjugateProduct.specialization Q x).rootMultiplicity z = 1 := by
  have hmon := hQ.map (eval₂RingHom (algebraMap ℚ ℂ) x)
  have hdeg : (UniversalConjugateProduct.specialization Q x).natDegree ≠ 0 := by
    simpa only [UniversalConjugateProduct.specialization, hQ.natDegree_map] using hd
  have hsep := separable_of_discr_ne_zero hdeg (by rwa [discr_specialization hQ x])
  have hle := rootMultiplicity_le_one_of_separable hsep z
  have hpos : 0 < (UniversalConjugateProduct.specialization Q x).rootMultiplicity z :=
    (rootMultiplicity_pos hmon.ne_zero).mpr hz
  lia

/-- Every repeated specialized root lies on the discriminant branch. Thus
failure of simplicity on the boundary cannot escape that branch. -/
theorem discr_specialization_eq_zero_of_repeated_root
    {Q : ℚ[X][X]} (hQ : Q.Monic) (hd : Q.natDegree ≠ 0) {x z : ℂ}
    (hz : (UniversalConjugateProduct.specialization Q x).IsRoot z)
    (hm : 1 < (UniversalConjugateProduct.specialization Q x).rootMultiplicity z) :
    Q.discr.eval₂ (algebraMap ℚ ℂ) x = 0 := by
  by_contra hΔ
  have := rootMultiplicity_specialization_eq_one_of_discr_ne_zero hQ hd hΔ hz
  lia

/-- The algebraic reason the fallback is complete: every specialization has
simple roots on the selected circle, or belongs to the code's resultant branch.
No squarefreeness after specialization is assumed. -/
theorem simple_boundary_or_resultant_specialization_eq_zero
    {Q : ℚ[X][X]} (hQ : Q.Monic) (hd : Q.natDegree ≠ 0) (x : ℂ) (R : ℝ) :
    (∀ z : ℂ, (UniversalConjugateProduct.specialization Q x).IsRoot z →
      ‖z‖ ^ 2 = R → (UniversalConjugateProduct.specialization Q x).rootMultiplicity z = 1) ∨
      (Q.resultant Q.derivative).eval₂ (algebraMap ℚ ℂ) x = 0 := by
  by_cases hΔ : Q.discr.eval₂ (algebraMap ℚ ℂ) x = 0
  · exact Or.inr ((resultant_derivative_specialization_eq_zero_iff hQ x).mpr hΔ)
  · exact Or.inl (fun z hz _ =>
      rootMultiplicity_specialization_eq_one_of_discr_ne_zero hQ hd hΔ hz)

end Polynomial
