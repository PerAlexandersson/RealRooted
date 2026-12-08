/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson
-/
module

public import RealRooted.ConjugateProduct.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-!
# Resultant construction of the conjugate product

Section 2 of https://github.com/PerAlexandersson/RealRooted/issues/2708.
Reflection at the original degree constructs `t^d f♯(r/t)` even when coefficients
vanish. There is no additional factor of `t`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Polynomial

/-- The coefficient construction `t^d f♯(r/t)`, reflected at the original degree.
The definition handles `r = 0` and zero roots without division. -/
def reciprocalConjugate (f : ℂ[X]) (r : ℂ) : ℂ[X] :=
  ((f.map (starRingEnd ℂ)).comp (C r * X)).reflect f.natDegree

/-- Conjugating coefficients and scaling the variable do not increase the degree. -/
theorem natDegree_conj_comp_le (f : ℂ[X]) (r : ℂ) :
    ((f.map (starRingEnd ℂ)).comp (C r * X)).natDegree ≤ f.natDegree := by
  have hlin : (C r * X : ℂ[X]).natDegree ≤ 1 := by
    simpa only [pow_one] using natDegree_C_mul_X_pow_le r 1
  exact natDegree_comp_le.trans (by
    simpa only [mul_one] using Nat.mul_le_mul (natDegree_map_le) hlin)

/-- The coefficient formula for `t^d f♯(r/t)`, with no additional factor of `t`. -/
theorem coeff_reciprocalConjugate (f : ℂ[X]) (r : ℂ) (i : ℕ)
    (hi : i ≤ f.natDegree) :
    (f.reciprocalConjugate r).coeff i =
      conj (f.coeff (f.natDegree - i)) * r ^ (f.natDegree - i) := by
  rw [reciprocalConjugate, coeff_reflect, revAt_le hi]
  simp only [comp_C_mul_X_coeff, coeff_map]

/-- The reciprocal-conjugate coefficient construction has the expected linear factors. -/
theorem reciprocalConjugate_eq_prod {f : ℂ[X]} (hf : f.Monic) (r : ℂ) :
    f.reciprocalConjugate r =
      (f.roots.map fun b => C r - C (conj b) * X).prod := by
  have hmap := congrArg (Polynomial.map (starRingEnd ℂ))
    ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf)
  simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.map_sub, map_X, map_C] at hmap
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro a ha
  have ha0 : a ≠ 0 := ha.2
  let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  have href := eval₂_reflect_mul_pow (RingHom.id ℂ) a⁻¹ f.natDegree
    ((f.map (starRingEnd ℂ)).comp (C r * X)) (natDegree_conj_comp_le f r)
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at href
  have he : (f.reciprocalConjugate r).eval a =
      (((f.map (starRingEnd ℂ)).comp (C r * X)).eval a⁻¹) * a ^ f.natDegree := by
    rw [← href, reciprocalConjugate, inv_pow, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ha0), mul_one]
  change (f.reciprocalConjugate r).eval a =
    ((f.roots.map fun b => C r - C (conj b) * X).prod).eval a
  rw [he, eval_comp, eval_mul, eval_C, eval_X, hmap, eval_multiset_prod,
    eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C, eval_mul]
  have hfactor (b : ℂ) : r - conj b * a = (r * a⁻¹ - conj b) * a := by
    field_simp
  simp_rw [hfactor]
  rw [Multiset.prod_map_mul]
  simp only [Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits f).natDegree_eq_card_roots]

/-- The conjugate product is the resultant with `t^d f♯(r/t)`, for every radius
parameter, including zero and all degree-drop specializations of the second input. -/
theorem eval_conjugateProduct_eq_resultant {f : ℂ[X]} (hf : f.Monic) (r : ℂ) :
    f.conjugateProduct.eval r =
      resultant f (f.reciprocalConjugate r) := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits f), hf.leadingCoeff, one_pow, one_mul,
    reciprocalConjugate_eq_prod hf r]
  change ((f.conjugateProducts.map fun z => X - C z).prod).eval r = _
  rw [eval_multiset_prod, conjugateProducts, Multiset.map_map, Multiset.map_map,
    Multiset.prod_map_product_eq_prod_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
    eval_multiset_prod, eval_mul, mul_comm]

/-- The fixed-degree Sylvester determinant gives the same conjugate-product value,
so the formula also specializes when the second input drops degree. -/
theorem resultant_reciprocalConjugate {f : ℂ[X]} (hf : f.Monic) (r : ℂ) :
    resultant f (f.reciprocalConjugate r) f.natDegree f.natDegree =
      f.conjugateProduct.eval r := by
  have hg : (f.reciprocalConjugate r).natDegree ≤ f.natDegree :=
    natDegree_reflect_le.trans (max_le le_rfl (natDegree_conj_comp_le f r))
  rw [eval_conjugateProduct_eq_resultant hf r,
    resultant_eq_prod_eval _ _ _ hg (IsAlgClosed.splits f),
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits f)]
  simp only [hf.leadingCoeff, one_pow, one_mul]

end Polynomial
